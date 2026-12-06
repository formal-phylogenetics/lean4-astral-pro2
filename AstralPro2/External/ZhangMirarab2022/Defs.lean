module

public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.Tree.Splits

/-!
# wASTRAL: the placement-based search

After C. Zhang, S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
species trees*, Mol. Biol. Evol. 39 (2022), msac215, "Optimization Algorithm" and Supplementary
Algorithms S1 and S2. ASTRAL-Pro 2 adopts this search ("a new optimization algorithm that we have
recently introduced (Zhang and Mirarab, 2022)").

The search adds the species one by one, each at its best place (Algorithm S1, `Place`), and
combines the greedy trees of several rounds by a dynamic program over their tripartitions
(Algorithm S2, `OptimalTreeDP`). Both steps run ASTRAL's recursion with the splits of a cluster
constrained by nodes: a rooted node `(C, A)`, the cluster `C` with its child `A`, stands for the
tripartition `A | C \ A | Cᶜ`.

* `rootedNodes`, `IsNodeTree`, `nodeValue`, `nodeTrace`: the recursion over the allowed nodes and
  its backtracking (`OptimalTreeDP`).
* `restrictWeight`: the weights restricted to the quartets on the species placed so far
  (Algorithm S1 scores `W(A ∩ L_G | B ∩ L_G | C ∩ L_G, G)`).
* `place`, `placements`, `placementNodes`, `placeBest`: placing a species above a node of a rooted
  tree, the set `𝒮` of the trees so obtained, their nodes, and the output of `Place`.
* `finalNodes`, `finalTree`, `NodesIn`: the final dynamic program over the nodes of the greedy
  trees, each rooted at the pendant edge of one taxon `x₀`, and the property of its output that each
  internal node (a `Phylogenetics.IsVertexPartition`) is an internal node of a greedy tree.
* `Theorem3`, `DynamicProgram`: the statements of Theorem 3 (the placement is optimal) and of the
  correctness of the final dynamic program ("The DP step computes an optimal species tree restricted
  to the tripartitions of `W*`"), for any quartet weights. wASTRAL's formalization proves them;
  here they are named hypotheses of the statements whose proofs use them.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.ZhangMirarab2022

open Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The recursion over allowed nodes -/

/-- The nodes of a rooted tree `R`, given by its clusters: the pairs `(U, A)` of a cluster `U` and
one of its children `A`. A binary node appears twice, once with each child. -/
def rootedNodes (R : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  R.biUnion fun U => (childClusters R U).image fun A => (U, A)

/-- `R` is a binary rooted tree on the taxa `C`, given by its clusters, whose nodes all lie in the
set of nodes `𝒩`. -/
inductive IsNodeTree (𝒩 : Finset (Finset X × Finset X)) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsNodeTree 𝒩 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hA : (A ∪ B, A) ∈ 𝒩) (hB : (A ∪ B, B) ∈ 𝒩)
      (hAB : Disjoint A B) (hRA : IsNodeTree 𝒩 A RA) (hRB : IsNodeTree 𝒩 B RB) :
      IsNodeTree 𝒩 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

/-- The allowed splits of `C`: the nonempty `A ⊂ C` such that `(C, A)` and `(C, C \ A)` are nodes of
`𝒩`. -/
def nodeSplits (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) : Finset (Finset X) :=
  (univ : Finset (Finset X)).filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C, A) ∈ 𝒩 ∧ (C, C \ A) ∈ 𝒩

theorem card_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : A.card < C.card :=
  card_lt_card (mem_filter.1 h).2.2.1

theorem card_sdiff_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : (C \ A).card < C.card := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The recursion of `OptimalTreeDP` (Supplementary Algorithm S2), that of ASTRAL over the allowed
nodes: `V(C) = max {V(A) + V(C \ A) + W(A|C \ A|Cᶜ)}` over the allowed splits of `C`, with
`V({x}) = 0`. The value `⊥` means that `C` has no binary tree with nodes in `𝒩`. -/
def nodeValue (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (nodeSplits 𝒩 C).attach.sup fun A =>
      nodeValue w 𝒩 A.1 + nodeValue w 𝒩 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits A.2
  · exact card_sdiff_lt_of_mem_nodeSplits A.2

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def nodeOptimalSplits (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (nodeSplits 𝒩 C).filter fun A =>
    nodeValue w 𝒩 C = nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking (`DPTree` of Supplementary Algorithm S2), with an arbitrary choice among the
optimal splits. On a `C` of value `⊥` the result means nothing. -/
def nodeTrace (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  if h : (nodeOptimalSplits w 𝒩 C).Nonempty then
    insert C (nodeTrace w 𝒩 h.choose ∪ nodeTrace w 𝒩 (C \ h.choose))
  else {C}
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1

/-! ### Placement (Supplementary Algorithm S1) -/

/-- The weights `w` restricted to the quartet trees on the species `C`: Algorithm S1 scores a tree
on the species placed so far by the quartets on them. -/
def restrictWeight (C : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree X) : ℝ :=
  if s.taxa ⊆ C then w s else 0

/-- The tree `R` with the species `i` placed above its node `U`: the clusters containing `U` gain
`i`, and `U` and `{i}` are the children of the new node `insert i U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))

/-- The placements `𝒮` of the species `i` on `R`, one above each node. -/
def placements (R : Finset (Finset X)) (i : X) : Finset (Finset (Finset X)) :=
  R.image fun U => place R U i

/-- The nodes of all the placements of `i` on `R`: the tripartitions whose weights `Place`
computes. -/
def placementNodes (R : Finset (Finset X)) (i : X) : Finset (Finset X × Finset X) :=
  (placements R i).biUnion rootedNodes

/-- The output `O` of `Place` (Supplementary Algorithm S1): the dynamic program over the nodes of
all placements of `i` on the tree `R` on the species `C`, for the weights `w` restricted to the
quartets on `insert i C`. -/
def placeBest (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    Finset (Finset X) :=
  nodeTrace (restrictWeight (insert i C) w) (placementNodes R i) (insert i C)

/-- The statement of **Theorem 3** (`wastral:thm:3`) of Zhang, Mirarab 2022, for any quartet
weights: for a binary rooted tree `R` on the species `C` and a species `i ∉ C`, the output of
`Place` is one of the placements of `i` on `R`, and its score, for the weights restricted to
`insert i C`, is the largest among the placements. -/
def Theorem3 (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) (R : Finset (Finset X))
    (i : X), IsBinaryClusterTree 𝒞 C R → i ∉ C →
      placeBest w R C i ∈ placements R i ∧
        ∀ P ∈ placements R i, quartetSupport (restrictWeight (insert i C) w) P ≤
          quartetSupport (restrictWeight (insert i C) w) (placeBest w R C i)

/-! ### The final dynamic program (Supplementary Algorithm S2) -/

/-- The search space of the final step: the nodes of the greedy trees `T j`, each rooted at the
pendant edge of the taxon `x₀`. -/
def finalNodes (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Finset X × Finset X) :=
  univ.biUnion fun j => rootedNodes (rootedAt (T j) x₀)

/-- The output of the final step: the unrooted tree of the tree that the dynamic program over the
nodes of the greedy trees returns. -/
def finalTree (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    Finset (Finset X) :=
  unroot (nodeTrace w (finalNodes x₀ T) univ)

/-- Each internal node of `T'` is an internal node of one of the trees `T j`. -/
def NodesIn {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) : Prop :=
  ∀ P, IsVertexPartition T' P → ∃ j, IsVertexPartition (T j) P

/-- The statement of the correctness of the final dynamic program (`wastral:dp`; Zhang, Mirarab
2022, "Dynamic Programming": "The DP step computes an optimal species tree restricted to the
tripartitions of `W*`"), for any quartet weights: for at least one greedy tree, all binary, the
output is a binary tree, each of its internal nodes is an internal node of a greedy tree, and no
binary tree with that property has a larger quartet score. -/
def DynamicProgram (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (x₀ : X) (r : ℕ) (T : Fin r → Finset (Finset X)), 0 < r →
    (∀ j, IsBinaryTree (T j)) →
      IsBinaryTree (finalTree w x₀ T) ∧ NodesIn T (finalTree w x₀ T) ∧
        ∀ T', IsBinaryTree T' → NodesIn T T' →
          quartetSupport w T' ≤ quartetSupport w (finalTree w x₀ T)

end External.ZhangMirarab2022
