module

public import Mathlib

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/AstralPro2/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2):
rooted and unrooted trees and quartet trees; ASTRAL-Pro's tagged gene family trees and per-locus
quartet score; wASTRAL's placement and final dynamic program, with the statements assumed from it;
the algorithm of ASTRAL-Pro 2; and the tripartitions a run asks for. They are in the namespace
`AstralPro2Challenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library uses the
definitions of `Phylogenetics` and of its own modules, which have the same text, and proves that
the two agree (`AstralPro2.Bridge`). -/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralPro2Challenge

open Finset
open scoped Classical

section Trees

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H` strictly
contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree `G`: the sides of the splits induced by its non-root
clusters. -/
def unroot {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- A rooted binary tree on the leaves `L`, given by its clusters: a hierarchy in which every
cluster with at least two leaves is the union of two disjoint clusters. -/
def IsBinaryHierarchy {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) : Prop :=
  IsHierarchy G ∧ ∀ A ∈ G, 2 ≤ #A → ∃ B ∈ G, ∃ C ∈ G, Disjoint B C ∧ B ∪ C = A

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- The smallest cluster of `H` containing `T`: the intersection of the clusters of `H` that
contain `T`. -/
def lca (H : Finset (Finset X)) (T : Finset X) : Finset X :=
  (H.filter (T ⊆ ·)).inf id

/-- The rooting of an unrooted tree at the taxon `r`: its sides avoiding `r`, with the root and
`{r}`. -/
def rootedAt (T : Finset (Finset X)) (r : X) : Finset (Finset X) :=
  insert univ (insert {r} (T.filter fun A => r ∉ A))

/-- A vertex of degree at least three of the tree `T`: the partition of the taxa according to the
components of the tree with the vertex deleted. -/
structure IsVertexPartition (T P : Finset (Finset X)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

omit [Fintype X] in
/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The tree (given by the sides of its splits) displays the quartet tree `ab|cd`: some split
restricts to `ab|cd`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- The weighted quartet score of `T`: the sum, over the quartet trees that `T` displays, of the
weight `w`. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C

/-- The quartet tree `s` is associated to the tripartition `(A|B|C)`: one cherry has its taxa in two
of the parts, and the other cherry lies in the third part. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s

/-- The weight `W(A|B|C)` of a tripartition: the total weight of the quartet trees associated to
it. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- `R` is a binary rooted tree on the taxa `C`, given by its clusters, whose clusters other than
`C` lie in `𝒞`. -/
inductive IsBinaryClusterTree (𝒞 : Finset (Finset X)) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsBinaryClusterTree 𝒞 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hAB : Disjoint A B)
      (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) :
      IsBinaryClusterTree 𝒞 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

end Trees

section GeneTrees

/-- A rooted gene family tree with tagged internal nodes (Zhang et al. 2020): its gene copies
`ℒ_G = {1, …, m}`, its clusters, the species `α_G` of each gene copy, and the tag of each node,
`true` for speciation and `false` for duplication. -/
structure GeneFamilyTree (S : Type*) where
  /-- The number `m_G` of gene copies, the leaves of the tree. -/
  m : ℕ
  /-- The clusters of the rooted tree: the sets of leaves below its nodes. -/
  clusters : Finset (Finset (Fin m))
  /-- `α_G`: the species in which each gene copy is sampled. -/
  species : Fin m → S
  /-- The tag of each node, given by its cluster: `true` for speciation, `false` for
  duplication. -/
  isSpeciation : Finset (Fin m) → Bool

namespace GeneFamilyTree

variable {S : Type*} [DecidableEq S] (G : GeneFamilyTree S)

/-- `α_G(A)`: the species of the gene copies in `A`. -/
def speciesOf (A : Finset (Fin G.m)) : Finset S := A.image G.species

/-- Definition 1 of Zhang et al. 2020, tagged trees: `G` is a rooted binary tree, and a node tagged
as speciation has two children whose sets of species are disjoint. -/
def IsTagged : Prop :=
  IsBinaryHierarchy G.clusters ∧
    ∀ U ∈ G.clusters, G.isSpeciation U = true →
      ∀ A ∈ childClusters G.clusters U, ∀ B ∈ childClusters G.clusters U, A ≠ B →
        Disjoint (G.speciesOf A) (G.speciesOf B)

/-- Definition 2 of Zhang et al. 2020, speciation-driven quartets: a quartet `Q` of `G` is an SQ
when its four gene copies are in four distinct species and the LCA of any three of them is a
speciation node. -/
def IsSQ (Q : Finset (Fin G.m)) : Prop :=
  Q.card = 4 ∧ (G.speciesOf Q).card = 4 ∧
    ∀ T ⊆ Q, T.card = 3 → G.isSpeciation (lca G.clusters T) = true

/-- The anchors of the quartet `Q` on `G`: the nodes of `G` at the two degree-three nodes of `G↾Q`,
whose clusters are the sets `U ∩ Q` with two or three elements. -/
def anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  ((G.clusters.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).image (lca G.clusters)

/-- Definition 3 of Zhang et al. 2020, the anchor LCA `ψ_G(Q)`: the LCA of the anchors of `Q`. -/
def anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  lca G.clusters ((G.anchors Q).sup id)

/-- Definition 4 of Zhang et al. 2020, equivalent SQs: SQs on the same four species with the same
anchor LCA. -/
def Equivalent (Q₁ Q₂ : Finset (Fin G.m)) : Prop :=
  G.IsSQ Q₁ ∧ G.IsSQ Q₂ ∧ G.speciesOf Q₁ = G.speciesOf Q₂ ∧ G.anchorLCA Q₁ = G.anchorLCA Q₂

/-- The equivalence class of an SQ: the pair `(α_G(Q), ψ_G(Q))`. -/
def classOf (Q : Finset (Fin G.m)) : Finset S × Finset (Fin G.m) :=
  (G.speciesOf Q, G.anchorLCA Q)

/-- The cherries of the quartet `Q` in `G`: the sets `U ∩ Q` with two elements, for `U` a cluster
of `G`. A cherry `P` gives the topology `P | Q \ P` of `G↾Q`. -/
def cherries (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.clusters.image (· ∩ Q)).filter fun P => P.card = 2

/-- `Ω(G↾Q) ≃ T↾α_G(Q)`: the topology of `Q` in `G`, mapped to species, is displayed by `T`. -/
def Matches (T : Finset (Finset S)) (Q : Finset (Fin G.m)) : Prop :=
  ∃ P ∈ G.cherries Q, ∃ A ∈ T,
    A ∩ G.speciesOf Q = G.speciesOf P ∨ A ∩ G.speciesOf Q = G.speciesOf (Q \ P)

/-- Definition 5 of Zhang et al. 2020, the per-locus quartet score `q(T, G)`: the number of
equivalence classes `(α_G(Q), ψ_G(Q))` of SQs `Q` whose topology matches `T`. -/
def perLocusScore (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.Matches T Q).image G.classOf).card

end GeneFamilyTree

variable {S : Type*} [DecidableEq S]

/-- The per-locus quartet score with respect to a set of gene trees: `q(T, 𝒢) = ∑ q(T, G)`. -/
def perLocusScoreTotal {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (T : Finset (Finset S)) : ℕ :=
  ∑ g, (𝒢 g).perLocusScore T

/-- The statement of Proposition 1 of Zhang et al. 2020: equivalent SQs on a tagged tree have the
same topology, mapped to species. -/
def Proposition1 (S : Type*) [DecidableEq S] : Prop :=
  ∀ G : GeneFamilyTree S, G.IsTagged → ∀ Q₁ Q₂, G.Equivalent Q₁ Q₂ →
    ∀ P₁ ∈ G.cherries Q₁, ∀ P₂ ∈ G.cherries Q₂,
      G.speciesOf P₁ = G.speciesOf P₂ ∨ G.speciesOf P₁ = G.speciesOf (Q₂ \ P₂)

/-- The per-locus quartet score of a tree `T` on the species `C`: the equivalence classes of SQs
whose four species lie in `C` and whose topology matches `T`. -/
def perLocusScoreOn (C : Finset S) (G : GeneFamilyTree S) (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.speciesOf Q ⊆ C ∧ G.Matches T Q).image G.classOf).card

/-- The per-locus quartet score of a tree `T` on the species `C` with respect to a set of gene
trees. -/
def perLocusScoreTotalOn {k : ℕ} (C : Finset S) (𝒢 : Fin k → GeneFamilyTree S)
    (T : Finset (Finset S)) : ℕ :=
  ∑ g, perLocusScoreOn C (𝒢 g) T

/-- The quartet tree `s` is the topology of the quartet `Q` of `G` mapped to species. -/
def HasTopology (G : GeneFamilyTree S) (Q : Finset (Fin G.m)) (s : QuartetTree S) : Prop :=
  ∃ P ∈ G.cherries Q, s.val = {G.speciesOf P, G.speciesOf (Q \ P)}

/-- The weight of the quartet tree `s` for the gene tree `G`: the number of equivalence classes of
SQs of `G` with topology `s`. -/
def classWeight (G : GeneFamilyTree S) (s : QuartetTree S) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ HasTopology G Q s).image G.classOf).card

/-- The weight of the quartet tree `s` for a set of gene trees: the sum of the weights. -/
def plWeight {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  ∑ g, (classWeight (𝒢 g) s : ℝ)

/-- The weight of ASTRAL's quartet score for one gene tree with one copy per species: `1` on each
quartet tree on the species of the gene tree that the gene tree, its clusters mapped to species,
displays. -/
def geneQuartetWeight [Fintype S] (G : GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  if s.taxa ⊆ G.speciesOf univ ∧ Displays (G.clusters.image G.speciesOf) s then 1 else 0

/-- A resolution `H` of the gene tree `G`, tagged as ASTRAL-Pro 2 does: a node of `H` is a
speciation exactly when it is a node of `G` with two children in `G` tagged as speciation there. -/
def resolveTags (G : GeneFamilyTree S) (H : Finset (Finset (Fin G.m))) : GeneFamilyTree S where
  m := G.m
  clusters := H
  species := G.species
  isSpeciation U :=
    decide (U ∈ G.clusters ∧ (childClusters G.clusters U).card = 2) && G.isSpeciation U

end GeneTrees

section Search

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The nodes of a rooted tree `R`: the pairs `(U, A)` of a cluster `U` and one of its children
`A`. -/
def rootedNodes (R : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  R.biUnion fun U => (childClusters R U).image fun A => (U, A)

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

/-- The recursion of ASTRAL over the allowed nodes (wASTRAL's `OptimalTreeDP`):
`V(C) = max {V(A) + V(C \ A) + W(A|C \ A|Cᶜ)}` over the allowed splits of `C`, with `V({x}) = 0`. -/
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

/-- Backtracking, with an arbitrary choice among the optimal splits. -/
def nodeTrace (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  if h : (nodeOptimalSplits w 𝒩 C).Nonempty then
    insert C (nodeTrace w 𝒩 h.choose ∪ nodeTrace w 𝒩 (C \ h.choose))
  else {C}
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1

/-- The weights `w` restricted to the quartet trees on the species `C`. -/
def restrictWeight (C : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree X) : ℝ :=
  if s.taxa ⊆ C then w s else 0

/-- The tree `R` with the species `i` placed above its node `U`: the clusters containing `U` gain
`i`, and `U` and `{i}` are the children of the new node `insert i U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))

/-- The placements of the species `i` on `R`, one above each node. -/
def placements (R : Finset (Finset X)) (i : X) : Finset (Finset (Finset X)) :=
  R.image fun U => place R U i

/-- The nodes of all the placements of `i` on `R`. -/
def placementNodes (R : Finset (Finset X)) (i : X) : Finset (Finset X × Finset X) :=
  (placements R i).biUnion rootedNodes

/-- The placement step (wASTRAL's `Place`): the dynamic program over the nodes of all placements of
`i` on the tree `R` on the species `C`, for the weights restricted to `insert i C`. -/
def placeBest (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    Finset (Finset X) :=
  nodeTrace (restrictWeight (insert i C) w) (placementNodes R i) (insert i C)

/-- The statement of Theorem 3 of wASTRAL (Zhang, Mirarab 2022): the placement step returns a
placement of largest score, for the weights restricted to the species placed. -/
def Theorem3 (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) (R : Finset (Finset X))
    (i : X), IsBinaryClusterTree 𝒞 C R → i ∉ C →
      placeBest w R C i ∈ placements R i ∧
        ∀ P ∈ placements R i, quartetSupport (restrictWeight (insert i C) w) P ≤
          quartetSupport (restrictWeight (insert i C) w) (placeBest w R C i)

/-- The search space of the final step: the nodes of the greedy trees `T j`, each rooted at the
taxon `x₀`. -/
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

/-- The statement of the correctness of wASTRAL's final dynamic program: its output is a binary
tree whose internal nodes are internal nodes of the greedy trees, of largest quartet score among
such trees. -/
def DynamicProgram (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (x₀ : X) (r : ℕ) (T : Fin r → Finset (Finset X)), 0 < r →
    (∀ j, IsBinaryTree (T j)) →
      IsBinaryTree (finalTree w x₀ T) ∧ NodesIn T (finalTree w x₀ T) ∧
        ∀ T', IsBinaryTree T' → NodesIn T T' →
          quartetSupport w T' ≤ quartetSupport w (finalTree w x₀ T)

/-- Placing the species of a list one by one, each by the placement step, from the tree `R` on the
species `C`. -/
def greedyFrom (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset X × Finset (Finset X)
  | t, [] => t
  | (C, R), i :: rest => greedyFrom w (insert i C, placeBest w R C i) rest

/-- A round of the greedy search: starting from the tree with the first species alone, place the
others one by one, in the order of the list. -/
def greedyTree (w : QuartetTree X → ℝ) : List X → Finset (Finset X)
  | [] => ∅
  | x :: rest => (greedyFrom w ({x}, {{x}}) rest).2

/-- The restriction of a tree, given by its clusters, to the species `C`: the nonempty traces of
its clusters on `C`. -/
def restrictTo (C : Finset X) (R : Finset (Finset X)) : Finset (Finset X) :=
  (R.image (· ∩ C)).filter Finset.Nonempty

/-- `A₁`, `A₂`, `B₁` are sides of edges around the internal edge with side `A₁ ∪ A₂`: the four
subtrees around it are `A₁`, `A₂`, `B₁` and `(A₁ ∪ A₂)ᶜ \ B₁`. -/
def IsNNI (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Prop :=
  A₁ ∈ T ∧ A₂ ∈ T ∧ B₁ ∈ T ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ T ∧ B₁ ⊂ (A₁ ∪ A₂)ᶜ ∧
    (A₁ ∪ A₂)ᶜ \ B₁ ∈ T

/-- The nearest-neighbor interchange that swaps `A₂` and `B₁` across the edge with side
`A₁ ∪ A₂`. -/
def nniMove (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Finset (Finset X) :=
  insert (A₁ ∪ B₁) (insert (A₁ ∪ B₁)ᶜ ((T.erase (A₁ ∪ A₂)).erase (A₁ ∪ A₂)ᶜ))

/-- The trees one nearest-neighbor interchange away from `T`. -/
def nniNeighbors (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  ((T ×ˢ T ×ˢ T).filter fun t => IsNNI T t.1 t.2.1 t.2.2).image fun t => nniMove T t.1 t.2.1 t.2.2

/-- A scan of the nearest-neighbor interchanges: for each tree, the trees one interchange away, in
the order in which the search examines them (the branches in post order, in the Supplementary
Material). -/
def IsNNIScan (scan : Finset (Finset X) → List (Finset (Finset X))) : Prop :=
  ∀ T T', T' ∈ scan T ↔ T' ∈ nniNeighbors T

/-- The successful move from `T`: the first tree of the scan of `T` that scores higher. -/
def firstImproving (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (T : Finset (Finset X)) : Option (Finset (Finset X)) :=
  (scan T).find? fun T' => decide (f T < f T')

/-- The trees visited by the interchanges, with the score `f`, the scan `scan` and the budget `b` of
moves: while the budget lasts, move to the first tree of the scan that scores higher, and stop when
there is none. -/
def nniPath (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X))) :
    ℕ → Finset (Finset X) → List (Finset (Finset X))
  | 0, T => [T]
  | b + 1, T =>
    match firstImproving f scan T with
    | some T' => T :: nniPath f scan b T'
    | none => [T]

/-- The tree on which the interchanges end. -/
def nniPhase (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X))) :
    ℕ → Finset (Finset X) → Finset (Finset X)
  | 0, T => T
  | b + 1, T =>
    match firstImproving f scan T with
    | some T' => nniPhase f scan b T'
    | none => T

/-- One round of the greedy search, steps (i) and (ii) of ASTRAL-Pro 2: the greedy tree built by
placing the species in the order `order`, then improved by at most `b` interchanges, examined in the
order of the scan `scan`. -/
def greedyRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (b : ℕ) (order : List X) : Finset (Finset X) :=
  nniPhase (quartetSupport w) scan b (unroot (greedyTree w order))

/-- ASTRAL-Pro 2 with `r` rounds, steps (iii) and (iv): the final step over the greedy trees of the
rounds. -/
def astralPro2 (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) : Finset (Finset X) :=
  finalTree w x₀ fun j => greedyRound w scan b (orders j)

/-- The output of the final step over the first `r` trees of the sequence `G` of greedy trees. -/
def finalOf (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) (r : ℕ) :
    Finset (Finset X) :=
  finalTree w x₀ fun j : Fin r => G j

/-- The number of repetitions of step (b) in the dynamic heuristic: the first `m` from `1` to `5`
with no improvement, `v (4 + 4 m) ≤ v (4 m)`, or `5` if each of them improves. -/
def dynamicRepeats (v : ℕ → ℝ) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (v (4 + 4 * m) ≤ v (4 * m))).getD 5

/-- The number of rounds that the dynamic heuristic settles on. -/
def dynamicRounds (v : ℕ → ℝ) : ℕ := 4 + 4 * dynamicRepeats v

/-- The number of repetitions of step 2 in the overall algorithm of the Supplementary Material, for
the output `t r` with `r` rounds: the first `m` from `1` to `5` at which the updated tree does not
change, `t (4 + 4 m) = t (4 m)`, or `5` if it changes at each of them. -/
def dynamicRepeatsTree (t : ℕ → Finset (Finset X)) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (t (4 + 4 * m) = t (4 * m))).getD 5

/-- The number of rounds that the rule of the Supplementary Material settles on. -/
def dynamicRoundsTree (t : ℕ → Finset (Finset X)) : ℕ := 4 + 4 * dynamicRepeatsTree t

/-- ASTRAL-Pro 2 with the dynamic heuristic of the main text for the number of rounds, over the
sequence `G` of greedy trees. -/
def astralPro2Dynamic (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    Finset (Finset X) :=
  finalOf w x₀ G (dynamicRounds fun r => quartetSupport w (finalOf w x₀ G r))

/-- ASTRAL-Pro 2 with the rule of the Supplementary Material for the number of rounds, over the
sequence `G` of greedy trees. -/
def astralPro2DynamicTree (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    Finset (Finset X) :=
  finalOf w x₀ G (dynamicRoundsTree (finalOf w x₀ G))

/-- A tripartition `A | B | D`, as a triple. -/
abbrev Tripartition (X : Type*) := Finset X × Finset X × Finset X

/-- The weight of a tripartition. -/
def tripWeight (w : QuartetTree X → ℝ) (q : Tripartition X) : ℝ :=
  tripartitionWeight w q.1 q.2.1 q.2.2

/-- The tripartitions that a round of placements asks for. -/
def greedyQueries (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset (Tripartition X)
  | _, [] => ∅
  | (C, R), i :: rest =>
    (placementNodes R i).image (fun p => (p.2, p.1 \ p.2, insert i C \ p.1)) ∪
      greedyQueries w (insert i C, placeBest w R C i) rest

/-- The tripartitions of the nodes of a tree rooted at `x₀`. -/
def treeQueries (x₀ : X) (T : Finset (Finset X)) : Finset (Tripartition X) :=
  (rootedNodes (rootedAt T x₀)).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that the interchanges ask for: at each step, those of the current tree and
of all its neighbors, before the step continues from the successful move. -/
def nniQueries (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) :
    ℕ → Finset (Finset X) → Finset (Tripartition X)
  | 0, _ => ∅
  | b + 1, T =>
    treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀) ∪
      match firstImproving (quartetSupport w) scan T with
      | some T' => nniQueries w x₀ scan b T'
      | none => ∅

/-- The tripartitions that a round asks for. -/
def roundQueries (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) :
    List X → Finset (Tripartition X)
  | [] => ∅
  | x :: rest =>
    greedyQueries w ({x}, {{x}}) rest ∪ nniQueries w x₀ scan b (unroot (greedyTree w (x :: rest)))

/-- The tripartitions that the final dynamic program asks for. -/
def finalQueries (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Tripartition X) :=
  (finalNodes x₀ T).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that a run of ASTRAL-Pro 2 with `r` rounds asks for. -/
def runQueries (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) : Finset (Tripartition X) :=
  (univ.biUnion fun j => roundQueries w x₀ scan b (orders j)) ∪
    finalQueries x₀ fun j => greedyRound w scan b (orders j)

end Search

end AstralPro2Challenge
-- END SHARED DEFINITIONS
