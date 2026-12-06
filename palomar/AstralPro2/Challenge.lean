module

public import Mathlib

/-! # ASTRAL-Pro 2 (Zhang, Mirarab 2022): the statements of record

Chao Zhang, Siavash Mirarab, *ASTRAL-Pro 2: ultrafast species tree reconstruction from multi-copy
gene family trees*, Bioinformatics 38(21) (2022), 4949-4950,
<https://doi.org/10.1093/bioinformatics/btac620>.

ASTRAL-Pro 2 estimates a species tree from gene family trees, in which a species may have several
gene copies, by maximizing ASTRAL-Pro's per-locus quartet score with wASTRAL's placement-based
search. This module states the paper's claims about the score and the algorithm, with `sorry`
proofs, in the vocabulary of Mathlib. The definitions below and the theorems are in the namespace
`AstralPro2Challenge`.

## The objects (the shared definitions below)

* Species form a finite type `S` (or `X`). A rooted tree is the set of its clusters; a *hierarchy*
  contains all the species and every singleton, has nonempty clusters, and any two of them are
  nested or disjoint. An unrooted tree is the set of the sides of its splits, trivial splits
  included (`unroot G` for a rooted tree `G`); `IsBinaryTree T` says that `T` has a rooting in which
  every cluster with at least two species has exactly two children. `IsBinaryClusterTree 𝒞 C R`:
  `R` is a binary rooted tree on the set `C` of species (any clusters allowed when `𝒞 = univ`). An
  internal node of an unrooted tree is a vertex partition (`IsVertexPartition`): the partition of
  the species by the components left when the node is deleted.
* A quartet tree `ab|cd` is the pair of its cherries; `Displays T s` says that a side of `T` meets
  `{a, b, c, d}` in a cherry of `s`; `quartetSupport w T` is the total weight of the quartet trees
  that `T` displays, and `tripartitionWeight w A B C` that of the quartet trees with one cherry
  split between two parts of the tripartition `A | B | C` and the other in the third part.
* A gene family tree `G` (`GeneFamilyTree`) has the gene copies `Fin G.m`, the clusters of a rooted
  tree on them, the species of each copy and a tag on each node, speciation (`true`) or duplication
  (`false`). ASTRAL-Pro (Zhang et al. 2020): `IsTagged` (Definition 1: binary, and a speciation has
  children with disjoint sets of species); `IsSQ` (Definition 2: four copies of four species whose
  every three have a speciation as LCA); `anchorLCA` (Definition 3: the LCA of the two
  degree-three nodes of `G↾Q`); the class `(species, anchor LCA)` of an SQ (Definition 4);
  `Matches T Q`: the topology of `Q` in `G`, read from a cherry `U ∩ Q` and mapped to species, is
  displayed by `T`; `perLocusScore` (Definition 5): the number of classes of SQs that match `T`;
  `perLocusScoreTotal 𝒢 T` its sum over the gene trees. `perLocusScoreTotalOn C 𝒢 T` counts only
  the classes on species in `C`, to score a tree on the species placed so far. `plWeight 𝒢 s` is the
  number of classes of SQs of topology `s`, summed over the gene trees: the weights for which the
  search maximizes the per-locus score.
* The search (wASTRAL, Zhang, Mirarab 2022, adopted by ASTRAL-Pro 2): `nodeTrace w 𝒩 C` is ASTRAL's
  dynamic program on the species `C` with the splits of a cluster `U` into `A`, `U \ A` allowed when
  the nodes `(U, A)`, `(U, U \ A)` are in `𝒩`; `place R U i` places the species `i` above the node
  `U` of the rooted tree `R`, `placements R i` are all of them and `placeBest w R C i` is the
  dynamic program over the nodes of all placements, for the weights restricted to `insert i C`
  (`restrictWeight`); `finalTree w x₀ T` is the dynamic program over the nodes of the trees `T j`,
  all rooted at the species `x₀`, and `NodesIn T T'` says that every internal node of `T'` is one of
  some `T j`.
* ASTRAL-Pro 2 (Section 2, with the Supplementary Material): `greedyTree w order` places the
  species one by one in the order of the list (step (i)); a scan `scan` (`IsNNIScan`) lists, for
  each tree, the trees one nearest-neighbor interchange away in the order in which the search
  examines them; `firstImproving f scan T` is the successful move, the first tree of the scan that
  scores higher for `f`; `nniPhase f scan b T` makes successful moves until there is none or `b`
  have been made, and `nniPath` lists the trees it visits (step (ii)); `greedyRound` is a round,
  steps (i) and (ii); `astralPro2 w x₀ scan b orders` runs `r` rounds with the orders `orders j` and
  the final dynamic program over their trees (steps (iii) and (iv)). For a sequence `G` of greedy
  trees, `finalOf w x₀ G r` is the final dynamic program over the first `r` of them; the number of
  rounds is chosen by the heuristic of the main text, `dynamicRounds v`, for the optimal score `v r`
  with `r` rounds (feature (ii)), which `astralPro2Dynamic` runs, or by the rule of the
  Supplementary Material, `dynamicRoundsTree t`, for the output tree `t r` with `r` rounds, which
  `astralPro2DynamicTree` runs. `restrictTo C R` is the
  restriction of a tree to the species `C` (feature (iii)); `resolveTags G H` is a resolution `H` of
  a gene tree with polytomies, a node being a speciation exactly when it is a binary node of `G`
  tagged so there (feature (iv)). `runQueries` lists the tripartitions whose weights a run reads.

## Assumed results

* `Proposition1 S`: Proposition 1 of Zhang et al. 2020 (ASTRAL-Pro): equivalent SQs have the same
  topology mapped to species.
* `Theorem3 X`: Theorem 3 of Zhang, Mirarab 2022 (wASTRAL): the placement step returns a placement
  of largest score.
* `DynamicProgram X`: the correctness of wASTRAL's final dynamic program: its output is a binary
  tree whose internal nodes are those of the greedy trees, of largest quartet score among such
  trees.

Each is a hypothesis of the theorems whose proofs use it, never an axiom; the repositories that
formalize ASTRAL-Pro and wASTRAL prove them.

## The theorems

* `section1_extends`: on a gene tree with one copy per species and only speciations, the per-locus
  score of `T` is the number of quartets of the gene tree whose topology `T` displays, and ASTRAL's
  quartet score (the number of quartet trees that both trees display). This is the compared theorem
  for the per-locus score.
* `section1_linear`: a run of ASTRAL-Pro 2 reads the weights of at most `1000 r (b + 2) n⁴`
  tripartitions, its output depends on the weights only through them, and each is a sum over the
  `k` gene trees: the work is linear in `k`.
* `section2_place`: the placement step returns a placement of largest per-locus score.
* `section2_nni`: the interchanges make at most `b` moves, each the first move of the scan that
  increases the per-locus score, end on a binary tree, and stop early only at a tree with no better
  neighbor.
* `section2_dp`: the output is a binary tree, each internal node of which is an internal node of a
  greedy tree, of largest per-locus score among such trees, hence at least each greedy tree's.
* `section2_final`: the same for greedy trees built in any way, the divide-and-conquer variant of
  step (i) included.
* `section2_dynamic`: for any binary greedy trees, the dynamic heuristic settles on `8` to `24`
  rounds, its output scores at least as well as with fewer rounds and as each greedy tree it uses,
  it continues while four more rounds improve the score, and it stops early only when the last four
  rounds did not improve it.
* `section2_dynamicTree`: the same for the rule of the Supplementary Material, which continues while
  four more rounds change the output tree, stops early only when the last four rounds did not
  change it, and settles on at least as many rounds as the heuristic on the score.
* `section2_backbone`: placing species onto a backbone tree gives a binary tree whose restriction to
  the backbone's species is the backbone, reading at most `4 n²` weights per species added.
* `section2_polytomy`: every binary resolution of a gene tree with polytomies, tagged as
  ASTRAL-Pro 2 does, has the same per-locus score.
-/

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

namespace AstralPro2Challenge

open Finset
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The per-locus score extends the quartet score** (Section 1): on a gene tree with one copy per
species, given by a hierarchy, and every node tagged as speciation, the per-locus quartet score of a
tree `T` is the number of quartets of the gene tree whose topology, mapped to species, `T`
displays, and it is ASTRAL's quartet score: the number of quartet trees on the species of the gene
tree that both trees display. -/
theorem section1_extends (G : GeneFamilyTree S) (hG : IsHierarchy G.clusters)
    (hinj : Function.Injective G.species) (hspec : ∀ U, G.isSpeciation U = true)
    (T : Finset (Finset S)) :
    G.perLocusScore T =
        (univ.filter fun Q : Finset (Fin G.m) => Q.card = 4 ∧ G.Matches T Q).card ∧
      (G.perLocusScore T : ℝ) = quartetSupport (geneQuartetWeight G) T := by
  sorry

/-- **The work grows linearly with the number of genes** (Section 1), given Theorem 3 of wASTRAL:
for any number `k` of gene trees, a run with `r` rounds on orders of all the `n` species, a scan of
the interchanges and a budget of `b` interchanges reads the weights of at most
`1000 r (b + 2) n⁴` tripartitions; its output is the same for any weights that agree with the
per-locus weights on them; and each per-locus weight is a sum of `k` weights, one per gene tree. -/
theorem section1_linear (hT3 : Theorem3 S) {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (x₀ : S)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan) (b : ℕ) {r : ℕ}
    {orders : Fin r → List S} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    (runQueries (plWeight 𝒢) x₀ scan b orders).card ≤ 1000 * r * (b + 2) * Fintype.card S ^ 4 ∧
      (∀ w' : QuartetTree S → ℝ,
        (∀ q ∈ runQueries (plWeight 𝒢) x₀ scan b orders,
          tripWeight w' q = tripWeight (plWeight 𝒢) q) →
          astralPro2 w' x₀ scan b orders = astralPro2 (plWeight 𝒢) x₀ scan b orders) ∧
      ∀ q : Tripartition S,
        tripWeight (plWeight 𝒢) q = ∑ g, tripWeight (fun s => (classWeight (𝒢 g) s : ℝ)) q := by
  sorry

/-- **Each species is placed where it maximizes the per-locus score** (Section 2, step (i)), given
Proposition 1 of ASTRAL-Pro and Theorem 3 of wASTRAL: for tagged gene trees, a binary tree `R` on
the species `C` and a species `i ∉ C`, the placement step returns a placement of `i` on `R` whose
per-locus score on the species `insert i C` is the largest among the placements. -/
theorem section2_place (hP1 : Proposition1 S) (hT3 : Theorem3 S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)}
    {C : Finset S} {R : Finset (Finset S)} (hR : IsBinaryClusterTree 𝒞 C R) {i : S}
    (hi : i ∉ C) :
    placeBest (plWeight 𝒢) R C i ∈ placements R i ∧
      ∀ P ∈ placements R i, perLocusScoreTotalOn (insert i C) 𝒢 P ≤
        perLocusScoreTotalOn (insert i C) 𝒢 (placeBest (plWeight 𝒢) R C i) := by
  sorry

/-- **The interchanges improve the per-locus score** (Section 2, step (ii), and Supplementary
Material, default greedy tree search, step 4: "perform NNI moves to improve the A-Pro objective
score and stop when no improvement is possible or reaching m = O(√n) successful NNI moves. We
examine NNIs of all previously unexplored branches in post-order and stop once we find a NNI move
that improves the A-Pro objective score (i.e., a successful move)."), given Proposition 1 of
ASTRAL-Pro: from a binary tree `T`, for a scan of the interchanges and a budget of `b` moves, the
interchanges make at most `b` moves; each is the first successful move of the scan, to a
neighboring tree of strictly larger per-locus score, the trees before it in the scan having no
larger score than the current tree; they end on a binary tree; and if they stop before the budget
is spent, no neighbor of the last tree has a larger score. -/
theorem section2_nni (hP1 : Proposition1 S) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) {scan : Finset (Finset S) → List (Finset (Finset S))}
    (hscan : IsNNIScan scan) (b : ℕ) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    let f := quartetSupport (plWeight 𝒢)
    (nniPath f scan b T).head? = some T ∧
      (nniPath f scan b T).getLast? = some (nniPhase f scan b T) ∧
      (nniPath f scan b T).length ≤ b + 1 ∧
      List.IsChain (fun T₁ T₂ => T₂ ∈ nniNeighbors T₁ ∧
        ∃ l₁ l₂, scan T₁ = l₁ ++ T₂ :: l₂ ∧ perLocusScoreTotal 𝒢 T₁ < perLocusScoreTotal 𝒢 T₂ ∧
          ∀ T' ∈ l₁, perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 T₁) (nniPath f scan b T) ∧
      IsBinaryTree (nniPhase f scan b T) ∧
      ((nniPath f scan b T).length ≤ b →
        ∀ T' ∈ nniNeighbors (nniPhase f scan b T),
          perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (nniPhase f scan b T)) := by
  sorry

/-- **The final tree** (Section 2, steps (iii) and (iv)), given Proposition 1 of ASTRAL-Pro,
Theorem 3 of wASTRAL and the correctness of its final dynamic program: for tagged gene trees, a scan
of the interchanges and `r ≥ 1` rounds on orders of all the species, the output is a binary tree,
each of its internal nodes is an internal node of one of the `r` greedy trees, its per-locus score
is the largest among the binary trees with that property, and so at least that of each greedy
tree. -/
theorem section2_dp (hP1 : Proposition1 S) (hT3 : Theorem3 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan) (b : ℕ) {r : ℕ}
    (hr : 0 < r) {orders : Fin r → List S} (hnd : ∀ j, (orders j).Nodup)
    (hall : ∀ j x, x ∈ orders j) :
    let T := fun j => greedyRound (plWeight 𝒢) scan b (orders j)
    IsBinaryTree (astralPro2 (plWeight 𝒢) x₀ scan b orders) ∧
      NodesIn T (astralPro2 (plWeight 𝒢) x₀ scan b orders) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ scan b orders)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤
        perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ scan b orders) := by
  sorry

/-- **The final step for greedy trees from any strategy** (Section 2, steps (i) and (iv)), given
Proposition 1 of ASTRAL-Pro and the correctness of wASTRAL's final dynamic program: for tagged gene
trees and any `r ≥ 1` binary greedy trees, however they were built (the divide-and-conquer variant
of step (i) for `n ≥ 100` included), the final tree is a binary tree whose internal nodes are
internal nodes of the greedy trees, of largest per-locus score among such trees, hence at least
that of each greedy tree. -/
theorem section2_final (hP1 : Proposition1 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {r : ℕ} (hr : 0 < r)
    {T : Fin r → Finset (Finset S)} (hT : ∀ j, IsBinaryTree (T j)) :
    IsBinaryTree (finalTree (plWeight 𝒢) x₀ T) ∧ NodesIn T (finalTree (plWeight 𝒢) x₀ T) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T) := by
  sorry

/-- **The dynamic number of rounds** (Section 2, feature (ii): "(a) start with four rounds and
perform the DP algorithm to get an optimal score; (b) run another four rounds and perform DP using
bipartitions from all previous rounds; (c) repeat step (b) until no improvement to the optimal score
is obtained or step (b) has been repeated five times"), given Proposition 1 of ASTRAL-Pro and the
correctness of wASTRAL's final dynamic program: for tagged gene trees and a sequence `G` of binary
greedy trees (those of the rounds, `greedyRound (plWeight 𝒢) scan b (orders j)`, or built in any
other way), the heuristic settles on `8` to `24` rounds; its output is a binary tree whose per-locus
score is at least that of the output with any smaller number of rounds and that of each greedy tree
it uses; every repetition of step (b) before the last improved the score; and if it stops before
`24` rounds, the last four rounds did not improve the score. -/
theorem section2_dynamic (hP1 : Proposition1 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S)
    {G : ℕ → Finset (Finset S)} (hG : ∀ j, IsBinaryTree (G j)) :
    let t := finalOf (plWeight 𝒢) x₀ G
    let v := fun r => quartetSupport (plWeight 𝒢) (t r)
    let out := astralPro2Dynamic (plWeight 𝒢) x₀ G
    8 ≤ dynamicRounds v ∧ dynamicRounds v ≤ 24 ∧ IsBinaryTree out ∧
      (∀ r, 0 < r → r ≤ dynamicRounds v → perLocusScoreTotal 𝒢 (t r) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ j < dynamicRounds v, perLocusScoreTotal 𝒢 (G j) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRounds v →
        perLocusScoreTotal 𝒢 (t (4 * m)) < perLocusScoreTotal 𝒢 (t (4 + 4 * m))) ∧
      (dynamicRounds v < 24 →
        perLocusScoreTotal 𝒢 out = perLocusScoreTotal 𝒢 (t (dynamicRounds v - 4))) := by
  sorry

/-- **The number of rounds of the Supplementary Material** (the overall optimization algorithm:
"2. perform the default DP tree search procedure [...] again (i.e., with an additional r round) to
get an updated tree with an enlarged set of tripartitions that also includes tripartitions from all
previous rounds; 3. repeat step 2 until the updated tree does not change compared to the previous
tree or step 2 is repeated 5 times"), given Proposition 1 of ASTRAL-Pro and the correctness of
wASTRAL's final dynamic program: for tagged gene trees and a sequence `G` of binary greedy trees,
with `r = 4` rounds at each step, the rule settles on `8` to `24` rounds; its output is a binary
tree whose per-locus score is at least that of the output with any smaller number of rounds and that
of each greedy tree it uses; every repetition of step 2 before the last changed the tree; if it
stops before `24` rounds, its output is the tree of four rounds earlier; and the heuristic of the
main text on the score (`section2_dynamic`) settles on no more rounds. -/
theorem section2_dynamicTree (hP1 : Proposition1 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S)
    {G : ℕ → Finset (Finset S)} (hG : ∀ j, IsBinaryTree (G j)) :
    let t := finalOf (plWeight 𝒢) x₀ G
    let out := astralPro2DynamicTree (plWeight 𝒢) x₀ G
    8 ≤ dynamicRoundsTree t ∧ dynamicRoundsTree t ≤ 24 ∧ IsBinaryTree out ∧
      (∀ r, 0 < r → r ≤ dynamicRoundsTree t →
        perLocusScoreTotal 𝒢 (t r) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ j < dynamicRoundsTree t, perLocusScoreTotal 𝒢 (G j) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRoundsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRoundsTree t < 24 → out = t (dynamicRoundsTree t - 4)) ∧
      dynamicRounds (fun r => quartetSupport (plWeight 𝒢) (t r)) ≤ dynamicRoundsTree t := by
  sorry

/-- **Adding taxa onto a backbone tree** (Section 2, feature (iii)), given Theorem 3 of wASTRAL:
placing species onto a binary backbone tree `R₀` on the species `C₀`, each by the placement step,
gives a binary tree on all of them whose restriction to `C₀` is the backbone, and reads the weights
of at most `4 n²` tripartitions per species added, for `n` species. -/
theorem section2_backbone (hT3 : Theorem3 S) (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {C₀ : Finset S} {R₀ : Finset (Finset S)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List S}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    IsBinaryClusterTree univ (C₀ ∪ l.toFinset) (greedyFrom w (C₀, R₀) l).2 ∧
      restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ ∧
      (greedyQueries w (C₀, R₀) l).card ≤ l.length * (4 * Fintype.card S ^ 2) := by
  sorry

omit [Fintype S] in
/-- **Polytomies** (Section 2, feature (iv)): a gene tree with polytomies, resolved into any binary
tree whose new nodes and polytomies are tagged as duplications, has the same per-locus score for
every tree, whatever the resolution. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  sorry

end AstralPro2Challenge
