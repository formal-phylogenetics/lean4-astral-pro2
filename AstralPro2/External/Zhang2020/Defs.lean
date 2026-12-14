module

public import Phylogenetics.Hierarchy.Basic
public import Phylogenetics.Tree.Defs

/-!
# ASTRAL-Pro: tagged gene family trees and the per-locus quartet score

After C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: quartet-based species-tree
inference despite paralogy*, Mol. Biol. Evol. 37 (2020), 3292-3307, Materials and Methods,
"Notations and Definitions" and "Per-Locus Quartet Score". ASTRAL-Pro 2 optimizes this score.

A gene family tree `G` has the leaves `ℒ_G = {1, …, m_G}` (here `Fin G.m`), the map
`α_G : ℒ_G → S` giving the species of each gene copy (`GeneFamilyTree.species`), and a tag on each
internal node, speciation or duplication (`GeneFamilyTree.isSpeciation`). The rooted tree is given
by its clusters, as in `Phylogenetics.IsHierarchy`, and a node by its cluster.

* `GeneFamilyTree.IsTagged`: Definition 1 (a tagged binary tree: a speciation node has children
  with disjoint sets of species).
* `GeneFamilyTree.IsSQ`: Definition 2 (speciation-driven quartets, SQs).
* `GeneFamilyTree.anchors`, `GeneFamilyTree.anchorLCA`: the anchors of a quartet, the two
  degree-three nodes of `G↾Q`, and their LCA, `ψ_G(Q)` (Definition 3).
* `GeneFamilyTree.Equivalent`: Definition 4 (equivalent SQs).
* `GeneFamilyTree.Matches`, `GeneFamilyTree.perLocusScore`: Definition 5 (the per-locus quartet
  score `q(S, G)`, the number of equivalence classes `(α_G(Q), ψ_G(Q))` of SQs whose topology,
  mapped to species, is that of the species tree), and `perLocusScoreTotal`, its sum over the
  gene trees.
* `Proposition1`: the statement of Proposition 1 (equivalent SQs have the same topology, mapped to
  species), which `External.Zhang2020.proposition1` proves from ASTRAL-Pro's formalization
  (`AstralPro2.External.Zhang2020.Results`).

The topology of a quartet `Q` in the rooted binary tree `G` is read from its cherries: the sets
`U ∩ Q` with two elements, for `U` a cluster of `G` (`GeneFamilyTree.cherries`). A cherry `P` gives
the quartet topology `P | Q \ P`, and `Ω(G↾Q)` is it mapped to species.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.Zhang2020

open Phylogenetics

/-- A rooted gene family tree with tagged internal nodes (Zhang et al. 2020, "Notations and
Definitions"): its gene copies `ℒ_G = {1, …, m}`, its clusters, the species `α_G` of each gene
copy, and the tag of each node, `true` for speciation and `false` for duplication. -/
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

/-- **Definition 1** (`astral-pro:def1`), tagged trees: `G` is a rooted binary tree, and a node tagged
as speciation has two children whose sets of species are disjoint. -/
def IsTagged : Prop :=
  IsBinaryHierarchy G.clusters ∧
    ∀ U ∈ G.clusters, G.isSpeciation U = true →
      ∀ A ∈ childClusters G.clusters U, ∀ B ∈ childClusters G.clusters U, A ≠ B →
        Disjoint (G.speciesOf A) (G.speciesOf B)

/-- **Definition 2** (`astral-pro:def2`), speciation-driven quartets: a quartet `Q` of `G` is an SQ when
its four gene copies are in four distinct species and the LCA of any three of them is a speciation
node. -/
def IsSQ (Q : Finset (Fin G.m)) : Prop :=
  Q.card = 4 ∧ (G.speciesOf Q).card = 4 ∧
    ∀ T ⊆ Q, T.card = 3 → G.isSpeciation (lca G.clusters T) = true

/-- The anchors of the quartet `Q` on `G` (Zhang et al. 2020, "Notations and Definitions"): the
nodes of `G` at the two degree-three nodes of `G↾Q`. The clusters of `G↾Q` are the sets `U ∩ Q`;
those with two or three elements are its degree-three nodes, and each is at the node
`lca G (U ∩ Q)` of `G`. -/
def anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  ((G.clusters.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).image (lca G.clusters)

/-- **Definition 3** (`astral-pro:def3`), the anchor LCA `ψ_G(Q)`: the LCA of the anchors of `Q`, the
smallest cluster of `G` that contains both. -/
def anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  lca G.clusters ((G.anchors Q).sup id)

/-- **Definition 4** (`astral-pro:def4`), equivalent SQs: SQs on the same four species with the same
anchor LCA. -/
def Equivalent (Q₁ Q₂ : Finset (Fin G.m)) : Prop :=
  G.IsSQ Q₁ ∧ G.IsSQ Q₂ ∧ G.speciesOf Q₁ = G.speciesOf Q₂ ∧ G.anchorLCA Q₁ = G.anchorLCA Q₂

/-- The equivalence class of an SQ, as Zhang et al. 2020 denote it: the pair
`(α_G(Q), ψ_G(Q))`. -/
def classOf (Q : Finset (Fin G.m)) : Finset S × Finset (Fin G.m) :=
  (G.speciesOf Q, G.anchorLCA Q)

/-- The cherries of the quartet `Q` in `G`: the sets `U ∩ Q` with two elements, for `U` a cluster
of `G`. A cherry `P` gives the topology `P | Q \ P` of `G↾Q`. -/
def cherries (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.clusters.image (· ∩ Q)).filter fun P => P.card = 2

/-- `Ω(G↾Q) ≃ T↾α_G(Q)` (Definition 5): the topology of `Q` in `G`, mapped to species, is displayed
by the tree `T`, given by the sides of its splits (or, for a rooted tree, by its clusters). -/
def Matches (T : Finset (Finset S)) (Q : Finset (Fin G.m)) : Prop :=
  ∃ P ∈ G.cherries Q, ∃ A ∈ T,
    A ∩ G.speciesOf Q = G.speciesOf P ∨ A ∩ G.speciesOf Q = G.speciesOf (Q \ P)

/-- **Definition 5** (`astral-pro:def5`), the per-locus quartet score `q(S, G)` of the species tree `T`
with respect to the tagged gene tree `G`: the number of equivalence classes `(α_G(Q), ψ_G(Q))` of
SQs `Q` whose topology matches `T`. -/
def perLocusScore (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.Matches T Q).image G.classOf).card

end GeneFamilyTree

/-- The per-locus quartet score with respect to a set of gene trees (Definition 5):
`q(S, 𝒢) = ∑_{G ∈ 𝒢} q(S, G)`. -/
def perLocusScoreTotal {S : Type*} [DecidableEq S] {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S)
    (T : Finset (Finset S)) : ℕ :=
  ∑ g, (𝒢 g).perLocusScore T

/-- The statement of **Proposition 1** (`astral-pro:prop1`) of Zhang et al. 2020: if `Q₁` and `Q₂` are
equivalent SQs on a tagged tree `G`, then `Ω(G↾Q₁)` and `Ω(G↾Q₂)` are isomorphic, that is, a cherry
of each gives the same split of their common set of species. -/
def Proposition1 (S : Type*) [DecidableEq S] : Prop :=
  ∀ G : GeneFamilyTree S, G.IsTagged → ∀ Q₁ Q₂, G.Equivalent Q₁ Q₂ →
    ∀ P₁ ∈ G.cherries Q₁, ∀ P₂ ∈ G.cherries Q₂,
      G.speciesOf P₁ = G.speciesOf P₂ ∨ G.speciesOf P₁ = G.speciesOf (Q₂ \ P₂)

end External.Zhang2020
