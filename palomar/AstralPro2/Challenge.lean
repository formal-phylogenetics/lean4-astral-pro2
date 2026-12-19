module

public import Mathlib

/-! # ASTRAL-Pro 2 (Zhang, Mirarab 2022): the statements of record

Chao Zhang, Siavash Mirarab, *ASTRAL-Pro 2: ultrafast species tree reconstruction from multi-copy
gene family trees*, Bioinformatics 38(21) (2022), 4949-4950,
<https://doi.org/10.1093/bioinformatics/btac620>, and its Supplementary Material.

ASTRAL-Pro 2 estimates a species tree from gene family trees, in which a species may have several
gene copies, by maximizing ASTRAL-Pro's per-locus quartet score (Zhang et al. 2020) with wASTRAL's
placement-based search (Zhang, Mirarab 2022). This module states, with `sorry` proofs and in the
vocabulary of Mathlib, the claims of the paper (`section1_*`, `section2_*`) and of its
Supplementary Material (`supplement_*`, `section2_dynamicTree`): the per-locus score as ASTRAL's
quartet score on single-copy gene trees, the work linear in the number of genes, the placement
step, the interchanges, the final step, the number of rounds, backbones, polytomies, the counters
of Algorithm S1 (as corrected, and as printed), the super-tree of the two-step search, the
two-step greedy trees and the overall algorithm. The shared definitions below restate the objects
they use, each with its docstring: trees as sets of clusters or of sides of splits, quartet trees
and quartet scores, ASTRAL-Pro's tagged gene family trees and per-locus score, wASTRAL's placements
and final dynamic program, and ASTRAL-Pro 2's search. Everything is in the namespace
`AstralPro2Challenge`.

The proofs (in `AstralPro2.Solution`) use results of the papers that ASTRAL-Pro 2 builds on, proved
in the collection: Proposition 1 of ASTRAL-Pro in its formalization (lean4-astral-pro), and
Theorem 3 and the correctness of the final dynamic program of wASTRAL in the library of the methods
built on ASTRAL (lean4-phylo-astral).
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralPro2Challenge

open Finset
open scoped Classical

section Trees
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy: a rooted tree on `X`, given by its clusters. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of the cluster `A` in `H`: the maximal members of `H` strictly inside `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree `G`: the sides of the splits of its non-root clusters. -/
def unroot {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl
/-- A rooted binary tree on the leaves `L`, given by its clusters. -/
def IsBinaryHierarchy {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) : Prop :=
  IsHierarchy G ∧ ∀ A ∈ G, 2 ≤ #A → ∃ B ∈ G, ∃ C ∈ G, Disjoint B C ∧ B ∪ C = A

/-- A binary unrooted tree: it has a rooting in which every non-leaf cluster has two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- The LCA of `T` in `H`: the smallest cluster of `H` containing `T`. -/
def lca (H : Finset (Finset X)) (T : Finset X) : Finset X :=
  (H.filter (T ⊆ ·)).inf id
/-- The rooting of an unrooted tree `T` at the taxon `r`. -/
def rootedAt (T : Finset (Finset X)) (r : X) : Finset (Finset X) :=
  insert univ (insert {r} (T.filter fun A => r ∉ A))

/-- An internal node of `T`: the partition of the taxa by the components left when it is deleted. -/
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
/-- The tree `T`, given by the sides of its splits, displays the quartet tree `s`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val
/-- The weighted quartet score of `T`: the total weight `w` of the quartet trees it displays. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C
/-- The quartet tree `s` is associated to the tripartition `A|B|C`. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s
/-- The weight `W(A|B|C)` of a tripartition: the total weight of its quartet trees. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- `R` is a binary rooted tree on the taxa `C` whose clusters other than `C` lie in `𝒞`. -/
inductive IsBinaryClusterTree (𝒞 : Finset (Finset X)) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsBinaryClusterTree 𝒞 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hAB : Disjoint A B)
      (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) :
      IsBinaryClusterTree 𝒞 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

end Trees

section GeneTrees

/-- A rooted gene family tree (Zhang et al. 2020): its gene copies `Fin m`, its clusters, the
species `α_G` of each copy, and the tag of each node (`true` for speciation). -/
structure GeneFamilyTree (S : Type*) where
  m : ℕ
  clusters : Finset (Finset (Fin m))
  species : Fin m → S
  isSpeciation : Finset (Fin m) → Bool

namespace GeneFamilyTree
variable {S : Type*} [DecidableEq S] (G : GeneFamilyTree S)

/-- `α_G(A)`: the species of the gene copies in `A`. -/
def speciesOf (A : Finset (Fin G.m)) : Finset S := A.image G.species

/-- Definition 1 of Zhang et al. 2020, tagged trees. -/
def IsTagged : Prop :=
  IsBinaryHierarchy G.clusters ∧
    ∀ U ∈ G.clusters, G.isSpeciation U = true →
      ∀ A ∈ childClusters G.clusters U, ∀ B ∈ childClusters G.clusters U, A ≠ B →
        Disjoint (G.speciesOf A) (G.speciesOf B)

/-- Definition 2 of Zhang et al. 2020, the speciation-driven quartets (SQs) of `G`. -/
def IsSQ (Q : Finset (Fin G.m)) : Prop :=
  Q.card = 4 ∧ (G.speciesOf Q).card = 4 ∧
    ∀ T ⊆ Q, T.card = 3 → G.isSpeciation (lca G.clusters T) = true

/-- The anchors of the quartet `Q`: the nodes of `G` at the two degree-three nodes of `G↾Q`. -/
def anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  ((G.clusters.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).image (lca G.clusters)
/-- Definition 3 of Zhang et al. 2020, the anchor LCA `ψ_G(Q)`: the LCA of the anchors of `Q`. -/
def anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  lca G.clusters ((G.anchors Q).sup id)
/-- The class `(α_G(Q), ψ_G(Q))` of an SQ (Definition 4 of Zhang et al. 2020). -/
def classOf (Q : Finset (Fin G.m)) : Finset S × Finset (Fin G.m) :=
  (G.speciesOf Q, G.anchorLCA Q)

/-- The cherries of `Q` in `G`: a cherry `P` gives the topology `P | Q \ P` of `G↾Q`. -/
def cherries (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.clusters.image (· ∩ Q)).filter fun P => P.card = 2

/-- `Ω(G↾Q) ≃ T↾α_G(Q)`: the topology of `Q` in `G`, mapped to species, is displayed by `T`. -/
def Matches (T : Finset (Finset S)) (Q : Finset (Fin G.m)) : Prop :=
  ∃ P ∈ G.cherries Q, ∃ A ∈ T,
    A ∩ G.speciesOf Q = G.speciesOf P ∨ A ∩ G.speciesOf Q = G.speciesOf (Q \ P)

/-- Definition 5 of Zhang et al. 2020, the per-locus quartet score `q(T, G)`. -/
def perLocusScore (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.Matches T Q).image G.classOf).card

end GeneFamilyTree

variable {S : Type*} [DecidableEq S]

/-- The per-locus quartet score with respect to a set of gene trees: `q(T, 𝒢) = ∑ q(T, G)`. -/
def perLocusScoreTotal {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (T : Finset (Finset S)) : ℕ :=
  ∑ g, (𝒢 g).perLocusScore T

/-- The per-locus quartet score of a tree `T` on the species `C`: the SQs on species in `C`. -/
def perLocusScoreOn (C : Finset S) (G : GeneFamilyTree S) (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.speciesOf Q ⊆ C ∧ G.Matches T Q).image G.classOf).card
/-- The per-locus quartet score of a tree `T` on the species `C`, summed over the gene trees. -/
def perLocusScoreTotalOn {k : ℕ} (C : Finset S) (𝒢 : Fin k → GeneFamilyTree S)
    (T : Finset (Finset S)) : ℕ :=
  ∑ g, perLocusScoreOn C (𝒢 g) T

/-- The quartet tree `s` is the topology of the quartet `Q` of `G` mapped to species. -/
def HasTopology (G : GeneFamilyTree S) (Q : Finset (Fin G.m)) (s : QuartetTree S) : Prop :=
  ∃ P ∈ G.cherries Q, s.val = {G.speciesOf P, G.speciesOf (Q \ P)}
/-- The weight of `s` for `G`: the number of classes of SQs of `G` with topology `s`. -/
def classWeight (G : GeneFamilyTree S) (s : QuartetTree S) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ HasTopology G Q s).image G.classOf).card
/-- The weight of the quartet tree `s` for a set of gene trees: the sum of the weights. -/
def plWeight {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  ∑ g, (classWeight (𝒢 g) s : ℝ)

/-- ASTRAL's quartet weight for a single-copy gene tree: `1` on the quartet trees it displays. -/
def geneQuartetWeight [Fintype S] (G : GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  if s.taxa ⊆ G.speciesOf univ ∧ Displays (G.clusters.image G.speciesOf) s then 1 else 0

/-- A resolution `H` of `G`: its speciation nodes are those of `G` with two children. -/
def resolveTags (G : GeneFamilyTree S) (H : Finset (Finset (Fin G.m))) : GeneFamilyTree S where
  m := G.m
  clusters := H
  species := G.species
  isSpeciation U :=
    decide (U ∈ G.clusters ∧ (childClusters G.clusters U).card = 2) && G.isSpeciation U

end GeneTrees

section Counters

/-- An ordered rooted binary gene family tree; a node with `spec = true` is a speciation. -/
inductive GTree (S : Type*) where
  | leaf (s : S)
  | node (spec : Bool) (l r : GTree S)

namespace GTree
variable {S : Type*}

/-- Every internal node is a speciation node. -/
def AllSpeciation : GTree S → Prop
  | leaf _ => True
  | node spec l r => spec = true ∧ l.AllSpeciation ∧ r.AllSpeciation

variable [DecidableEq S]

/-- The species of the leaves of a gene tree, as a set: `α_G` of its leaves. -/
def species : GTree S → Finset S
  | leaf s => {s}
  | node _ l r => l.species ∪ r.species

/-- Speciation nodes have children with disjoint species (Definition 1 of Zhang et al. 2020). -/
def SpeciesDisjoint : GTree S → Prop
  | leaf _ => True
  | node spec l r =>
      (spec = true → Disjoint l.species r.species) ∧ l.SpeciesDisjoint ∧ r.SpeciesDisjoint

end GTree

open GTree
variable {S : Type*} [DecidableEq S]

/-- `|M ∩ P_j|` for the tripartition `P₀|P₁|P₂` that `col` describes (`none`: not yet placed). -/
def cnt (col : S → Option (Fin 3)) (M : Finset S) (j : Fin 3) : ℕ :=
  (M.filter (col · = some j)).card

/-- Formula (3) of Lemma 2 of Zhang et al. 2020, `QI_pro(P, M_w)`, with `I_ij = |M_i ∩ P_j|`. -/
def qiPro (I₁ I₂ I₃ : Fin 3 → ℕ) : ℚ :=
  (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => σ 1 < σ 2),
      ((I₁ (σ 0)).choose 2 * I₂ (σ 1) * I₂ (σ 2) : ℚ)) +
    ∑ σ : Equiv.Perm (Fin 3),
      (I₁ (σ 0) * I₂ (σ 1) * I₃ (σ 2) * ((I₁ (σ 0) : ℚ) + I₂ (σ 1) - 2)) / 2

/-- The sum of `QI_pro` over the speciation nodes of a gene tree, given the `M₃` of its root. -/
def wproAux (col : S → Option (Fin 3)) : GTree S → Finset S → ℚ
  | leaf _, _ => 0
  | node spec l r, M₃ =>
      (if spec then qiPro (cnt col l.species) (cnt col r.species) (cnt col M₃) else 0) +
        wproAux col l (if spec then M₃ ∪ r.species else M₃) +
        wproAux col r (if spec then M₃ ∪ l.species else M₃)

/-- `w_pro(P)` of Lemma 4 of Zhang et al. 2020 for the gene tree `T` and the coloring `col`. -/
def wpro (col : S → Option (Fin 3)) (T : GTree S) : ℚ :=
  wproAux col T ∅

/-- Line 9 of Algorithm S1: `w*_X` (`X = j`) from the counters `u_X`, `u*_X`, `v_X`, `v*_X`. -/
def line9 (ux us vx vs : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  us j + vs j + (ux (j + 1)).choose 2 * vx (j + 2) + (vx (j + 1)).choose 2 * ux (j + 2) +
    (ux (j + 2)).choose 2 * vx (j + 1) + (vx (j + 2)).choose 2 * ux (j + 1)

/-- A rule for the counter `w_Q` of a speciation node from the counters of its children `u`, `v`. -/
abbrev QRule : Type := (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℕ

/-- Line 7 of Algorithm S1 as printed, summed over `(X, Y, Z) = (j, j + 1, j + 2)`. -/
def line7 : QRule := fun ux us vx vs =>
  ∑ j : Fin 3, (us j * vx j + vs j * ux j + (ux j).choose 2 * vx (j + 1) * vx (j + 2) +
    (vx j).choose 2 * ux (j + 1) * ux (j + 2))
/-- Line 7 of Algorithm S1 without its last term `C(v_X, 2) u_Y u_Z`. -/
def line7Corrected : QRule := fun ux us vx vs =>
  ∑ j : Fin 3, (us j * vx j + vs j * ux j + (ux j).choose 2 * vx (j + 1) * vx (j + 2))

/-- The counters `w_X` of Algorithm S1 at the root (lines 8 and 14 to 17). -/
def cx (col : S → Option (Fin 3)) : GTree S → Fin 3 → ℕ
  | leaf s => fun j => if col s = some j then 1 else 0
  | node spec l r => if spec then cx col l + cx col r else cnt col (l.species ∪ r.species)

/-- The counters `w*_X` of Algorithm S1 at the root: line 9, or line 20 at a duplication node. -/
def cstar (col : S → Option (Fin 3)) : GTree S → Fin 3 → ℕ
  | leaf _ => 0
  | node spec l r =>
      if spec then line9 (cx col l) (cstar col l) (cx col r) (cstar col r)
      else cstar col l + cstar col r

/-- The counter `w_Q` that `rule` gives a speciation node with subtrees `l` and `r`. -/
def qOf (rule : QRule) (col : S → Option (Fin 3)) (l r : GTree S) : ℕ :=
  rule (cx col l) (cstar col l) (cx col r) (cstar col r)
/-- The counter `w_Q` of a speciation node with line 7 as printed. -/
def qPrinted (col : S → Option (Fin 3)) : GTree S → GTree S → ℕ :=
  qOf line7 col
/-- The counter `w_Q` of a speciation node with line 7 without its last term. -/
def qCorrected (col : S → Option (Fin 3)) : GTree S → GTree S → ℕ :=
  qOf line7Corrected col

/-- The last term `C(v_X, 2) u_Y u_Z` of line 7, summed over the colors. -/
def qExtra (col : S → Option (Fin 3)) (l r : GTree S) : ℕ :=
  ∑ j : Fin 3, (cx col r j).choose 2 * cx col l (j + 1) * cx col l (j + 2)

/-- The global counter `Q` of Algorithm S1: the sum of `w_Q = q l r` over the speciation nodes. -/
def totalQ (q : GTree S → GTree S → ℕ) : GTree S → ℕ
  | leaf _ => 0
  | node spec l r => totalQ q l + totalQ q r + if spec then q l r else 0

/-- The gene tree `((a, b), (c, d))` on `a, b, c, d = 0, 1, 2, 3`, with only speciation nodes. -/
def exTree : GTree (Fin 4) :=
  .node true (.node true (.leaf 0) (.leaf 1)) (.node true (.leaf 2) (.leaf 3))
/-- The tripartition `{a, b}|{c}|{d}` as a coloring. -/
def colAB : Fin 4 → Option (Fin 3) := ![some 0, some 0, some 1, some 2]
/-- The tripartition `{c, d}|{a}|{b}` as a coloring. -/
def colCD : Fin 4 → Option (Fin 3) := ![some 1, some 2, some 0, some 0]

/-- A gene tree with the counters of Algorithm S1: `x` (`w_X`), `star` (`w*_X`) and `q` (`w_Q`). -/
inductive ATree (S : Type*) where
  | leaf (s : S) (x : Fin 3 → ℕ)
  | node (spec : Bool) (l r : ATree S) (x star : Fin 3 → ℕ) (q : ℕ)

namespace ATree

/-- The counters `w_X` of the root. -/
def x : ATree S → Fin 3 → ℕ
  | leaf _ x => x
  | node _ _ _ x _ _ => x

/-- The counters `w*_X` of the root. -/
def star : ATree S → Fin 3 → ℕ
  | leaf _ _ => 0
  | node _ _ _ _ star _ => star

/-- The species of the leaves. -/
def species : ATree S → Finset S
  | leaf s _ => {s}
  | node _ l r _ _ _ => l.species ∪ r.species

/-- The global counter `Q`, which lines 4 and 10 of Algorithm S1 maintain. -/
def globalQ : ATree S → ℕ
  | leaf _ _ => 0
  | node spec l r _ _ q => l.globalQ + r.globalQ + if spec then q else 0

end ATree

/-- `T` with the counters of Algorithm S1 for `col` at every node, line 7 given by `rule`. -/
def annotate (rule : QRule) (col : S → Option (Fin 3)) : GTree S → ATree S
  | leaf s => .leaf s (cx col (leaf s))
  | node spec l r =>
      .node spec (annotate rule col l) (annotate rule col r) (cx col (node spec l r))
        (cstar col (node spec l r)) (if spec then qOf rule col l r else 0)

/-- Lines 15 to 17 of Algorithm S1: the old color `Y` loses one, the new color `X` gains one. -/
def shift (Y X : Option (Fin 3)) (x : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  x j - (if Y = some j then 1 else 0) + (if X = some j then 1 else 0)

/-- `UpdateCounters(i, G, Y, X)` and `RecursiveUpdate` of Algorithm S1: recoloring `i` to `X`. -/
def recolor (rule : QRule) (Y X : Option (Fin 3)) (i : S) : ATree S → ATree S
  | .leaf s x => if s = i then .leaf s (shift Y X x) else .leaf s x
  | .node spec l r x star q =>
      if i ∈ l.species ∪ r.species then
        let u := recolor rule Y X i l
        let v := recolor rule Y X i r
        if spec then
          .node spec u v (u.x + v.x) (line9 u.x u.star v.x v.star) (rule u.x u.star v.x v.star)
        else .node spec u v (shift Y X x) (u.star + v.star) q
      else .node spec l r x star q

end Counters

section Search
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The nodes `(U, A)` of a rooted tree `R`: a cluster `U` and one of its children `A`. -/
def rootedNodes (R : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  R.biUnion fun U => (childClusters R U).image fun A => (U, A)
/-- The splits of `C` into `A`, `C \ A` that the nodes `𝒩` allow. -/
def nodeSplits (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) : Finset (Finset X) :=
  (univ : Finset (Finset X)).filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C, A) ∈ 𝒩 ∧ (C, C \ A) ∈ 𝒩

theorem card_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : A.card < C.card :=
  card_lt_card (mem_filter.1 h).2.2.1

theorem card_sdiff_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : (C \ A).card < C.card := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- ASTRAL's recursion over the allowed nodes (wASTRAL's `OptimalTreeDP`). -/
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

/-- The tree `R` with the species `i` placed above its node `U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))
/-- The placements of the species `i` on `R`, one above each node. -/
def placements (R : Finset (Finset X)) (i : X) : Finset (Finset (Finset X)) :=
  R.image fun U => place R U i
/-- The nodes of all the placements of `i` on `R`. -/
def placementNodes (R : Finset (Finset X)) (i : X) : Finset (Finset X × Finset X) :=
  (placements R i).biUnion rootedNodes

/-- The placement step (wASTRAL's `Place`): the dynamic program over all placements of `i`. -/
def placeBest (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    Finset (Finset X) :=
  nodeTrace (restrictWeight (insert i C) w) (placementNodes R i) (insert i C)

/-- The nodes of the greedy trees `T j`, each rooted at the taxon `x₀`. -/
def finalNodes (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Finset X × Finset X) :=
  univ.biUnion fun j => rootedNodes (rootedAt (T j) x₀)
/-- The final step: the dynamic program over the nodes of the greedy trees `T j`. -/
def finalTree (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    Finset (Finset X) :=
  unroot (nodeTrace w (finalNodes x₀ T) univ)

/-- Each internal node of `T'` is an internal node of one of the trees `T j`. -/
def NodesIn {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) : Prop :=
  ∀ P, IsVertexPartition T' P → ∃ j, IsVertexPartition (T j) P

/-- The species of a list placed one by one by the placement step, from `R` on the species `C`. -/
def greedyFrom (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset X × Finset (Finset X)
  | t, [] => t
  | (C, R), i :: rest => greedyFrom w (insert i C, placeBest w R C i) rest

/-- The greedy tree (step (i)): the species placed one by one in the order of the list. -/
def greedyTree (w : QuartetTree X → ℝ) : List X → Finset (Finset X)
  | [] => ∅
  | x :: rest => (greedyFrom w ({x}, {{x}}) rest).2

/-- The restriction of a tree to the species `C`: the nonempty traces of its clusters on `C`. -/
def restrictTo (C : Finset X) (R : Finset (Finset X)) : Finset (Finset X) :=
  (R.image (· ∩ C)).filter Finset.Nonempty

/-- `A₁`, `A₂`, `B₁`, `(A₁ ∪ A₂)ᶜ \ B₁` are the subtrees around the internal edge `A₁ ∪ A₂`. -/
def IsNNI (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Prop :=
  A₁ ∈ T ∧ A₂ ∈ T ∧ B₁ ∈ T ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ T ∧ B₁ ⊂ (A₁ ∪ A₂)ᶜ ∧
    (A₁ ∪ A₂)ᶜ \ B₁ ∈ T

/-- The nearest-neighbor interchange that swaps `A₂` and `B₁` across the edge `A₁ ∪ A₂`. -/
def nniMove (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Finset (Finset X) :=
  insert (A₁ ∪ B₁) (insert (A₁ ∪ B₁)ᶜ ((T.erase (A₁ ∪ A₂)).erase (A₁ ∪ A₂)ᶜ))
/-- The trees one nearest-neighbor interchange away from `T`. -/
def nniNeighbors (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  ((T ×ˢ T ×ˢ T).filter fun t => IsNNI T t.1 t.2.1 t.2.2).image fun t => nniMove T t.1 t.2.1 t.2.2

/-- A scan: for each tree, the trees one interchange away, in the order the search examines them. -/
def IsNNIScan (scan : Finset (Finset X) → List (Finset (Finset X))) : Prop :=
  ∀ T T', T' ∈ scan T ↔ T' ∈ nniNeighbors T

/-- The successful move from `T`: the first tree of the scan of `T` that scores higher. -/
def firstImproving (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (T : Finset (Finset X)) : Option (Finset (Finset X)) :=
  (scan T).find? fun T' => decide (f T < f T')

/-- The trees visited by at most `b` successful moves for the score `f`, until there is none. -/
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

/-- A round, steps (i) and (ii): the greedy tree for `order`, then at most `b` interchanges. -/
def greedyRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (b : ℕ) (order : List X) : Finset (Finset X) :=
  nniPhase (quartetSupport w) scan b (unroot (greedyTree w order))

/-- ASTRAL-Pro 2 with `r` rounds, steps (iii) and (iv): the final step over their greedy trees. -/
def astralPro2 (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) : Finset (Finset X) :=
  finalTree w x₀ fun j => greedyRound w scan b (orders j)

/-- The output of the final step over the first `r` trees of the sequence `G` of greedy trees. -/
def finalOf (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) (r : ℕ) :
    Finset (Finset X) :=
  finalTree w x₀ fun j : Fin r => G j

/-- The repetitions of step (b) of the heuristic: the first `m ≤ 5` with no improvement. -/
def dynamicRepeats (v : ℕ → ℝ) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (v (4 + 4 * m) ≤ v (4 * m))).getD 5
/-- The number of rounds that the dynamic heuristic settles on. -/
def dynamicRounds (v : ℕ → ℝ) : ℕ := 4 + 4 * dynamicRepeats v

/-- The repetitions of step 2 of the overall algorithm: the first `m ≤ 5` with no change. -/
def dynamicRepeatsTree (t : ℕ → Finset (Finset X)) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (t (4 + 4 * m) = t (4 * m))).getD 5
/-- The number of rounds that the rule of the Supplementary Material settles on. -/
def dynamicRoundsTree (t : ℕ → Finset (Finset X)) : ℕ := 4 + 4 * dynamicRepeatsTree t

/-- ASTRAL-Pro 2 with the number of rounds of the heuristic of the main text, over `G`. -/
def astralPro2Dynamic (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    Finset (Finset X) :=
  finalOf w x₀ G (dynamicRounds fun r => quartetSupport w (finalOf w x₀ G r))
/-- ASTRAL-Pro 2 with the number of rounds of the Supplementary Material, over `G`. -/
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

/-- The tripartitions the interchanges ask for: those of each tree visited and of its neighbors. -/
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

section TwoStep
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The clusters of `H` that meet `S`, restricted to `S`, as clusters on the subtype `S`. -/
def restrictClusters (S : Finset X) (H : Finset (Finset X)) : Finset (Finset S) :=
  (H.filter fun A => (A ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)
/-- A family of clusters on the subtype `↥Z`, as a family on `X`. -/
def ofSub {Z : Finset X} (H : Finset (Finset ↥Z)) : Finset (Finset X) :=
  H.image fun A => A.map (Function.Embedding.subtype _)

omit [Fintype X] in
/-- The image of a quartet tree under an injection is a quartet tree. -/
theorem IsQuartetTree.image {Y : Type*} [DecidableEq Y] {ι : Y → X} (hι : Function.Injective ι)
    {s : Finset (Finset Y)} (hs : IsQuartetTree s) :
    IsQuartetTree (s.image fun B => B.image ι) := by
  obtain ⟨hc, h2, hd⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (image_injective hι), hc]
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    rw [card_image_of_injective _ hι, h2 B hB]
  · intro B' hB' C' hC' hBC
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    rw [disjoint_image hι]
    exact hd B hB C hC fun e => hBC (e ▸ rfl)

/-- The image of a quartet tree under an injection. -/
def QuartetTree.map {Y : Type*} [DecidableEq Y] {ι : Y → X} (hι : Function.Injective ι)
    (s : QuartetTree Y) : QuartetTree X :=
  ⟨s.val.image fun B => B.image ι, IsQuartetTree.image hι s.property⟩
/-- The weights `w` of the quartet trees of `X`, read on the quartet trees of `↥Z`. -/
def subWeight (Z : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree ↥Z) : ℝ :=
  w (s.map Subtype.val_injective)

/-- Step 2 of the two-step search: the node `U` of the backbone `B` above which `x` is placed. -/
def branchOf (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (x : X) :
    Finset X :=
  if h : ∃ U ∈ B, placeBest w B Y x = place B U x then h.choose else ∅
/-- The partition of the branch above `U` (step 3): the taxa outside `Y` placed above `U`. -/
def branchPart (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y U : Finset X) : Finset X :=
  (univ \ Y).filter fun x => branchOf w B Y x = U

/-- Step 4: the partition of `U` placed onto a copy of the backbone, in the order of `σ`. -/
def partitionTreeFull (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset (Finset X) :=
  (greedyFrom w (Y, B) (σ.filter (· ∈ branchPart w B Y U))).2

/-- Step 4: the taxa of the partition of `U` that the partition tree places above `U`. -/
def keptTaxa (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset X :=
  (branchPart w B Y U).filter fun x =>
    restrictTo (insert x Y) (partitionTreeFull w B Y σ U) = place B U x

/-- The partition tree of `U` (step 4), without the taxa placed on wrong branches. -/
def partitionTree (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset (Finset X) :=
  restrictTo (Y ∪ keptTaxa w B Y σ U) (partitionTreeFull w B Y σ U)

/-- The taxa of the super-tree: those of the backbone and those kept in the partition trees. -/
def superTaxa (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    Finset X :=
  Y ∪ B.biUnion (keptTaxa w B Y σ)

/-- The super-tree of the partition trees (step 5, `supplement_supertree`). -/
def superTree (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    Finset (Finset X) :=
  if h : ∃ S, IsBinaryClusterTree univ (superTaxa w B Y σ) S ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) S = partitionTree w B Y σ U then h.choose
  else ∅

/-- The backbone (step 1): `astralPro2` with `Y.card` rounds on `↥Y`, rooted at a taxon of `Y`. -/
def backbone (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) : Finset (Finset X) :=
  if h : Y.Nonempty then
    ofSub (rootedAt (astralPro2 (subWeight Y w) ⟨h.choose, h.choose_spec⟩ (scanSub Y) bY ordersY)
      ⟨h.choose, h.choose_spec⟩)
  else ∅

/-- At most `m` interchanges on a tree `S` on the taxa `Z` (step 6), rooted at a taxon of `Z`. -/
def interchangesOn (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (m : ℕ)
    (Z : Finset X) (S : Finset (Finset X)) : Finset (Finset X) :=
  if h : Z.Nonempty then
    ofSub (rootedAt
      (nniPhase (quartetSupport (subWeight Z w)) (scanSub Z) m (unroot (restrictClusters Z S)))
      ⟨h.choose, h.choose_spec⟩)
  else S

/-- A two-step greedy tree from the backbone `B` on the taxa `Y` (steps 2 to 8). -/
def twoStepTree (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (Y : Finset X)
    (B : Finset (Finset X)) (σ : List X) : Finset (Finset X) :=
  let Z := superTaxa w B Y σ
  let R := interchangesOn w scanSub Y.card Z (superTree w B Y σ)
  nniPhase (quartetSupport w) scan Y.card (unroot (greedyFrom w (Z, R) (σ.filter (· ∉ Z))).2)

/-- A round of the two-step greedy search (steps 1 to 8). -/
def twoStepRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) (σ : List X) : Finset (Finset X) :=
  twoStepTree w scan scanSub Y (backbone w scanSub bY Y ordersY) σ

/-- The random choices of each round `j`: the order of the species (default greedy search); the
backbone's taxa, the orders of its rounds and an order of all the taxa (two-step search). -/
structure RoundChoices (X : Type*) [Fintype X] [DecidableEq X] where
  orders : ℕ → List X
  backboneTaxa : ℕ → Finset X
  backboneOrders : ∀ j, Fin (backboneTaxa j).card → List (backboneTaxa j)
  taxonOrder : ℕ → List X

/-- Every order lists each of its taxa once, and every backbone has at least two taxa. -/
def RoundChoices.Valid (c : RoundChoices X) : Prop :=
  (∀ j, (c.orders j).Nodup ∧ ∀ x, x ∈ c.orders j) ∧
    (∀ j, 2 ≤ (c.backboneTaxa j).card) ∧
    (∀ j i, (c.backboneOrders j i).Nodup ∧ ∀ y, y ∈ c.backboneOrders j i) ∧
    ∀ j, (c.taxonOrder j).Nodup ∧ ∀ x, x ∈ c.taxonOrder j

/-- Round `j` of the overall algorithm: default greedy below `100` species, two-step otherwise. -/
def overallRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) (j : ℕ) : Finset (Finset X) :=
  if Fintype.card X < 100 then greedyRound w scan b (c.orders j)
  else twoStepRound w scan scanSub bY (c.backboneTaxa j) (c.backboneOrders j) (c.taxonOrder j)

/-- The overall optimization algorithm of ASTRAL-Pro 2 (Supplementary Material). -/
def astralPro2Overall (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) : Finset (Finset X) :=
  astralPro2DynamicTree w x₀ (overallRound w scan scanSub b bY c)

end TwoStep

end AstralPro2Challenge
-- END SHARED DEFINITIONS

namespace AstralPro2Challenge

open Finset
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The per-locus score extends the quartet score** (Section 1): on a single-copy gene tree whose
nodes are all speciations, the per-locus score of `T` is the number of quartets of the gene tree
whose topology `T` displays, and is ASTRAL's quartet score. -/
theorem section1_extends (G : GeneFamilyTree S) (hG : IsHierarchy G.clusters)
    (hinj : Function.Injective G.species) (hspec : ∀ U, G.isSpeciation U = true)
    (T : Finset (Finset S)) :
    G.perLocusScore T =
        (univ.filter fun Q : Finset (Fin G.m) => Q.card = 4 ∧ G.Matches T Q).card ∧
      (G.perLocusScore T : ℝ) = quartetSupport (geneQuartetWeight G) T := by
  sorry

/-- **The work grows linearly with the number of genes** (Section 1): a run with `r` rounds and a
budget of `b` interchanges reads at most `1000 r (b + 2) n⁴` tripartition weights, its output
depends only on those, and each per-locus weight is a sum over the gene trees. -/
theorem section1_linear {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (x₀ : S)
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

/-- **Each species is placed where it maximizes the per-locus score** (Section 2, step (i)): the
placement step returns a placement of `i` on `R` of largest per-locus score on `insert i C`. -/
theorem section2_place {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)}
    {C : Finset S} {R : Finset (Finset S)} (hR : IsBinaryClusterTree 𝒞 C R) {i : S}
    (hi : i ∉ C) :
    placeBest (plWeight 𝒢) R C i ∈ placements R i ∧
      ∀ P ∈ placements R i, perLocusScoreTotalOn (insert i C) 𝒢 P ≤
        perLocusScoreTotalOn (insert i C) 𝒢 (placeBest (plWeight 𝒢) R C i) := by
  sorry

/-- **The interchanges improve the per-locus score** (Section 2, step (ii); Supplementary Material,
default greedy tree search, step 4): at most `b` moves, each to the first tree of the scan with a
larger score; they end on a binary tree, with no better neighbor if they stop within the budget. -/
theorem section2_nni {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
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

/-- **The final tree** (Section 2, steps (iii) and (iv)): a binary tree with internal nodes from the
greedy trees, of largest per-locus score among such trees, so at least each greedy tree's. -/
theorem section2_dp {k : ℕ}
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

/-- **The final step for greedy trees from any strategy** (Section 2, steps (i) and (iv)):
`section2_dp` for any binary greedy trees, those of the divide-and-conquer variant included. -/
theorem section2_final {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {r : ℕ} (hr : 0 < r)
    {T : Fin r → Finset (Finset S)} (hT : ∀ j, IsBinaryTree (T j)) :
    IsBinaryTree (finalTree (plWeight 𝒢) x₀ T) ∧ NodesIn T (finalTree (plWeight 𝒢) x₀ T) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T) := by
  sorry

/-- **The dynamic number of rounds** (Section 2, feature (ii)): for binary greedy trees, the
heuristic settles on `8` to `24` rounds; its binary output scores at least as well as with fewer
rounds and as each greedy tree used; each repetition of step (b) but the last improved the score,
and a stop before `24` rounds means that the last four rounds did not. -/
theorem section2_dynamic {k : ℕ}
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

/-- **The number of rounds of the Supplementary Material** (overall optimization algorithm, steps 2
and 3): `8` to `24` rounds, and a binary output as good as with fewer rounds and as each greedy tree
used; each repetition of step 2 but the last changed the tree, a stop before `24` rounds returns the
tree of four rounds earlier, and the heuristic of `section2_dynamic` stops no later. -/
theorem section2_dynamicTree {k : ℕ}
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

/-- **Adding taxa onto a backbone tree** (Section 2, feature (iii)): placing species one by one onto
a binary backbone gives a binary tree that restricts to the backbone, reading at most `4 n²`
tripartition weights per species added. -/
theorem section2_backbone (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {C₀ : Finset S} {R₀ : Finset (Finset S)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List S}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    IsBinaryClusterTree univ (C₀ ∪ l.toFinset) (greedyFrom w (C₀, R₀) l).2 ∧
      restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ ∧
      (greedyQueries w (C₀, R₀) l).card ≤ l.length * (4 * Fintype.card S ^ 2) := by
  sorry

omit [Fintype S] in
/-- **Polytomies** (Section 2, feature (iv)): all binary resolutions of a gene tree, with new nodes
and polytomies tagged as duplications, give it the same per-locus score. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  sorry

omit [Fintype S] in
/-- **The counters of Algorithm S1 compute `w_pro`** (`supp:counters`; Supplementary Material,
Algorithm S1), line 7 without its last term `C(v_X, 2) u_Y u_Z` as in ASTER's code: the global
counter is `w_pro` of the coloring, also after a species changes color (`UpdateCounters`). -/
theorem supplement_counters (col : S → Option (Fin 3)) {T : GTree S} (hT : T.SpeciesDisjoint) :
    (totalQ (qCorrected col) T : ℚ) = wpro col T ∧
      ∀ (col' : S → Option (Fin 3)) (i : S), (∀ s, s ≠ i → col' s = col s) →
        ((recolor line7Corrected (col i) (col' i) i (annotate line7Corrected col T)).globalQ :
          ℚ) = wpro col' T := by
  sorry

omit [Fintype S] in
/-- **Algorithm S1 as printed counts some quartet classes twice** (`supp:counters-printed`; line 7):
the global counter is `w_pro` plus the last term of line 7, and on `((a, b), (c, d))` its sum over
the tripartitions `{a, b}|{c}|{d}` and `{c, d}|{a}|{b}` is `2`, where that of `w_pro` is `1`. -/
theorem supplement_countersPrinted :
    (∀ (col : S → Option (Fin 3)) (T : GTree S), T.SpeciesDisjoint →
        (totalQ (qPrinted col) T : ℚ) = wpro col T + totalQ (qExtra col) T) ∧
      (∃ (T : GTree (Fin 4)) (col : Fin 4 → Option (Fin 3)),
        T.SpeciesDisjoint ∧ T.AllSpeciation ∧ (totalQ (qPrinted col) T : ℚ) ≠ wpro col T) ∧
      totalQ (qPrinted colAB) exTree + totalQ (qPrinted colCD) exTree = 2 ∧
      wpro colAB exTree + wpro colCD exTree = 1 := by
  sorry

/-- **The partition trees define a unique super-tree** (`supp:supertree`; Supplementary Material,
two-step greedy tree search, step 5): exactly one binary tree on the backbone's and the kept species
restricts to each partition tree. -/
theorem supplement_supertree (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {Y : Finset S} {B : Finset (Finset S)} (hB : IsBinaryClusterTree 𝒞 Y B) {σ : List S}
    (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    ∃! T, IsBinaryClusterTree univ (superTaxa w B Y σ) T ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) T = partitionTree w B Y σ U := by
  sorry

/-- **A two-step greedy tree is a binary tree on all the species** (`supp:twostep`; Supplementary
Material, two-step greedy tree search, steps 1 to 8). -/
theorem supplement_twoStep {Y : Finset S} (w : QuartetTree S → ℝ)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset S, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (bY : ℕ) (hY : 2 ≤ Y.card)
    {ordersY : Fin Y.card → List Y} (hnd : ∀ j, (ordersY j).Nodup) (hall : ∀ j y, y ∈ ordersY j)
    {σ : List S} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryTree (twoStepRound w scan scanSub bY Y ordersY σ) := by
  sorry

/-- **ASTRAL-Pro 2, the overall optimization algorithm** (`supp:overall`; Supplementary Material):
`8` to `24` rounds; a binary output whose internal nodes are those of the greedy trees, of largest
per-locus score among such trees; each repetition of step 2 but the last changed the tree, and a
stop before `24` rounds returns the tree of four rounds earlier. -/
theorem supplement_overall {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {scan : Finset (Finset S) → List (Finset (Finset S))}
    (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset S, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (b bY : ℕ) {c : RoundChoices S} (hc : c.Valid) :
    let G := overallRound (plWeight 𝒢) scan scanSub b bY c
    let t := finalOf (plWeight 𝒢) x₀ G
    let out := astralPro2Overall (plWeight 𝒢) x₀ scan scanSub b bY c
    8 ≤ dynamicRoundsTree t ∧ dynamicRoundsTree t ≤ 24 ∧ IsBinaryTree out ∧
      NodesIn (fun j : Fin (dynamicRoundsTree t) => G j) out ∧
      (∀ T', IsBinaryTree T' → NodesIn (fun j : Fin (dynamicRoundsTree t) => G j) T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ r, 0 < r → r ≤ dynamicRoundsTree t →
        perLocusScoreTotal 𝒢 (t r) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ j < dynamicRoundsTree t, perLocusScoreTotal 𝒢 (G j) ≤ perLocusScoreTotal 𝒢 out) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRoundsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRoundsTree t < 24 → out = t (dynamicRoundsTree t - 4)) := by
  sorry

end AstralPro2Challenge
