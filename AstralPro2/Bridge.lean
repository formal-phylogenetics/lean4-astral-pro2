module

public import AstralPro2.Defs
public import AstralPro2.Score.Counters
public import AstralPro2.Score.Polytomy
public import AstralPro2.Score.SingleCopy
public import AstralPro2.Search.Cost
public import AstralPro2.Search.Overall

/-! # The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `AstralPro2.Defs`, a module that imports
only Mathlib, in the namespace `AstralPro2Challenge`. The library states the paper's results with
the definitions of `Phylogenetics`, of `External.Zhang2020`, of `External.ZhangMirarab2022` and of
its own modules, which have the same text. This module proves that each definition of the
Challenge equals, or is equivalent to, the one of the library, so that the Solution can apply the
library's theorems to the Challenge's statements.

* Trees and quartet trees: the definitions of `Phylogenetics`, by `rfl` except for the structure
  `IsVertexPartition` and the inductive `IsBinaryClusterTree`.
* Gene family trees: `GeneFamilyTree.toLib` is the gene family tree of `External.Zhang2020` with the
  same fields, and every function of a gene tree agrees through it.
* The counters of Algorithm S1: `GTree.toLib` and `ATree.toLib` are the trees of
  `AstralPro2.Score.Counters` with the same nodes (and counters), `GTree.ofLib` is the inverse of
  the first, and every function of the counters agrees through them, by induction on the tree.
* The search: the recursions `nodeValue` and `nodeTrace`, by strong induction on the number of
  taxa, then the placements, the interchanges, the rounds, the runs and the tripartitions they ask
  for.
* The two-step greedy search and the overall algorithm: the trees over a subtype, the partition
  trees, the super-tree, the backbone and the rounds. `RoundChoices.toLib` is the structure of
  random choices of the library with the same fields.

The proofs of `nodeValue_eq` and `nodeTrace_eq` are adapted from those of `astralValue_eq` and
`isTraceback_iff` in `Astral/Bridge.lean` of lean4-astral (commit `c111153`, Apache-2.0).
-/

@[expose] public noncomputable section

namespace AstralPro2Challenge

open Finset
open scoped Classical

/-! ### Trees and quartet trees -/

section Trees

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) :
    unroot G = Phylogenetics.unroot G := rfl

theorem isBinaryHierarchy_iff {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) :
    IsBinaryHierarchy G ↔ Phylogenetics.IsBinaryHierarchy G := Iff.rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

theorem lca_eq (H : Finset (Finset X)) (T : Finset X) : lca H T = Phylogenetics.lca H T := rfl

theorem rootedAt_eq (T : Finset (Finset X)) (r : X) :
    rootedAt T r = Phylogenetics.rootedAt T r := rfl

theorem isVertexPartition_iff (T P : Finset (Finset X)) :
    IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

omit [Fintype X] [DecidableEq X] in
theorem isQuartetTree_iff (s : Finset (Finset X)) :
    IsQuartetTree s ↔ Phylogenetics.IsQuartetTree s := Iff.rfl

omit [Fintype X] in
theorem quartetTree_eq : QuartetTree X = Phylogenetics.QuartetTree X := rfl

omit [Fintype X] in
theorem QuartetTree.taxa_eq (s : QuartetTree X) : s.taxa = Phylogenetics.QuartetTree.taxa s :=
  rfl

omit [Fintype X] in
theorem displays_iff (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

theorem quartetSupport_eq (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T = Phylogenetics.quartetSupport w T := by
  unfold quartetSupport Phylogenetics.quartetSupport
  congr 1

omit [Fintype X] in
theorem isSplitBy_iff (A B C : Finset X) (s : QuartetTree X) :
    IsSplitBy A B C s ↔ Phylogenetics.IsSplitBy A B C s := Iff.rfl

omit [Fintype X] in
theorem isAnchoredAt_iff (A B C : Finset X) (s : QuartetTree X) :
    IsAnchoredAt A B C s ↔ Phylogenetics.IsAnchoredAt A B C s := Iff.rfl

theorem tripartitionWeight_eq (w : QuartetTree X → ℝ) (A B C : Finset X) :
    tripartitionWeight w A B C = Phylogenetics.tripartitionWeight w A B C := by
  unfold tripartitionWeight Phylogenetics.tripartitionWeight
  congr 1

omit [Fintype X] in
theorem isBinaryClusterTree_iff (𝒞 : Finset (Finset X)) (C : Finset X) (R : Finset (Finset X)) :
    IsBinaryClusterTree 𝒞 C R ↔ Phylogenetics.IsBinaryClusterTree 𝒞 C R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA hB hAB _ _ ih₁ ih₂ => exact .node hA hB hAB ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA hB hAB _ _ ih₁ ih₂ => exact .node hA hB hAB ih₁ ih₂

end Trees

/-! ### Gene family trees -/

section GeneTrees

namespace GeneFamilyTree

variable {S : Type*}

/-- The gene family tree of `External.Zhang2020` with the same fields. -/
def toLib (G : GeneFamilyTree S) : External.Zhang2020.GeneFamilyTree S where
  m := G.m
  clusters := G.clusters
  species := G.species
  isSpeciation := G.isSpeciation

/-- The gene family tree of the Challenge with the same fields as a gene family tree of
`External.Zhang2020`. -/
def ofLib (G : External.Zhang2020.GeneFamilyTree S) : GeneFamilyTree S where
  m := G.m
  clusters := G.clusters
  species := G.species
  isSpeciation := G.isSpeciation

@[simp] theorem toLib_m (G : GeneFamilyTree S) : G.toLib.m = G.m := rfl

@[simp] theorem toLib_clusters (G : GeneFamilyTree S) : G.toLib.clusters = G.clusters := rfl

@[simp] theorem toLib_species (G : GeneFamilyTree S) : G.toLib.species = G.species := rfl

@[simp] theorem toLib_isSpeciation (G : GeneFamilyTree S) :
    G.toLib.isSpeciation = G.isSpeciation := rfl

theorem toLib_ofLib (G : External.Zhang2020.GeneFamilyTree S) : (ofLib G).toLib = G := rfl

theorem ofLib_toLib (G : GeneFamilyTree S) : ofLib G.toLib = G := rfl

variable [DecidableEq S] (G : GeneFamilyTree S)

theorem speciesOf_eq (A : Finset (Fin G.m)) : G.speciesOf A = G.toLib.speciesOf A := rfl

theorem isTagged_iff : G.IsTagged ↔ G.toLib.IsTagged := Iff.rfl

theorem isSQ_iff (Q : Finset (Fin G.m)) : G.IsSQ Q ↔ G.toLib.IsSQ Q := Iff.rfl

omit [DecidableEq S] in
theorem anchors_eq (Q : Finset (Fin G.m)) : G.anchors Q = G.toLib.anchors Q := rfl

omit [DecidableEq S] in
theorem anchorLCA_eq (Q : Finset (Fin G.m)) : G.anchorLCA Q = G.toLib.anchorLCA Q := rfl

theorem equivalent_iff (Q₁ Q₂ : Finset (Fin G.m)) :
    G.Equivalent Q₁ Q₂ ↔ G.toLib.Equivalent Q₁ Q₂ := Iff.rfl

theorem classOf_eq (Q : Finset (Fin G.m)) : G.classOf Q = G.toLib.classOf Q := rfl

omit [DecidableEq S] in
theorem cherries_eq (Q : Finset (Fin G.m)) : G.cherries Q = G.toLib.cherries Q := rfl

theorem matches_iff (T : Finset (Finset S)) (Q : Finset (Fin G.m)) :
    G.Matches T Q ↔ G.toLib.Matches T Q := Iff.rfl

theorem perLocusScore_eq (T : Finset (Finset S)) : G.perLocusScore T = G.toLib.perLocusScore T :=
  rfl

end GeneFamilyTree

variable {S : Type*} [DecidableEq S]

theorem perLocusScoreTotal_eq {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreTotal 𝒢 T = External.Zhang2020.perLocusScoreTotal (fun g => (𝒢 g).toLib) T :=
  rfl

theorem proposition1_iff (S : Type*) [DecidableEq S] :
    Proposition1 S ↔ External.Zhang2020.Proposition1 S :=
  ⟨fun h G => h (GeneFamilyTree.ofLib G), fun h G => h G.toLib⟩

theorem perLocusScoreOn_eq (C : Finset S) (G : GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreOn C G T = AstralPro2.perLocusScoreOn C G.toLib T := rfl

theorem perLocusScoreTotalOn_eq {k : ℕ} (C : Finset S) (𝒢 : Fin k → GeneFamilyTree S)
    (T : Finset (Finset S)) :
    perLocusScoreTotalOn C 𝒢 T = AstralPro2.perLocusScoreTotalOn C (fun g => (𝒢 g).toLib) T :=
  rfl

theorem hasTopology_iff (G : GeneFamilyTree S) (Q : Finset (Fin G.m)) (s : QuartetTree S) :
    HasTopology G Q s ↔ AstralPro2.HasTopology G.toLib Q s := Iff.rfl

theorem classWeight_eq (G : GeneFamilyTree S) (s : QuartetTree S) :
    classWeight G s = AstralPro2.classWeight G.toLib s := rfl

theorem plWeight_eq {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) :
    plWeight 𝒢 = AstralPro2.plWeight fun g => (𝒢 g).toLib := rfl

theorem geneQuartetWeight_eq [Fintype S] (G : GeneFamilyTree S) :
    geneQuartetWeight G = AstralPro2.geneQuartetWeight G.toLib := rfl

omit [DecidableEq S] in
theorem resolveTags_toLib (G : GeneFamilyTree S) (H : Finset (Finset (Fin G.m))) :
    (resolveTags G H).toLib = AstralPro2.resolveTags G.toLib H := rfl

end GeneTrees

/-! ### The counters of Algorithm S1 -/

section Counters

namespace GTree

variable {S : Type*}

/-- The gene tree of the library with the same nodes. -/
def toLib : GTree S → External.Zhang2020.GTree S
  | leaf s => .leaf s
  | node spec l r => .node spec l.toLib r.toLib

/-- The gene tree of the Challenge with the same nodes as a gene tree of the library. -/
def ofLib : External.Zhang2020.GTree S → GTree S
  | .leaf s => leaf s
  | .node spec l r => node spec (ofLib l) (ofLib r)

@[simp] theorem toLib_leaf (s : S) : (leaf s).toLib = .leaf s := rfl

@[simp] theorem toLib_node (spec : Bool) (l r : GTree S) :
    (node spec l r).toLib = .node spec l.toLib r.toLib := rfl

theorem toLib_ofLib (T : External.Zhang2020.GTree S) : (ofLib T).toLib = T := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => rw [ofLib, toLib_node, ihl, ihr]

theorem ofLib_toLib (T : GTree S) : ofLib T.toLib = T := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => rw [toLib_node, ofLib, ihl, ihr]

theorem allSpeciation_iff (T : GTree S) : T.AllSpeciation ↔ T.toLib.AllSpeciation := by
  induction T with
  | leaf s => exact Iff.rfl
  | node spec l r ihl ihr =>
    rw [toLib_node, AllSpeciation, External.Zhang2020.GTree.AllSpeciation, ihl, ihr]

variable [DecidableEq S]

theorem species_eq (T : GTree S) : T.species = T.toLib.species := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => rw [toLib_node, species, External.Zhang2020.GTree.species, ihl, ihr]

theorem speciesDisjoint_iff (T : GTree S) : T.SpeciesDisjoint ↔ T.toLib.SpeciesDisjoint := by
  induction T with
  | leaf s => exact Iff.rfl
  | node spec l r ihl ihr =>
    rw [toLib_node, SpeciesDisjoint, External.Zhang2020.GTree.SpeciesDisjoint, ihl, ihr, species_eq,
      species_eq]

end GTree

namespace ATree

variable {S : Type*}

/-- The annotated gene tree of the library with the same nodes and counters. -/
def toLib : ATree S → AstralPro2.ATree S
  | leaf s x => .leaf s x
  | node spec l r x star q => .node spec l.toLib r.toLib x star q

@[simp] theorem toLib_leaf (s : S) (x : Fin 3 → ℕ) : (leaf s x).toLib = .leaf s x := rfl

@[simp] theorem toLib_node (spec : Bool) (l r : ATree S) (x star : Fin 3 → ℕ) (q : ℕ) :
    (node spec l r x star q).toLib = .node spec l.toLib r.toLib x star q := rfl

theorem x_eq (A : ATree S) : A.x = A.toLib.x := by
  cases A <;> rfl

theorem star_eq (A : ATree S) : A.star = A.toLib.star := by
  cases A <;> rfl

theorem globalQ_eq (A : ATree S) : A.globalQ = A.toLib.globalQ := by
  induction A with
  | leaf s x => rfl
  | node spec l r x star q ihl ihr =>
    rw [toLib_node, globalQ, AstralPro2.ATree.globalQ, ihl, ihr]

theorem species_eq [DecidableEq S] (A : ATree S) : A.species = A.toLib.species := by
  induction A with
  | leaf s x => rfl
  | node spec l r x star q ihl ihr =>
    rw [toLib_node, species, AstralPro2.ATree.species, ihl, ihr]

end ATree

open GTree

variable {S : Type*} [DecidableEq S]

omit [DecidableEq S] in
theorem cnt_eq (col : S → Option (Fin 3)) (M : Finset S) (j : Fin 3) :
    cnt col M j = External.Zhang2020.cnt col M j := rfl

theorem qiPro_eq (I₁ I₂ I₃ : Fin 3 → ℕ) : qiPro I₁ I₂ I₃ = External.Zhang2020.qiPro I₁ I₂ I₃ := rfl

theorem wproAux_eq (col : S → Option (Fin 3)) (T : GTree S) (M : Finset S) :
    wproAux col T M = External.Zhang2020.wproAux col T.toLib M := by
  induction T generalizing M with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    rw [toLib_node, wproAux, External.Zhang2020.wproAux, ihl, ihr, species_eq l, species_eq r]
    rfl

theorem wpro_eq (col : S → Option (Fin 3)) (T : GTree S) :
    wpro col T = External.Zhang2020.wpro col T.toLib :=
  wproAux_eq col T ∅

theorem line9_eq : line9 = AstralPro2.line9 := rfl

theorem qRule_eq : QRule = AstralPro2.QRule := rfl

theorem line7_eq : line7 = AstralPro2.line7 := rfl

theorem line7Corrected_eq : line7Corrected = AstralPro2.line7Corrected := rfl

theorem cx_eq (col : S → Option (Fin 3)) (T : GTree S) : cx col T = AstralPro2.cx col T.toLib := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    rw [toLib_node, cx, AstralPro2.cx, ihl, ihr, species_eq l, species_eq r]
    rfl

theorem cstar_eq (col : S → Option (Fin 3)) (T : GTree S) :
    cstar col T = AstralPro2.cstar col T.toLib := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    rw [toLib_node, cstar, AstralPro2.cstar, ihl, ihr, cx_eq col l, cx_eq col r]
    rfl

theorem qOf_eq (rule : QRule) (col : S → Option (Fin 3)) (l r : GTree S) :
    qOf rule col l r = AstralPro2.qOf rule col l.toLib r.toLib := by
  rw [qOf, AstralPro2.qOf, cx_eq, cx_eq, cstar_eq, cstar_eq]

theorem qPrinted_eq (col : S → Option (Fin 3)) (l r : GTree S) :
    qPrinted col l r = AstralPro2.qPrinted col l.toLib r.toLib :=
  qOf_eq line7 col l r

theorem qCorrected_eq (col : S → Option (Fin 3)) (l r : GTree S) :
    qCorrected col l r = AstralPro2.qCorrected col l.toLib r.toLib :=
  qOf_eq line7Corrected col l r

theorem qExtra_eq (col : S → Option (Fin 3)) (l r : GTree S) :
    qExtra col l r = AstralPro2.qExtra col l.toLib r.toLib := by
  rw [qExtra, AstralPro2.qExtra, cx_eq, cx_eq]

omit [DecidableEq S] in
/-- The global counter of the Challenge is that of the library, for counters `w_Q` that agree. -/
theorem totalQ_eq {q : GTree S → GTree S → ℕ}
    {q' : External.Zhang2020.GTree S → External.Zhang2020.GTree S → ℕ}
    (hq : ∀ l r, q l r = q' l.toLib r.toLib) (T : GTree S) :
    totalQ q T = AstralPro2.totalQ q' T.toLib := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr => rw [toLib_node, totalQ, AstralPro2.totalQ, ihl, ihr, hq]

theorem exTree_toLib : exTree.toLib = AstralPro2.exTree := rfl

theorem colAB_eq : colAB = AstralPro2.colAB := rfl

theorem colCD_eq : colCD = AstralPro2.colCD := rfl

theorem annotate_toLib (rule : QRule) (col : S → Option (Fin 3)) (T : GTree S) :
    (annotate rule col T).toLib = AstralPro2.annotate rule col T.toLib := by
  induction T with
  | leaf s => rfl
  | node spec l r ihl ihr =>
    rw [annotate, toLib_node, AstralPro2.annotate, ATree.toLib_node, ihl, ihr, cx_eq, cstar_eq,
      toLib_node, qOf_eq]

theorem shift_eq : shift = AstralPro2.shift := rfl

theorem recolor_toLib (rule : QRule) (Y X : Option (Fin 3)) (i : S) (A : ATree S) :
    (recolor rule Y X i A).toLib = AstralPro2.recolor rule Y X i A.toLib := by
  induction A with
  | leaf s x =>
    by_cases hs : s = i
    · rw [recolor, ite_eq_left hs, ATree.toLib_leaf, ATree.toLib_leaf, AstralPro2.recolor,
        ite_eq_left hs]
      rfl
    · rw [recolor, ite_eq_right hs, ATree.toLib_leaf, AstralPro2.recolor, ite_eq_right hs]
  | node spec l r x star q ihl ihr =>
    rw [ATree.toLib_node, AstralPro2.recolor, recolor, ← ATree.species_eq, ← ATree.species_eq]
    by_cases hi : i ∈ l.species ∪ r.species
    · rw [ite_eq_left hi, ite_eq_left hi]
      cases spec
      · simp only [Bool.false_eq_true, ↓reduceIte, ATree.toLib_node, ihl, ihr, ATree.star_eq]
        rfl
      · simp only [↓reduceIte, ATree.toLib_node, ihl, ihr, ATree.x_eq, ATree.star_eq]
        rfl
    · rw [ite_eq_right hi, ite_eq_right hi, ATree.toLib_node]

end Counters

/-! ### The search -/

section Search

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem rootedNodes_eq (R : Finset (Finset X)) :
    rootedNodes R = External.ZhangMirarab2022.rootedNodes R := rfl

theorem nodeSplits_eq (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    nodeSplits 𝒩 C = External.ZhangMirarab2022.nodeSplits 𝒩 C := rfl

/-- The recursion of the Challenge is that of wASTRAL's dynamic program. -/
theorem nodeValue_eq (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    nodeValue w 𝒩 C = External.ZhangMirarab2022.nodeValue w 𝒩 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeValue, External.ZhangMirarab2022.nodeValue.eq_1 w]
    split_ifs
    · rfl
    · refine Finset.sup_congr rfl fun A _ => ?_
      rw [ih _ (h ▸ card_lt_of_mem_nodeSplits A.2) A.1 rfl,
        ih _ (h ▸ card_sdiff_lt_of_mem_nodeSplits A.2) _ rfl, tripartitionWeight_eq]

theorem nodeOptimalSplits_eq (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) :
    nodeOptimalSplits w 𝒩 C = External.ZhangMirarab2022.nodeOptimalSplits w 𝒩 C := by
  unfold nodeOptimalSplits External.ZhangMirarab2022.nodeOptimalSplits
  refine filter_congr fun A _ => ?_
  rw [nodeValue_eq, nodeValue_eq, nodeValue_eq, tripartitionWeight_eq]

omit [Fintype X] [DecidableEq X] in
/-- The elements chosen from equal nonempty sets are equal. -/
private theorem choose_eq_choose {s t : Finset (Finset X)} (e : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) : hs.choose = ht.choose := by
  subst e
  rfl

/-- Backtracking in the Challenge is backtracking in wASTRAL's dynamic program. -/
theorem nodeTrace_eq (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    nodeTrace w 𝒩 C = External.ZhangMirarab2022.nodeTrace w 𝒩 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeTrace, External.ZhangMirarab2022.nodeTrace.eq_1 w]
    have hs := nodeOptimalSplits_eq w 𝒩 C
    by_cases h1 : (nodeOptimalSplits w 𝒩 C).Nonempty
    · have h2 : (External.ZhangMirarab2022.nodeOptimalSplits w 𝒩 C).Nonempty := hs ▸ h1
      have hA := (mem_filter.1 h2.choose_spec).1
      rw [dite_eq_left h1, dite_eq_left h2, choose_eq_choose hs h1 h2,
        ih _ (h ▸ External.ZhangMirarab2022.card_lt_of_mem_nodeSplits hA) _ rfl,
        ih _ (h ▸ External.ZhangMirarab2022.card_sdiff_lt_of_mem_nodeSplits hA) _ rfl]
    · have h2 : ¬ (External.ZhangMirarab2022.nodeOptimalSplits w 𝒩 C).Nonempty := hs ▸ h1
      rw [dite_eq_right h1, dite_eq_right h2]

omit [Fintype X] in
theorem restrictWeight_eq (C : Finset X) (w : QuartetTree X → ℝ) :
    restrictWeight C w = External.ZhangMirarab2022.restrictWeight C w := rfl

omit [Fintype X] in
theorem place_eq (R : Finset (Finset X)) (U : Finset X) (i : X) :
    place R U i = External.ZhangMirarab2022.place R U i := rfl

omit [Fintype X] in
theorem placements_eq (R : Finset (Finset X)) (i : X) :
    placements R i = External.ZhangMirarab2022.placements R i := rfl

theorem placementNodes_eq (R : Finset (Finset X)) (i : X) :
    placementNodes R i = External.ZhangMirarab2022.placementNodes R i := rfl

theorem placeBest_eq (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    placeBest w R C i = External.ZhangMirarab2022.placeBest w R C i :=
  nodeTrace_eq _ _ _

theorem theorem3_iff (X : Type*) [Fintype X] [DecidableEq X] :
    Theorem3 X ↔ External.ZhangMirarab2022.Theorem3 X := by
  unfold Theorem3 External.ZhangMirarab2022.Theorem3
  simp only [isBinaryClusterTree_iff, placeBest_eq, quartetSupport_eq]
  exact Iff.rfl

theorem finalNodes_eq (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    finalNodes x₀ T = External.ZhangMirarab2022.finalNodes x₀ T := rfl

theorem finalTree_eq (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    finalTree w x₀ T = External.ZhangMirarab2022.finalTree w x₀ T := by
  unfold finalTree External.ZhangMirarab2022.finalTree
  rw [nodeTrace_eq]
  rfl

theorem nodesIn_iff {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) :
    NodesIn T T' ↔ External.ZhangMirarab2022.NodesIn T T' :=
  forall_congr' fun P => imp_congr (isVertexPartition_iff T' P)
    (exists_congr fun j => isVertexPartition_iff (T j) P)

theorem dynamicProgram_iff (X : Type*) [Fintype X] [DecidableEq X] :
    DynamicProgram X ↔ External.ZhangMirarab2022.DynamicProgram X := by
  unfold DynamicProgram External.ZhangMirarab2022.DynamicProgram
  simp only [finalTree_eq, nodesIn_iff, quartetSupport_eq]
  exact Iff.rfl

theorem greedyFrom_eq (w : QuartetTree X → ℝ) (t : Finset X × Finset (Finset X)) (l : List X) :
    greedyFrom w t l = AstralPro2.greedyFrom w t l := by
  induction l generalizing t with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨C, R⟩ := t
    rw [greedyFrom, AstralPro2.greedyFrom.eq_2 w, ih, placeBest_eq]

theorem greedyTree_eq (w : QuartetTree X → ℝ) (l : List X) :
    greedyTree w l = AstralPro2.greedyTree w l := by
  cases l with
  | nil => rfl
  | cons x rest => rw [greedyTree, AstralPro2.greedyTree.eq_2 w, greedyFrom_eq]

omit [Fintype X] in
theorem restrictTo_eq (C : Finset X) (R : Finset (Finset X)) :
    restrictTo C R = AstralPro2.restrictTo C R := rfl

theorem isNNI_iff (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) :
    IsNNI T A₁ A₂ B₁ ↔ AstralPro2.IsNNI T A₁ A₂ B₁ := Iff.rfl

theorem nniMove_eq (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) :
    nniMove T A₁ A₂ B₁ = AstralPro2.nniMove T A₁ A₂ B₁ := rfl

theorem nniNeighbors_eq (T : Finset (Finset X)) : nniNeighbors T = AstralPro2.nniNeighbors T :=
  rfl

theorem isNNIScan_iff (scan : Finset (Finset X) → List (Finset (Finset X))) :
    IsNNIScan scan ↔ AstralPro2.IsNNIScan scan := Iff.rfl

omit [Fintype X] [DecidableEq X] in
theorem firstImproving_eq (f : Finset (Finset X) → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (T : Finset (Finset X)) :
    firstImproving f scan T = AstralPro2.firstImproving f scan T := rfl

omit [Fintype X] [DecidableEq X] in
theorem nniPath_eq (f : Finset (Finset X) → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (T : Finset (Finset X)) :
    nniPath f scan b T = AstralPro2.nniPath f scan b T := by
  induction b generalizing T with
  | zero => rfl
  | succ b ih =>
    cases h : AstralPro2.firstImproving f scan T with
    | some T' =>
      rw [AstralPro2.nniPath_succ_of_eq_some b h, nniPath, firstImproving_eq, h]
      exact congrArg (T :: ·) (ih T')
    | none =>
      rw [AstralPro2.nniPath_succ_of_eq_none b h, nniPath, firstImproving_eq, h]

omit [Fintype X] [DecidableEq X] in
theorem nniPhase_eq (f : Finset (Finset X) → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (T : Finset (Finset X)) :
    nniPhase f scan b T = AstralPro2.nniPhase f scan b T := by
  induction b generalizing T with
  | zero => rfl
  | succ b ih =>
    cases h : AstralPro2.firstImproving f scan T with
    | some T' =>
      rw [AstralPro2.nniPhase_succ_of_eq_some b h, nniPhase, firstImproving_eq, h]
      exact ih T'
    | none =>
      rw [AstralPro2.nniPhase_succ_of_eq_none b h, nniPhase, firstImproving_eq, h]

theorem greedyRound_eq (w : QuartetTree X → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (order : List X) :
    greedyRound w scan b order = AstralPro2.greedyRound w scan b order := by
  unfold greedyRound AstralPro2.greedyRound
  rw [greedyTree_eq, nniPhase_eq, funext (quartetSupport_eq w)]
  rfl

theorem astralPro2_eq (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) :
    astralPro2 w x₀ scan b orders = AstralPro2.astralPro2 w x₀ scan b orders := by
  unfold astralPro2 AstralPro2.astralPro2
  rw [finalTree_eq]
  simp only [greedyRound_eq]

theorem finalOf_eq (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) (r : ℕ) :
    finalOf w x₀ G r = AstralPro2.finalOf w x₀ G r :=
  finalTree_eq _ _ _

theorem dynamicRepeats_eq (v : ℕ → ℝ) : dynamicRepeats v = AstralPro2.dynamicRepeats v := rfl

theorem dynamicRounds_eq (v : ℕ → ℝ) : dynamicRounds v = AstralPro2.dynamicRounds v := rfl

omit [Fintype X] in
theorem dynamicRepeatsTree_eq (t : ℕ → Finset (Finset X)) :
    dynamicRepeatsTree t = AstralPro2.dynamicRepeatsTree t := rfl

omit [Fintype X] in
theorem dynamicRoundsTree_eq (t : ℕ → Finset (Finset X)) :
    dynamicRoundsTree t = AstralPro2.dynamicRoundsTree t := rfl

theorem astralPro2Dynamic_eq (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    astralPro2Dynamic w x₀ G = AstralPro2.astralPro2Dynamic w x₀ G := by
  unfold astralPro2Dynamic AstralPro2.astralPro2Dynamic
  have hv : (fun r => quartetSupport w (finalOf w x₀ G r)) =
      fun r => Phylogenetics.quartetSupport w (AstralPro2.finalOf w x₀ G r) :=
    funext fun r => by rw [quartetSupport_eq, finalOf_eq]
  rw [hv, finalOf_eq]
  rfl

theorem astralPro2DynamicTree_eq (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    astralPro2DynamicTree w x₀ G = AstralPro2.astralPro2DynamicTree w x₀ G := by
  unfold astralPro2DynamicTree AstralPro2.astralPro2DynamicTree
  rw [show finalOf w x₀ G = AstralPro2.finalOf w x₀ G from funext (finalOf_eq w x₀ G)]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem tripartition_eq : Tripartition X = AstralPro2.Tripartition X := rfl

theorem tripWeight_eq (w : QuartetTree X → ℝ) (q : Tripartition X) :
    tripWeight w q = AstralPro2.tripWeight w q := tripartitionWeight_eq _ _ _ _

theorem greedyQueries_eq (w : QuartetTree X → ℝ) (t : Finset X × Finset (Finset X))
    (l : List X) : greedyQueries w t l = AstralPro2.greedyQueries w t l := by
  induction l generalizing t with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨C, R⟩ := t
    rw [greedyQueries, AstralPro2.greedyQueries.eq_2 w, ih, placeBest_eq]
    rfl

theorem treeQueries_eq (x₀ : X) (T : Finset (Finset X)) :
    treeQueries x₀ T = AstralPro2.treeQueries x₀ T := rfl

theorem nniQueries_eq (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (T : Finset (Finset X)) :
    nniQueries w x₀ scan b T = AstralPro2.nniQueries w x₀ scan b T := by
  induction b generalizing T with
  | zero => rfl
  | succ b ih =>
    have hf : quartetSupport w = Phylogenetics.quartetSupport w := funext (quartetSupport_eq w)
    cases h : AstralPro2.firstImproving (Phylogenetics.quartetSupport w) scan T with
    | some T' =>
      rw [AstralPro2.nniQueries_succ_of_eq_some b h, nniQueries, hf, firstImproving_eq, h]
      exact congrArg (treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀) ∪ ·) (ih T')
    | none =>
      rw [AstralPro2.nniQueries_succ_of_eq_none b h, nniQueries, hf, firstImproving_eq, h]
      exact union_empty _

theorem roundQueries_eq (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (l : List X) :
    roundQueries w x₀ scan b l = AstralPro2.roundQueries w x₀ scan b l := by
  cases l with
  | nil => rfl
  | cons x rest =>
    rw [roundQueries, AstralPro2.roundQueries.eq_2 w, greedyQueries_eq, greedyTree_eq,
      nniQueries_eq]
    rfl

theorem finalQueries_eq (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    finalQueries x₀ T = AstralPro2.finalQueries x₀ T := rfl

theorem runQueries_eq (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) :
    runQueries w x₀ scan b orders = AstralPro2.runQueries w x₀ scan b orders := by
  unfold runQueries AstralPro2.runQueries
  simp only [roundQueries_eq, greedyRound_eq]
  rfl

end Search

/-! ### The two-step greedy search and the overall algorithm -/

section TwoStep

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem restrictClusters_eq (Z : Finset X) (H : Finset (Finset X)) :
    restrictClusters Z H = Phylogenetics.restrictClusters Z H := rfl

omit [Fintype X] in
theorem ofSub_eq {Z : Finset X} (H : Finset (Finset ↥Z)) : ofSub H = AstralPro2.ofSub H := rfl

omit [Fintype X] in
theorem QuartetTree.map_eq {Y : Type*} [DecidableEq Y] {ι : Y → X} (hι : Function.Injective ι)
    (s : QuartetTree Y) : s.map hι = Phylogenetics.QuartetTree.map hι s := rfl

omit [Fintype X] in
theorem subWeight_eq (Z : Finset X) (w : QuartetTree X → ℝ) :
    subWeight Z w = AstralPro2.subWeight Z w := rfl

omit [Fintype X] [DecidableEq X] in
/-- A choice by `dite` on `∃ x, P x` depends only on the predicate `P`, up to equivalence. -/
private theorem dite_exists_choose_congr {α : Type*} {P Q : α → Prop} (e : ∀ x, P x ↔ Q x)
    (d : α) {i : Decidable (∃ x, P x)} {j : Decidable (∃ x, Q x)} :
    @dite _ (∃ x, P x) i (fun h => h.choose) (fun _ => d) =
      @dite _ (∃ x, Q x) j (fun h => h.choose) (fun _ => d) := by
  obtain rfl : P = Q := funext fun x => propext (e x)
  by_cases h : ∃ x, P x
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]

theorem branchOf_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (x : X) :
    branchOf w B Y x = AstralPro2.branchOf w B Y x := by
  unfold branchOf AstralPro2.branchOf
  exact dite_exists_choose_congr (fun U => by rw [placeBest_eq, place_eq]) ∅

theorem branchPart_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y U : Finset X) :
    branchPart w B Y U = AstralPro2.branchPart w B Y U := by
  unfold branchPart AstralPro2.branchPart
  rw [show branchOf w B Y = AstralPro2.branchOf w B Y from funext (branchOf_eq w B Y)]

theorem partitionTreeFull_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X)
    (σ : List X) (U : Finset X) :
    partitionTreeFull w B Y σ U = AstralPro2.partitionTreeFull w B Y σ U := by
  unfold partitionTreeFull AstralPro2.partitionTreeFull
  rw [greedyFrom_eq, branchPart_eq]

theorem keptTaxa_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : keptTaxa w B Y σ U = AstralPro2.keptTaxa w B Y σ U := by
  unfold keptTaxa AstralPro2.keptTaxa
  rw [branchPart_eq, partitionTreeFull_eq]
  rfl

theorem partitionTree_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X)
    (σ : List X) (U : Finset X) :
    partitionTree w B Y σ U = AstralPro2.partitionTree w B Y σ U := by
  unfold partitionTree AstralPro2.partitionTree
  rw [keptTaxa_eq, partitionTreeFull_eq]
  rfl

theorem superTaxa_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    superTaxa w B Y σ = AstralPro2.superTaxa w B Y σ := by
  unfold superTaxa AstralPro2.superTaxa
  rw [show keptTaxa w B Y σ = AstralPro2.keptTaxa w B Y σ from funext (keptTaxa_eq w B Y σ)]

theorem superTree_eq (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    superTree w B Y σ = AstralPro2.superTree w B Y σ := by
  unfold superTree AstralPro2.superTree
  refine dite_exists_choose_congr (fun S => ?_) ∅
  simp only [isBinaryClusterTree_iff, superTaxa_eq, keptTaxa_eq, partitionTree_eq, restrictTo_eq]

omit [Fintype X] in
theorem backbone_eq (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) :
    backbone w scanSub bY Y ordersY = AstralPro2.backbone w scanSub bY Y ordersY := by
  unfold backbone AstralPro2.backbone
  by_cases h : Y.Nonempty
  · rw [dite_eq_left h, dite_eq_left h, astralPro2_eq]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]

omit [Fintype X] in
theorem interchangesOn_eq (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (m : ℕ)
    (Z : Finset X) (S : Finset (Finset X)) :
    interchangesOn w scanSub m Z S = AstralPro2.interchangesOn w scanSub m Z S := by
  unfold interchangesOn AstralPro2.interchangesOn
  by_cases h : Z.Nonempty
  · rw [dite_eq_left h, dite_eq_left h, nniPhase_eq, funext (quartetSupport_eq (subWeight Z w))]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]

theorem twoStepTree_eq (w : QuartetTree X → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (Y : Finset X)
    (B : Finset (Finset X)) (σ : List X) :
    twoStepTree w scan scanSub Y B σ = AstralPro2.twoStepTree w scan scanSub Y B σ := by
  unfold twoStepTree AstralPro2.twoStepTree
  dsimp only
  rw [interchangesOn_eq, superTree_eq, superTaxa_eq, greedyFrom_eq, nniPhase_eq,
    funext (quartetSupport_eq w)]
  rfl

theorem twoStepRound_eq (w : QuartetTree X → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) (σ : List X) :
    twoStepRound w scan scanSub bY Y ordersY σ =
      AstralPro2.twoStepRound w scan scanSub bY Y ordersY σ := by
  unfold twoStepRound AstralPro2.twoStepRound
  rw [twoStepTree_eq, backbone_eq]

namespace RoundChoices

/-- The random choices of the library with the same fields. -/
def toLib (c : RoundChoices X) : AstralPro2.RoundChoices X where
  orders := c.orders
  backboneTaxa := c.backboneTaxa
  backboneOrders := c.backboneOrders
  taxonOrder := c.taxonOrder

theorem valid_iff (c : RoundChoices X) : c.Valid ↔ c.toLib.Valid := Iff.rfl

end RoundChoices

theorem overallRound_eq (w : QuartetTree X → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) (j : ℕ) :
    overallRound w scan scanSub b bY c j =
      AstralPro2.overallRound w scan scanSub b bY c.toLib j := by
  unfold overallRound AstralPro2.overallRound
  rw [greedyRound_eq, twoStepRound_eq]
  rfl

theorem astralPro2Overall_eq (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) :
    astralPro2Overall w x₀ scan scanSub b bY c =
      AstralPro2.astralPro2Overall w x₀ scan scanSub b bY c.toLib := by
  unfold astralPro2Overall AstralPro2.astralPro2Overall
  rw [funext (overallRound_eq w scan scanSub b bY c), astralPro2DynamicTree_eq]

end TwoStep

end AstralPro2Challenge
