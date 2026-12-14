module

public import AstralPro2.Search.Overall
public import AstralPro2.Score.Counters
public import AstralPro2.Score.Total

/-!
# The Supplementary Material

The claims of the Supplementary Material of Zhang, Mirarab 2022 about the algorithm of ASTRAL-Pro 2
that the paper's Section 2 refers to ("see Supplementary Material for details"), with the per-locus
quartet score `q(T, 𝒢)` (`External.Zhang2020.perLocusScoreTotal`) where the claim is about it.

* `supplement_counters` (`supp:counters`), Algorithm S1: the counters compute `w_pro(A|B|C)` of
  Lemma 4 of Zhang et al. 2020, and recoloring a species keeps them up to date, with line 7 without
  its last term, as in ASTER's code.
* `supplement_countersPrinted` (`supp:counters-printed`), Algorithm S1 with line 7 as printed: the
  global counter is `w_pro` plus the term `C(v_X, 2) u_Y u_Z` summed over the speciation nodes, and
  it is not `w_pro` on the gene tree `((a, b), (c, d))`.
* `supplement_supertree` (`supp:supertree`), two-step greedy tree search, step 5: the partition
  trees define a unique super-tree.
* `supplement_twoStep` (`supp:twostep`), two-step greedy tree search: a two-step greedy tree is a
  binary tree on all the species.
* `supplement_overall` (`supp:overall`), the overall optimization algorithm: default greedy trees
  for fewer than `100` species and two-step greedy trees otherwise, rounds added four at a time
  until the tree does not change, and the dynamic program over the internal nodes of the greedy
  trees.

The counters are stated on ordered gene trees (`GTree`), and `w_pro` by Lemmas 2 and 4 of Zhang et
al. 2020. Lemma 4 also says that `w_pro` summed over the tripartitions of a species tree is its
per-locus quartet score; that result of ASTRAL-Pro is not used here, so no statement links the
counters to the weights `plWeight` with which the other claims are stated.

The statements assume Proposition 1 of Zhang et al. 2020 (`External.Zhang2020.Proposition1`),
Theorem 3 of Zhang, Mirarab 2022 (wASTRAL, `External.ZhangMirarab2022.Theorem3`) and the
correctness of wASTRAL's final dynamic program (`External.ZhangMirarab2022.DynamicProgram`) where
their proofs use them, the latter two also for the trees on the species of a backbone, as trees
over the subtype.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020 External.ZhangMirarab2022

section Counters

variable {S : Type*} [DecidableEq S]

/-- **The counters of Algorithm S1 compute `w_pro`** (`supp:counters`; Supplementary Material,
Algorithm S1: "A global counter `Q` updates `w_pro(A|B|C)` with the current species tree
tripartition `A|B|C`, where `w_pro` is defined in Lemma 4 of Zhang et al. (2020)"), with line 7
without its last term `C(v_X, 2) u_Y u_Z`, as in ASTER's code: on a gene family tree whose
speciation nodes have children with disjoint species sets, for any coloring of the species, the
global counter is `w_pro` of that coloring; and after a species changes color and the counters of
the nodes above its leaves are recomputed (`UpdateCounters`, `RecursiveUpdate`), the global counter
is `w_pro` of the new coloring. -/
theorem supplement_counters (col : S → Option (Fin 3)) {T : GTree S} (hT : T.SpeciesDisjoint) :
    (totalQ (qCorrected col) T : ℚ) = wpro col T ∧
      ∀ (col' : S → Option (Fin 3)) (i : S), (∀ s, s ≠ i → col' s = col s) →
        ((recolor line7Corrected (col i) (col' i) i (annotate line7Corrected col T)).globalQ :
          ℚ) = wpro col' T :=
  ⟨totalQ_qCorrected_eq_wpro col hT, fun _ _ h => globalQ_recolor_eq_wpro h hT⟩

/-- **Algorithm S1 as printed counts some quartet classes twice** (`supp:counters-printed`;
Supplementary Material, Algorithm S1, line 7): with line 7 as printed, the global counter is `w_pro`
plus the term `C(v_X, 2) u_Y u_Z` summed over the speciation nodes and the colors; it differs from
`w_pro` on a gene tree with only speciations and one copy of each species, `((a, b), (c, d))`; and
over the two tripartitions `{a, b}|{c}|{d}` and `{c, d}|{a}|{b}` of the species tree `ab|cd` it
sums to `2`, where `w_pro` sums to `1`. -/
theorem supplement_countersPrinted :
    (∀ (col : S → Option (Fin 3)) (T : GTree S), T.SpeciesDisjoint →
        (totalQ (qPrinted col) T : ℚ) = wpro col T + totalQ (qExtra col) T) ∧
      (∃ (T : GTree (Fin 4)) (col : Fin 4 → Option (Fin 3)),
        T.SpeciesDisjoint ∧ T.AllSpeciation ∧ (totalQ (qPrinted col) T : ℚ) ≠ wpro col T) ∧
      totalQ (qPrinted colAB) exTree + totalQ (qPrinted colCD) exTree = 2 ∧
      wpro colAB exTree + wpro colCD exTree = 1 :=
  ⟨fun col _ hT => totalQ_qPrinted_eq_wpro_add col hT, exists_totalQ_qPrinted_ne_wpro,
    totalQ_qPrinted_colAB_add_colCD⟩

end Counters

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The partition trees define a unique super-tree** (`supp:supertree`; Supplementary Material,
two-step greedy tree search, step 5: "the partition trees are compatible with each others and
trivially define a unique super-tree"), given Theorem 3 of wASTRAL: for a binary backbone `B` on
the species `Y`, any weights and an order `σ` of all the species, there is exactly one binary tree
on the species of the backbone and those kept in the partition trees whose restriction to the
species of each partition tree is that partition tree. -/
theorem supplement_supertree (hT3 : Theorem3 S) (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {Y : Finset S} {B : Finset (Finset S)} (hB : IsBinaryClusterTree 𝒞 Y B) {σ : List S}
    (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    ∃! T, IsBinaryClusterTree univ (superTaxa w B Y σ) T ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) T = partitionTree w B Y σ U :=
  existsUnique_superTree hT3 hB (hB.nonempty Y hB.self_mem) hσ hσall

/-- **A two-step greedy tree is a binary tree on all the species** (`supp:twostep`; Supplementary
Material, two-step greedy tree search, steps 1 to 8), given Theorem 3 of wASTRAL for trees on all
the species and on the species `Y` of the backbone and the correctness of wASTRAL's final dynamic
program on `Y`: for any weights, a backbone of at least two species, scans of the interchanges,
orders of the backbone's species for its rounds and an order of all the species. -/
theorem supplement_twoStep (hT3 : Theorem3 S) {Y : Finset S} (hT3Y : Theorem3 Y)
    (hDPY : DynamicProgram Y) (w : QuartetTree S → ℝ)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset S, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (bY : ℕ) (hY : 2 ≤ Y.card)
    {ordersY : Fin Y.card → List Y} (hnd : ∀ j, (ordersY j).Nodup) (hall : ∀ j y, y ∈ ordersY j)
    {σ : List S} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryTree (twoStepRound w scan scanSub bY Y ordersY σ) :=
  isBinaryTree_twoStepRound hT3 hT3Y hDPY hscan hscanSub bY hY hnd hall hσ hσall

/-- **ASTRAL-Pro 2, the overall optimization algorithm** (`supp:overall`; Supplementary Material,
"The overall optimization algorithm"), given Proposition 1 of Zhang et al. 2020, Theorem 3 of
wASTRAL and the correctness of its final dynamic program, on all the species and on the species of
each backbone: for tagged gene trees, valid random choices and scans of the interchanges, the
algorithm settles on `8` to `24` rounds; its output is a binary tree whose internal nodes are
internal nodes of the greedy trees of those rounds, of largest per-locus quartet score among the
binary trees with that property, so at least that of the output with fewer rounds and of each greedy
tree; every repetition of step 2 before the last changed the tree; and if it stops before `24`
rounds, the last four rounds did not change it. -/
theorem supplement_overall (hP1 : Proposition1 S) (hT3 : Theorem3 S)
    (hDP : DynamicProgram S) (hT3Y : ∀ Y : Finset S, Theorem3 Y)
    (hDPY : ∀ Y : Finset S, DynamicProgram Y) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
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
  intro G t out
  have : Nonempty S := ⟨x₀⟩
  obtain ⟨h8, h24, hbin, hnodes, hopt, hmono, hgreedy, hrep, hstop⟩ :=
    astralPro2Overall_spec hT3 hDP hT3Y hDPY (plWeight 𝒢) x₀ hscan hscanSub b bY hc
  exact ⟨h8, h24, hbin, hnodes,
    fun T' hT' hN => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hopt T' hT' hN),
    fun r hr hle => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hmono r hr hle),
    fun j hj => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hgreedy j hj), hrep, hstop⟩

end AstralPro2
