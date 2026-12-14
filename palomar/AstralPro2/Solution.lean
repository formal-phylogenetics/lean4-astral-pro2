module

public import AstralPro2.Defs
public import AstralPro2.Bridge
public import AstralPro2.Section1
public import AstralPro2.Section2
public import AstralPro2.Supplement

/-! # ASTRAL-Pro 2 (Zhang, Mirarab 2022): the proofs of the statements of record

Restates each theorem of `AstralPro2.Challenge` word for word, in the namespace
`AstralPro2Challenge`, and proves it from the library (formalize-math-paper, Phase 6), through the
agreement of the Challenge's definitions with those of the library (`AstralPro2.Bridge`). It is the
entry point of the library. The library's proofs use Proposition 1 of ASTRAL-Pro
(`External.Zhang2020.proposition1`), and Theorem 3 of wASTRAL and the correctness of its final
dynamic program (`External.ZhangMirarab2022.theorem3`, `External.ZhangMirarab2022.dynamicProgram`),
proved from lean4-astral-pro and lean4-wastral.

The claims of the Supplementary Material are proved from `AstralPro2.Supplement`. Their gene trees,
gene trees with counters and random choices of the rounds are inductive types and a structure of
the Challenge, distinct from those of the library: the proofs pass to the library's through
`GTree.toLib`, `ATree.toLib` and `RoundChoices.toLib`, with which every function they use
commutes. -/

@[expose] public noncomputable section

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
  obtain ⟨h1, h2⟩ := AstralPro2.section1_extends G.toLib hG hinj hspec T
  refine ⟨h1, ?_⟩
  rw [quartetSupport_eq, geneQuartetWeight_eq]
  exact h2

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
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section1_linear (fun g => (𝒢 g).toLib) x₀
    ((isNNIScan_iff scan).1 hscan) b hnd hall
  refine ⟨?_, fun w' hw' => ?_, fun q => ?_⟩
  · rw [runQueries_eq]
    exact h1
  · rw [astralPro2_eq, astralPro2_eq]
    refine h2 w' fun q hq => ?_
    have h := hw' q (by rw [runQueries_eq]; exact hq)
    rw [tripWeight_eq, tripWeight_eq] at h
    exact h
  · exact (tripWeight_eq _ q).trans ((h3 q).trans
      (Finset.sum_congr rfl fun g _ => (tripWeight_eq _ q).symm))

/-- **Each species is placed where it maximizes the per-locus score** (Section 2, step (i)): the
placement step returns a placement of `i` on `R` of largest per-locus score on `insert i C`. -/
theorem section2_place {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)}
    {C : Finset S} {R : Finset (Finset S)} (hR : IsBinaryClusterTree 𝒞 C R) {i : S}
    (hi : i ∉ C) :
    placeBest (plWeight 𝒢) R C i ∈ placements R i ∧
      ∀ P ∈ placements R i, perLocusScoreTotalOn (insert i C) 𝒢 P ≤
        perLocusScoreTotalOn (insert i C) 𝒢 (placeBest (plWeight 𝒢) R C i) := by
  have h := AstralPro2.section2_place (𝒢 := fun g => (𝒢 g).toLib) h𝒢
    ((isBinaryClusterTree_iff 𝒞 C R).1 hR) hi
  rw [placeBest_eq]
  exact h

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
  intro f
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := AstralPro2.section2_nni (𝒢 := fun g => (𝒢 g).toLib) h𝒢
    ((isNNIScan_iff scan).1 hscan) b hT
  have hf : f = Phylogenetics.quartetSupport (AstralPro2.plWeight fun g => (𝒢 g).toLib) :=
    funext (quartetSupport_eq _)
  rw [nniPath_eq, nniPhase_eq, hf]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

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
  intro T
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_dp (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀
    ((isNNIScan_iff scan).1 hscan) b hr hnd hall
  have hT : T = fun j => AstralPro2.greedyRound (plWeight 𝒢) scan b (orders j) :=
    funext fun j => greedyRound_eq _ _ _ _
  rw [astralPro2_eq, hT]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

/-- **The final step for greedy trees from any strategy** (Section 2, steps (i) and (iv)):
`section2_dp` for any binary greedy trees, those of the divide-and-conquer variant included. -/
theorem section2_final {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {r : ℕ} (hr : 0 < r)
    {T : Fin r → Finset (Finset S)} (hT : ∀ j, IsBinaryTree (T j)) :
    IsBinaryTree (finalTree (plWeight 𝒢) x₀ T) ∧ NodesIn T (finalTree (plWeight 𝒢) x₀ T) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T) := by
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_final (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hr hT
  rw [finalTree_eq]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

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
  intro t v out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := AstralPro2.section2_dynamic
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hG
  have ht : t = AstralPro2.finalOf (plWeight 𝒢) x₀ G := funext (finalOf_eq _ _ _)
  have hv : v = fun r => Phylogenetics.quartetSupport (plWeight 𝒢)
      (AstralPro2.finalOf (plWeight 𝒢) x₀ G r) :=
    funext fun r => by rw [← finalOf_eq, ← quartetSupport_eq]
  have hout : out = AstralPro2.astralPro2Dynamic (plWeight 𝒢) x₀ G :=
    astralPro2Dynamic_eq _ _ _
  rw [hv, hout, ht]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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
  intro t out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := AstralPro2.section2_dynamicTree
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hG
  have ht : t = AstralPro2.finalOf (plWeight 𝒢) x₀ G := funext (finalOf_eq _ _ _)
  have hout : out = AstralPro2.astralPro2DynamicTree (plWeight 𝒢) x₀ G :=
    astralPro2DynamicTree_eq _ _ _
  have hq : quartetSupport (plWeight 𝒢) = Phylogenetics.quartetSupport (plWeight 𝒢) :=
    funext (quartetSupport_eq _)
  rw [hout, ht, hq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Adding taxa onto a backbone tree** (Section 2, feature (iii)): placing species one by one onto
a binary backbone gives a binary tree that restricts to the backbone, reading at most `4 n²`
tripartition weights per species added. -/
theorem section2_backbone (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {C₀ : Finset S} {R₀ : Finset (Finset S)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List S}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    IsBinaryClusterTree univ (C₀ ∪ l.toFinset) (greedyFrom w (C₀, R₀) l).2 ∧
      restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ ∧
      (greedyQueries w (C₀, R₀) l).card ≤ l.length * (4 * Fintype.card S ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section2_backbone w
    ((isBinaryClusterTree_iff 𝒞 C₀ R₀).1 hR₀) hl hdisj
  rw [greedyFrom_eq, greedyQueries_eq]
  exact ⟨(isBinaryClusterTree_iff _ _ _).2 h1, h2, h3⟩

omit [Fintype S] in
/-- **Polytomies** (Section 2, feature (iv)): all binary resolutions of a gene tree, with new nodes
and polytomies tagged as duplications, give it the same per-locus score. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  rw [GeneFamilyTree.perLocusScore_eq, GeneFamilyTree.perLocusScore_eq, resolveTags_toLib,
    resolveTags_toLib]
  exact AstralPro2.section2_polytomy (G := G.toLib) hG hH₁ hH₂ hsub₁ hsub₂ T

omit [Fintype S] in
/-- **The counters of Algorithm S1 compute `w_pro`** (`supp:counters`; Supplementary Material,
Algorithm S1), line 7 without its last term `C(v_X, 2) u_Y u_Z` as in ASTER's code: the global
counter is `w_pro` of the coloring, also after a species changes color (`UpdateCounters`). -/
theorem supplement_counters (col : S → Option (Fin 3)) {T : GTree S} (hT : T.SpeciesDisjoint) :
    (totalQ (qCorrected col) T : ℚ) = wpro col T ∧
      ∀ (col' : S → Option (Fin 3)) (i : S), (∀ s, s ≠ i → col' s = col s) →
        ((recolor line7Corrected (col i) (col' i) i (annotate line7Corrected col T)).globalQ :
          ℚ) = wpro col' T := by
  obtain ⟨h1, h2⟩ := AstralPro2.supplement_counters col ((GTree.speciesDisjoint_iff T).1 hT)
  refine ⟨?_, fun col' i h => ?_⟩
  · rw [totalQ_eq (qCorrected_eq col), wpro_eq]
    exact h1
  · rw [ATree.globalQ_eq, recolor_toLib, annotate_toLib, wpro_eq]
    exact h2 col' i h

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
  obtain ⟨h1, ⟨T₀, col₀, hT₁, hT₂, hT₃⟩, h3, h4⟩ := AstralPro2.supplement_countersPrinted (S := S)
  refine ⟨fun col T hT => ?_, ⟨GTree.ofLib T₀, col₀, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [totalQ_eq (qPrinted_eq col), wpro_eq, totalQ_eq (qExtra_eq col)]
    exact h1 col T.toLib ((GTree.speciesDisjoint_iff T).1 hT)
  · rw [GTree.speciesDisjoint_iff, GTree.toLib_ofLib]
    exact hT₁
  · rw [GTree.allSpeciation_iff, GTree.toLib_ofLib]
    exact hT₂
  · rw [totalQ_eq (qPrinted_eq col₀), wpro_eq, GTree.toLib_ofLib]
    exact hT₃
  · rw [totalQ_eq (qPrinted_eq colAB), totalQ_eq (qPrinted_eq colCD), exTree_toLib]
    exact h3
  · rw [wpro_eq, wpro_eq, exTree_toLib]
    exact h4

/-- **The partition trees define a unique super-tree** (`supp:supertree`; Supplementary Material,
two-step greedy tree search, step 5): exactly one binary tree on the backbone's and the kept species
restricts to each partition tree. -/
theorem supplement_supertree (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {Y : Finset S} {B : Finset (Finset S)} (hB : IsBinaryClusterTree 𝒞 Y B) {σ : List S}
    (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    ∃! T, IsBinaryClusterTree univ (superTaxa w B Y σ) T ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) T = partitionTree w B Y σ U := by
  have h := AstralPro2.supplement_supertree w
    ((isBinaryClusterTree_iff 𝒞 Y B).1 hB) hσ hσall
  simp only [isBinaryClusterTree_iff, superTaxa_eq, keptTaxa_eq, partitionTree_eq, restrictTo_eq]
  exact h

/-- **A two-step greedy tree is a binary tree on all the species** (`supp:twostep`; Supplementary
Material, two-step greedy tree search, steps 1 to 8). -/
theorem supplement_twoStep {Y : Finset S} (w : QuartetTree S → ℝ)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset S, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (bY : ℕ) (hY : 2 ≤ Y.card)
    {ordersY : Fin Y.card → List Y} (hnd : ∀ j, (ordersY j).Nodup) (hall : ∀ j y, y ∈ ordersY j)
    {σ : List S} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryTree (twoStepRound w scan scanSub bY Y ordersY σ) := by
  rw [twoStepRound_eq]
  exact AstralPro2.supplement_twoStep w ((isNNIScan_iff scan).1 hscan)
    (fun Z => (isNNIScan_iff _).1 (hscanSub Z)) bY hY hnd hall hσ hσall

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
  intro G t out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := AstralPro2.supplement_overall
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ ((isNNIScan_iff scan).1 hscan)
    (fun Z => (isNNIScan_iff _).1 (hscanSub Z)) b bY ((RoundChoices.valid_iff c).1 hc)
  have hG : G = AstralPro2.overallRound (plWeight 𝒢) scan scanSub b bY c.toLib :=
    funext (overallRound_eq _ _ _ _ _ _)
  have ht : t = AstralPro2.finalOf (plWeight 𝒢) x₀ G := funext (finalOf_eq _ _ _)
  have hout : out = AstralPro2.astralPro2Overall (plWeight 𝒢) x₀ scan scanSub b bY c.toLib :=
    astralPro2Overall_eq _ _ _ _ _ _ _
  rw [hout, ht, hG]
  exact ⟨h1, h2, h3, (nodesIn_iff _ _).2 h4, fun T' hT' hN => h5 T' hT' ((nodesIn_iff _ _).1 hN),
    h6, h7, h8, h9⟩

end AstralPro2Challenge
