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
entry point of the library.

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
  obtain ⟨h1, h2⟩ := AstralPro2.section1_extends G.toLib hG hinj hspec T
  refine ⟨h1, ?_⟩
  rw [quartetSupport_eq, geneQuartetWeight_eq]
  exact h2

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
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section1_linear ((theorem3_iff S).1 hT3)
    (fun g => (𝒢 g).toLib) x₀ ((isNNIScan_iff scan).1 hscan) b hnd hall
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
  have h := AstralPro2.section2_place ((proposition1_iff S).1 hP1) ((theorem3_iff S).1 hT3)
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 ((isBinaryClusterTree_iff 𝒞 C R).1 hR) hi
  rw [placeBest_eq]
  exact h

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
  intro f
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := AstralPro2.section2_nni ((proposition1_iff S).1 hP1)
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 ((isNNIScan_iff scan).1 hscan) b hT
  have hf : f = Phylogenetics.quartetSupport (AstralPro2.plWeight fun g => (𝒢 g).toLib) :=
    funext (quartetSupport_eq _)
  rw [nniPath_eq, nniPhase_eq, hf]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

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
  intro T
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_dp ((proposition1_iff S).1 hP1)
    ((theorem3_iff S).1 hT3) ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀
    ((isNNIScan_iff scan).1 hscan) b hr hnd hall
  have hT : T = fun j => AstralPro2.greedyRound (plWeight 𝒢) scan b (orders j) :=
    funext fun j => greedyRound_eq _ _ _ _
  rw [astralPro2_eq, hT]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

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
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_final ((proposition1_iff S).1 hP1)
    ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hr hT
  rw [finalTree_eq]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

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
  intro t v out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := AstralPro2.section2_dynamic ((proposition1_iff S).1 hP1)
    ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hG
  have ht : t = AstralPro2.finalOf (plWeight 𝒢) x₀ G := funext (finalOf_eq _ _ _)
  have hv : v = fun r => Phylogenetics.quartetSupport (plWeight 𝒢)
      (AstralPro2.finalOf (plWeight 𝒢) x₀ G r) :=
    funext fun r => by rw [← finalOf_eq, ← quartetSupport_eq]
  have hout : out = AstralPro2.astralPro2Dynamic (plWeight 𝒢) x₀ G :=
    astralPro2Dynamic_eq _ _ _
  rw [hv, hout, ht]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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
  intro t out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := AstralPro2.section2_dynamicTree
    ((proposition1_iff S).1 hP1) ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢
    x₀ hG
  have ht : t = AstralPro2.finalOf (plWeight 𝒢) x₀ G := funext (finalOf_eq _ _ _)
  have hout : out = AstralPro2.astralPro2DynamicTree (plWeight 𝒢) x₀ G :=
    astralPro2DynamicTree_eq _ _ _
  have hq : quartetSupport (plWeight 𝒢) = Phylogenetics.quartetSupport (plWeight 𝒢) :=
    funext (quartetSupport_eq _)
  rw [hout, ht, hq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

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
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section2_backbone ((theorem3_iff S).1 hT3) w
    ((isBinaryClusterTree_iff 𝒞 C₀ R₀).1 hR₀) hl hdisj
  rw [greedyFrom_eq, greedyQueries_eq]
  exact ⟨(isBinaryClusterTree_iff _ _ _).2 h1, h2, h3⟩

omit [Fintype S] in
/-- **Polytomies** (Section 2, feature (iv)): a gene tree with polytomies, resolved into any binary
tree whose new nodes and polytomies are tagged as duplications, has the same per-locus score for
every tree, whatever the resolution. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  rw [GeneFamilyTree.perLocusScore_eq, GeneFamilyTree.perLocusScore_eq, resolveTags_toLib,
    resolveTags_toLib]
  exact AstralPro2.section2_polytomy (G := G.toLib) hG hH₁ hH₂ hsub₁ hsub₂ T

omit [Fintype S] in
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
          ℚ) = wpro col' T := by
  obtain ⟨h1, h2⟩ := AstralPro2.supplement_counters col ((GTree.speciesDisjoint_iff T).1 hT)
  refine ⟨?_, fun col' i h => ?_⟩
  · rw [totalQ_eq (qCorrected_eq col), wpro_eq]
    exact h1
  · rw [ATree.globalQ_eq, recolor_toLib, annotate_toLib, wpro_eq]
    exact h2 col' i h

omit [Fintype S] in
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
two-step greedy tree search, step 5: "the partition trees are compatible with each others and
trivially define a unique super-tree"), given Theorem 3 of wASTRAL: for a binary backbone `B` on the
species `Y`, any weights and an order `σ` of all the species, there is exactly one binary tree on
the species of the backbone and those kept in the partition trees whose restriction to the species
of each partition tree is that partition tree. -/
theorem supplement_supertree (hT3 : Theorem3 S) (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {Y : Finset S} {B : Finset (Finset S)} (hB : IsBinaryClusterTree 𝒞 Y B) {σ : List S}
    (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    ∃! T, IsBinaryClusterTree univ (superTaxa w B Y σ) T ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) T = partitionTree w B Y σ U := by
  have h := AstralPro2.supplement_supertree ((theorem3_iff S).1 hT3) w
    ((isBinaryClusterTree_iff 𝒞 Y B).1 hB) hσ hσall
  simp only [isBinaryClusterTree_iff, superTaxa_eq, keptTaxa_eq, partitionTree_eq, restrictTo_eq]
  exact h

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
    IsBinaryTree (twoStepRound w scan scanSub bY Y ordersY σ) := by
  rw [twoStepRound_eq]
  exact AstralPro2.supplement_twoStep ((theorem3_iff S).1 hT3) ((theorem3_iff Y).1 hT3Y)
    ((dynamicProgram_iff Y).1 hDPY) w ((isNNIScan_iff scan).1 hscan)
    (fun Z => (isNNIScan_iff _).1 (hscanSub Z)) bY hY hnd hall hσ hσall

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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := AstralPro2.supplement_overall
    ((proposition1_iff S).1 hP1) ((theorem3_iff S).1 hT3) ((dynamicProgram_iff S).1 hDP)
    (fun Y => (theorem3_iff Y).1 (hT3Y Y)) (fun Y => (dynamicProgram_iff Y).1 (hDPY Y))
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
