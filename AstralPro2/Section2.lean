module

public import AstralPro2.Search.Algorithm
public import AstralPro2.Search.Cost
public import AstralPro2.Score.Polytomy
public import AstralPro2.Score.Total

/-!
# Section 2 (New features and results)

The claims of Zhang, Mirarab 2022, Section 2, about the algorithm of ASTRAL-Pro 2 and its features,
for the per-locus quartet score `q(T, 𝒢)` (`External.Zhang2020.perLocusScoreTotal`) of tagged gene
trees `𝒢`, run with the per-locus weights `plWeight 𝒢`.

* `section2_place` (`sec2:place`), step (i): each species is placed "at a place maximizing the
  per-locus quartet score".
* `section2_nni` (`sec2:nni`), step (ii): "perform up to `O(√n)` NNI moves to improve its score",
  each the first successful move of a scan of the interchanges, as the Supplementary Material says.
* `section2_dp` (`sec2:dp`), steps (iii) and (iv): "each internal node of the output tree is in at
  least one of the r greedy trees", and the output is optimal under that constraint.
* `section2_final` (`sec2:dac`): the same for greedy trees built in any way, the divide-and-conquer
  variant of step (i) for `n ≥ 100` included.
* `section2_dynamic` (`feat:dynamic-r`), feature (ii): the dynamic choice of the number of rounds,
  which stops when the optimal score does not improve.
* `section2_dynamicTree` (`feat:dynamic-r`): the rule of the Supplementary Material, which stops
  when the output tree does not change, and stops no earlier than the rule on the score.
* `section2_backbone` (`feat:backbone`), feature (iii): placing taxa onto a backbone tree keeps it,
  with a number of weights read per species that does not depend on the gene trees.
* `section2_polytomy` (`feat:polytomy`), feature (iv): polytomies resolved at random and tagged as
  duplications are ignored.

The statements assume Proposition 1 of Zhang et al. 2020 (`External.Zhang2020.Proposition1`),
Theorem 3 of Zhang, Mirarab 2022 (wASTRAL, `External.ZhangMirarab2022.Theorem3`) and the correctness
of wASTRAL's final dynamic program (`External.ZhangMirarab2022.DynamicProgram`), where their proofs
use them.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020 External.ZhangMirarab2022

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Each species is placed where it maximizes the per-locus score** (`sec2:place`; Zhang, Mirarab
2022, Section 2, step (i)), given Proposition 1 of Zhang et al. 2020 and Theorem 3 of wASTRAL: for
tagged gene trees, a binary tree `R` on the species `C` and a species `i ∉ C`, the placement step
returns a placement of `i` on `R` whose per-locus quartet score, on the species `insert i C`, is the
largest among the placements. -/
theorem section2_place (hP1 : Proposition1 S) (hT3 : Theorem3 S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)}
    {C : Finset S} {R : Finset (Finset S)} (hR : IsBinaryClusterTree 𝒞 C R) {i : S}
    (hi : i ∉ C) :
    placeBest (plWeight 𝒢) R C i ∈ placements R i ∧
      ∀ P ∈ placements R i, perLocusScoreTotalOn (insert i C) 𝒢 P ≤
        perLocusScoreTotalOn (insert i C) 𝒢 (placeBest (plWeight 𝒢) R C i) := by
  obtain ⟨hmem, hle⟩ := hT3 (plWeight 𝒢) 𝒞 C R i hR hi
  exact ⟨hmem, fun P hP => (perLocusScoreTotalOn_le_iff hP1 h𝒢 _ _ _).2 (hle P hP)⟩

/-- **The nearest-neighbor interchanges improve the per-locus score** (`sec2:nni`; Zhang, Mirarab
2022, Section 2, step (ii), and Supplementary Material, default greedy tree search, step 4: "perform
NNI moves to improve the A-Pro objective score and stop when no improvement is possible or reaching
m = O(√n) successful NNI moves. We examine NNIs of all previously unexplored branches in post-order
and stop once we find a NNI move that improves the A-Pro objective score (i.e., a successful
move)."), given Proposition 1 of Zhang et al. 2020: from a binary tree `T`, for a scan of the
interchanges and a budget of `b` moves, the interchanges make at most `b` moves; each is the first
successful move of the scan, to a neighboring tree of strictly larger per-locus quartet score, the
trees before it in the scan having no larger score than the current tree; they end on a binary
tree; and if they stop before the budget is spent, no neighbor of the last tree has a larger
score. -/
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
  obtain ⟨hhead, hlast, hlen, hchain, hbin, hopt⟩ := nniPath_spec hscan f b hT
  refine ⟨hhead, hlast, hlen, hchain.imp fun T₁ T₂ h => ?_, hbin, fun hl T' hT' =>
    (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hopt hl T' hT')⟩
  obtain ⟨hmem, -, hfirst⟩ := h
  obtain ⟨l₁, l₂, hl, hlt, hle⟩ := firstImproving_eq_some_iff.1 hfirst
  exact ⟨hmem, l₁, l₂, hl, (perLocusScoreTotal_lt_iff hP1 h𝒢 _ _).2 hlt,
    fun T' hT' => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hle T' hT')⟩

/-- **The final tree** (`sec2:dp`; Zhang, Mirarab 2022, Section 2, steps (iii) and (iv)), given
Proposition 1 of Zhang et al. 2020, Theorem 3 of wASTRAL and the correctness of its final dynamic
program: for tagged gene trees, a scan of the interchanges and `r ≥ 1` rounds on orders of all the
species, the output of ASTRAL-Pro 2 is a binary tree, each of its internal nodes is an internal node
of one of the `r` greedy trees, its per-locus quartet score is the largest among the binary trees
with that property, and so at least that of each greedy tree. -/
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
  obtain ⟨hbin, hnodes, hopt, hgreedy⟩ :=
    astralPro2_spec hT3 hDP hscan (plWeight 𝒢) x₀ b hr hnd hall
  exact ⟨hbin, hnodes, fun T' hT' hN => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hopt T' hT' hN),
    fun j => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hgreedy j)⟩

/-- **The final step for greedy trees from any strategy** (`sec2:dac`; Zhang, Mirarab 2022,
Section 2, steps (i) and (iv): "Use a divide-and-conquer strategy for n ≥ 100"), given Proposition 1
of Zhang et al. 2020 and the correctness of wASTRAL's final dynamic program: for tagged gene trees
and any `r ≥ 1` binary greedy trees, however they were built (by the placements of step (i) or by
its divide-and-conquer variant), the final tree is a binary tree whose internal nodes are internal
nodes of the greedy trees, of largest per-locus score among such trees, hence at least that of each
greedy tree. -/
theorem section2_final (hP1 : Proposition1 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {r : ℕ} (hr : 0 < r)
    {T : Fin r → Finset (Finset S)} (hT : ∀ j, IsBinaryTree (T j)) :
    IsBinaryTree (finalTree (plWeight 𝒢) x₀ T) ∧ NodesIn T (finalTree (plWeight 𝒢) x₀ T) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T) := by
  obtain ⟨hbin, hnodes, hopt⟩ := hDP (plWeight 𝒢) x₀ r T hr hT
  exact ⟨hbin, hnodes, fun T' hT' hN => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hopt T' hT' hN),
    fun j => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hopt (T j) (hT j) fun _ hP => ⟨j, hP⟩)⟩

/-- **The dynamic number of rounds** (`feat:dynamic-r`; Zhang, Mirarab 2022, Section 2,
feature (ii): "(a) start with four rounds and perform the DP algorithm to get an optimal score;
(b) run another four rounds and perform DP using bipartitions from all previous rounds; (c) repeat
step (b) until no improvement to the optimal score is obtained or step (b) has been repeated five
times"), given Proposition 1 of Zhang et al. 2020 and the correctness of wASTRAL's final dynamic
program: for tagged gene trees and a sequence `G` of binary greedy trees (those of the rounds,
`greedyRound (plWeight 𝒢) scan b (orders j)`, or built in any other way), the heuristic settles on
a number of rounds from `8` to `24`; its output is a binary tree whose per-locus score is at least
that of the output with any smaller number of rounds and that of each greedy tree it uses; every
repetition of step (b) before the last improved the score; and if it stops before `24` rounds, the
last four rounds did not improve the score. -/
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
  obtain ⟨h8, h24, hbin, hmono, hgreedy, hrep, hstop⟩ :=
    astralPro2Dynamic_spec hDP (plWeight 𝒢) x₀ hG
  exact ⟨h8, h24, hbin, fun r hr hle => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hmono r hr hle),
    fun j hj => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hgreedy j hj),
    fun m hm hm' => (perLocusScoreTotal_lt_iff hP1 h𝒢 _ _).2 (hrep m hm hm'),
    fun h => (perLocusScoreTotal_eq_iff hP1 h𝒢 _ _).2 (hstop h)⟩

/-- **The number of rounds of the Supplementary Material** (`feat:dynamic-r`; Zhang, Mirarab 2022,
Supplementary Material, the overall optimization algorithm: "2. perform the default DP tree search
procedure [...] again (i.e., with an additional r round) to get an updated tree with an enlarged set
of tripartitions that also includes tripartitions from all previous rounds; 3. repeat step 2 until
the updated tree does not change compared to the previous tree or step 2 is repeated 5 times"),
given Proposition 1 of Zhang et al. 2020 and the correctness of wASTRAL's final dynamic program: for
tagged gene trees and a sequence `G` of binary greedy trees, with `r = 4` rounds at each step, the
rule settles on a number of rounds from `8` to `24`; its output is a binary tree whose per-locus
score is at least that of the output with any smaller number of rounds and that of each greedy tree
it uses; every repetition of step 2 before the last changed the tree; if it stops before `24`
rounds, its output is the tree of four rounds earlier; and the rule of the main text on the score
(`section2_dynamic`) settles on no more rounds. -/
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
  obtain ⟨h8, h24, hbin, hmono, hgreedy, hrep, hstop⟩ :=
    astralPro2DynamicTree_spec hDP (plWeight 𝒢) x₀ hG
  exact ⟨h8, h24, hbin, fun r hr hle => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hmono r hr hle),
    fun j hj => (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (hgreedy j hj), hrep, hstop,
    dynamicRounds_le_dynamicRoundsTree (quartetSupport (plWeight 𝒢)) t⟩

/-- **Adding taxa onto a backbone tree** (`feat:backbone`; Zhang, Mirarab 2022, Section 2,
feature (iii): "natively supports taking a backbone tree as input and efficiently adding taxa onto
it"), given Theorem 3 of wASTRAL: placing species onto a binary backbone tree `R₀` on the species
`C₀`, each at the place the placement step returns, gives a binary tree on all of them whose
restriction to `C₀` is the backbone, and reads the weights of at most `4 n²` tripartitions per
species added, for `n` species, however many gene trees there are. -/
theorem section2_backbone (hT3 : Theorem3 S) (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {C₀ : Finset S} {R₀ : Finset (Finset S)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List S}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    IsBinaryClusterTree univ (C₀ ∪ l.toFinset) (greedyFrom w (C₀, R₀) l).2 ∧
      restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ ∧
      (greedyQueries w (C₀, R₀) l).card ≤ l.length * (4 * Fintype.card S ^ 2) :=
  ⟨(AstralPro2.IsBinaryClusterTree.greedyFrom hT3 w hR₀ hl hdisj).2,
    restrict_greedyFrom hT3 w hR₀ hl hdisj, card_greedyQueries_le hT3 w l hR₀ hl hdisj⟩

omit [Fintype S] in
/-- **Polytomies** (`feat:polytomy`; Zhang, Mirarab 2022, Section 2, feature (iv)): a gene tree with
polytomies, resolved into any binary tree whose new nodes and polytomies are tagged as
duplications, has the same per-locus quartet score for every tree, whatever the resolution. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T :=
  perLocusScore_resolveTags hG hH₁ hH₂ hsub₁ hsub₂ T

end AstralPro2
