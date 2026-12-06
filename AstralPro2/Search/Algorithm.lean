module

public import AstralPro2.Search.Greedy
public import AstralPro2.Search.NNI

/-!
# The algorithm of ASTRAL-Pro 2

Zhang, Mirarab 2022, Section 2: "(i) starting from an empty tree, add species one-by-one with a
random order at a place maximizing the per-locus quartet score. [...] (ii) On the full tree,
perform up to `O(√n)` NNI moves to improve its score. (iii) Repeat steps i and ii for r rounds to
build the search space. (iv) Obtain the final tree using a dynamic programming (DP) step with the
constraint that each internal node of the output tree is in at least one of the r greedy trees."
And, among the new features: "(ii) Dynamically adjusted search space: By default, we set r [...]
using a dynamic heuristic: (a) start with four rounds and perform the DP algorithm to get an optimal
score; (b) run another four rounds and perform DP using bipartitions from all previous rounds;
(c) repeat step (b) until no improvement to the optimal score is obtained or step (b) has been
repeated five times."

The random orders of the rounds are a parameter: `orders j` is the order of round `j`, a list of
all the species without repetition. The budget of NNI moves, `O(√n)` in the paper, is a parameter
`b`. The weights are any `w : QuartetTree X → ℝ`; for the per-locus quartet score they are
`plWeight 𝒢` (`AstralPro2.Score.Weights`). The divide-and-conquer variant for `n ≥ 100` is not
modelled.

The final step is wASTRAL's dynamic program over the nodes of the greedy trees
(`External.ZhangMirarab2022.finalTree`). Theorem 3 of wASTRAL and the correctness of that dynamic
program are named hypotheses of the statements that use them.

* `greedyRound`: steps (i) and (ii), one greedy tree.
* `astralPro2`: the algorithm with `r` rounds: the final step over the `r` greedy trees.
* `dynamicRepeats`, `dynamicRounds`: the dynamic choice of `r`, for a function `v` giving the
  optimal score with `r` rounds.
* `astralPro2_spec`, `astralPro2_mono`, `dynamicRounds_spec`: their properties.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One round of the greedy search, steps (i) and (ii): the greedy tree built by placing the species
in the order `order`, then improved by at most `b` nearest-neighbor interchanges. -/
def greedyRound (w : QuartetTree X → ℝ) (b : ℕ) (order : List X) : Finset (Finset X) :=
  nniPhase (quartetSupport w) b (unroot (greedyTree w order))

/-- ASTRAL-Pro 2 with `r` rounds, steps (iii) and (iv): the final step over the greedy trees of the
rounds, with the orders `orders j`, the budget `b` of NNI moves, and the dynamic program rooted at
the species `x₀`. -/
def astralPro2 (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ} (orders : Fin r → List X) :
    Finset (Finset X) :=
  finalTree w x₀ fun j => greedyRound w b (orders j)

/-- A greedy round on an order of all the species gives a binary tree. -/
theorem isBinaryTree_greedyRound [Nonempty X] (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    (b : ℕ) {order : List X} (hnd : order.Nodup) (hall : ∀ x, x ∈ order) :
    IsBinaryTree (greedyRound w b order) :=
  (nniPath_spec _ b (isBinaryClusterTree_greedyTree hT3 w hnd hall).isBinaryTree_unroot).2.2.2.2.1

/-- **ASTRAL-Pro 2 with `r` rounds** (Zhang, Mirarab 2022, Section 2, steps (i) to (iv)), given
Theorem 3 of wASTRAL and the correctness of its final dynamic program, for `r ≥ 1` rounds on orders
of all the species: the output is a binary tree, each of its internal
nodes is an internal node of a greedy tree, its weighted quartet score is the largest among the
binary trees with that property, and so at least that of each greedy tree. -/
theorem astralPro2_spec (hT3 : Theorem3 X) (hDP : DynamicProgram X) (w : QuartetTree X → ℝ)
    (x₀ : X) (b : ℕ) {r : ℕ} (hr : 0 < r)
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    IsBinaryTree (astralPro2 w x₀ b orders) ∧
      NodesIn (fun j => greedyRound w b (orders j)) (astralPro2 w x₀ b orders) ∧
      (∀ T, IsBinaryTree T → NodesIn (fun j => greedyRound w b (orders j)) T →
        quartetSupport w T ≤ quartetSupport w (astralPro2 w x₀ b orders)) ∧
      ∀ j, quartetSupport w (greedyRound w b (orders j)) ≤
        quartetSupport w (astralPro2 w x₀ b orders) := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨h1, h2, h3⟩ := hDP w x₀ r (fun j => greedyRound w b (orders j)) hr
    fun j => isBinaryTree_greedyRound hT3 w b (hnd j) (hall j)
  exact ⟨h1, h2, h3, fun j => h3 _ (isBinaryTree_greedyRound hT3 w b (hnd j) (hall j))
    fun _ hP => ⟨j, hP⟩⟩

/-- **More rounds do not lower the optimal score**: with the orders of a sequence of rounds, the
output with the first `r` rounds scores at most as well as the output with the first `r'`, for
`1 ≤ r ≤ r'`. -/
theorem astralPro2_mono (hT3 : Theorem3 X) (hDP : DynamicProgram X) (w : QuartetTree X → ℝ)
    (x₀ : X) (b : ℕ) {orders : ℕ → List X}
    (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) {r r' : ℕ} (hr : 0 < r)
    (hrr' : r ≤ r') :
    quartetSupport w (astralPro2 w x₀ b fun j : Fin r => orders j) ≤
      quartetSupport w (astralPro2 w x₀ b fun j : Fin r' => orders j) := by
  obtain ⟨h1, h2, -⟩ := astralPro2_spec hT3 hDP w x₀ b hr (orders := fun j : Fin r => orders j)
    (fun j => hnd j) fun j => hall j
  refine (astralPro2_spec hT3 hDP w x₀ b (hr.trans_le hrr') (orders := fun j : Fin r' => orders j)
    (fun j => hnd j) fun j => hall j).2.2.1 _ h1 fun P hP => ?_
  obtain ⟨j, hj⟩ := h2 P hP
  exact ⟨⟨j, j.2.trans_le hrr'⟩, hj⟩

/-- The number of repetitions of step (b) in the dynamic heuristic: the first `m` from `1` to `5`
with no improvement, `v (4 + 4 m) ≤ v (4 m)`, or `5` if each of them improves. -/
def dynamicRepeats (v : ℕ → ℝ) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (v (4 + 4 * m) ≤ v (4 * m))).getD 5

/-- The number of repetitions of step (b) is from `1` to `5`; every repetition before the last
improved the optimal score; and if there are fewer than `5`, the last one did not improve it. -/
theorem dynamicRepeats_spec (v : ℕ → ℝ) :
    1 ≤ dynamicRepeats v ∧ dynamicRepeats v ≤ 5 ∧
      (∀ m, 1 ≤ m → m < dynamicRepeats v → v (4 * m) < v (4 + 4 * m)) ∧
      (dynamicRepeats v < 5 → v (4 + 4 * dynamicRepeats v) ≤ v (4 * dynamicRepeats v)) := by
  have h : (List.range 5).map (· + 1) = [1, 2, 3, 4, 5] := by decide
  unfold dynamicRepeats
  rw [h]
  simp only [List.find?_cons, List.find?_nil]
  by_cases h1 : v (4 + 4 * 1) ≤ v (4 * 1)
  · simp only [decide_eq_true h1, Option.getD_some]
    exact ⟨le_rfl, by norm_num, fun m hm hm' => by omega, fun _ => h1⟩
  simp only [decide_eq_false h1]
  by_cases h2 : v (4 + 4 * 2) ≤ v (4 * 2)
  · simp only [decide_eq_true h2, Option.getD_some]
    refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h2⟩
    obtain rfl : m = 1 := by omega
    exact lt_of_not_ge h1
  simp only [decide_eq_false h2]
  by_cases h3 : v (4 + 4 * 3) ≤ v (4 * 3)
  · simp only [decide_eq_true h3, Option.getD_some]
    refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h3⟩
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact lt_of_not_ge h1
    · exact lt_of_not_ge h2
  simp only [decide_eq_false h3]
  by_cases h4 : v (4 + 4 * 4) ≤ v (4 * 4)
  · simp only [decide_eq_true h4, Option.getD_some]
    refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h4⟩
    obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    · exact lt_of_not_ge h1
    · exact lt_of_not_ge h2
    · exact lt_of_not_ge h3
  simp only [decide_eq_false h4]
  have key : ∀ m, 1 ≤ m → m < 5 → v (4 * m) < v (4 + 4 * m) := by
    intro m hm hm'
    obtain rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    · exact lt_of_not_ge h1
    · exact lt_of_not_ge h2
    · exact lt_of_not_ge h3
    · exact lt_of_not_ge h4
  by_cases h5 : v (4 + 4 * 5) ≤ v (4 * 5)
  · simp only [decide_eq_true h5, Option.getD_some]
    exact ⟨by norm_num, le_rfl, key, fun h => absurd h (lt_irrefl 5)⟩
  · simp only [decide_eq_false h5, Option.getD_none]
    exact ⟨by norm_num, le_rfl, key, fun h => absurd h (lt_irrefl 5)⟩

/-- The number of rounds that the dynamic heuristic settles on: four, and four more for each
repetition of step (b). -/
def dynamicRounds (v : ℕ → ℝ) : ℕ := 4 + 4 * dynamicRepeats v

/-- **The dynamic heuristic** (Zhang, Mirarab 2022, Section 2, feature (ii)): it settles on a number
of rounds from `8` to `24`, a multiple of `4`; every repetition of step (b) before the last improved
the optimal score; and if it stops before the fifth repetition, the last one did not improve it. -/
theorem dynamicRounds_spec (v : ℕ → ℝ) :
    8 ≤ dynamicRounds v ∧ dynamicRounds v ≤ 24 ∧ 4 ∣ dynamicRounds v ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRounds v → v (4 * m) < v (4 + 4 * m)) ∧
      (dynamicRounds v < 24 → v (dynamicRounds v) ≤ v (dynamicRounds v - 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dynamicRepeats_spec v
  unfold dynamicRounds
  refine ⟨by omega, by omega, ⟨1 + dynamicRepeats v, by ring⟩, fun m hm hm' => h3 m hm (by omega),
    fun h => ?_⟩
  rw [show 4 + 4 * dynamicRepeats v - 4 = 4 * dynamicRepeats v by omega]
  exact h4 (by omega)

/-- ASTRAL-Pro 2 with the dynamic heuristic for `r`: the optimal score with `r` rounds is that of
the output with the first `r` orders, and the heuristic settles on `dynamicRounds` of it. -/
def astralPro2Dynamic (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) (orders : ℕ → List X) :
    Finset (Finset X) :=
  astralPro2 w x₀ b fun j : Fin (dynamicRounds fun r =>
    quartetSupport w (astralPro2 w x₀ b fun j : Fin r => orders j)) => orders j

/-- **ASTRAL-Pro 2 with the dynamic heuristic**: it uses from `8` to `24` rounds; its output scores
at least as well as the output with any smaller number of rounds and as each greedy tree it uses;
and if it stops before `24` rounds, the last four rounds did not improve the score. -/
theorem astralPro2Dynamic_spec (hT3 : Theorem3 X) (hDP : DynamicProgram X)
    (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {orders : ℕ → List X}
    (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    let v := fun r => quartetSupport w (astralPro2 w x₀ b fun j : Fin r => orders j)
    8 ≤ dynamicRounds v ∧ dynamicRounds v ≤ 24 ∧
      IsBinaryTree (astralPro2Dynamic w x₀ b orders) ∧
      (∀ r, 0 < r → r ≤ dynamicRounds v →
        v r ≤ quartetSupport w (astralPro2Dynamic w x₀ b orders)) ∧
      (∀ j < dynamicRounds v, quartetSupport w (greedyRound w b (orders j)) ≤
        quartetSupport w (astralPro2Dynamic w x₀ b orders)) ∧
      (dynamicRounds v < 24 →
        quartetSupport w (astralPro2Dynamic w x₀ b orders) = v (dynamicRounds v - 4)) := by
  intro v
  obtain ⟨h8, h24, -, -, hstop⟩ := dynamicRounds_spec v
  have hpos : 0 < dynamicRounds v := by omega
  obtain ⟨hbin, -, -, hgreedy⟩ := astralPro2_spec hT3 hDP w x₀ b hpos
    (orders := fun j : Fin (dynamicRounds v) => orders j) (fun j => hnd j) fun j => hall j
  have hmono : ∀ r, 0 < r → r ≤ dynamicRounds v → v r ≤ v (dynamicRounds v) :=
    fun r hr hrn => astralPro2_mono hT3 hDP w x₀ b hnd hall hr hrn
  refine ⟨h8, h24, hbin, hmono, fun j hj => hgreedy ⟨j, hj⟩, fun h => ?_⟩
  exact le_antisymm (hstop h) (hmono _ (by omega) (Nat.sub_le _ _))

end AstralPro2
