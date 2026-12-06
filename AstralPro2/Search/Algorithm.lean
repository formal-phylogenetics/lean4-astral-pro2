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
    IsBinaryTree (greedyRound w b order) := by
  sorry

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
  sorry

/-- **More rounds do not lower the optimal score**: with the orders of a sequence of rounds, the
output with the first `r` rounds scores at most as well as the output with the first `r'`, for
`1 ≤ r ≤ r'`. -/
theorem astralPro2_mono (hT3 : Theorem3 X) (hDP : DynamicProgram X) (w : QuartetTree X → ℝ)
    (x₀ : X) (b : ℕ) {orders : ℕ → List X}
    (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) {r r' : ℕ} (hr : 0 < r)
    (hrr' : r ≤ r') :
    quartetSupport w (astralPro2 w x₀ b fun j : Fin r => orders j) ≤
      quartetSupport w (astralPro2 w x₀ b fun j : Fin r' => orders j) := by
  sorry

/-- The number of repetitions of step (b) in the dynamic heuristic: the first `m` from `1` to `5`
with no improvement, `v (4 + 4 m) ≤ v (4 m)`, or `5` if each of them improves. -/
def dynamicRepeats (v : ℕ → ℝ) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (v (4 + 4 * m) ≤ v (4 * m))).getD 5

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
  sorry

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
  sorry

end AstralPro2
