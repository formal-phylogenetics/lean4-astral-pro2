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

The Supplementary Material, in its overall optimization algorithm, stops the repetitions by the
tree instead of the score: "3. repeat step 2 until the updated tree does not change compared to the
previous tree or step 2 is repeated 5 times". The rule on the score is `dynamicRounds`, the rule on
the tree `dynamicRoundsTree`, and the first stops no later than the second
(`dynamicRepeats_le_dynamicRepeatsTree`).

The random orders of the rounds are a parameter: `orders j` is the order of round `j`, a list of
all the species without repetition. The budget of NNI moves, `O(√n)` in the paper, is a parameter
`b`, and so is the order in which the interchanges are examined, a scan `scan` (`IsNNIScan`). The
weights are any `w : QuartetTree X → ℝ`; for the per-locus quartet score they are `plWeight 𝒢`
(`AstralPro2.Score.Weights`). The final step and the dynamic number of rounds are stated for greedy
trees built in any way (`finalOf`), so that they cover the two-step greedy trees of the
Supplementary Material (`AstralPro2.Search.TwoStep`) as well as `greedyRound`.

"Step (b) has been repeated five times", and the Supplementary Material's "step 2 is repeated 5
times", are read as at most five runs of that step, so that the heuristic uses `8` to `24` rounds;
read as five repetitions after a first run, they would allow `28`.

The final step is wASTRAL's dynamic program over the nodes of the greedy trees
(`External.ZhangMirarab2022.finalTree`). Theorem 3 of wASTRAL and the correctness of that dynamic
program are named hypotheses of the statements that use them.

* `greedyRound`: steps (i) and (ii), one greedy tree.
* `astralPro2`: the algorithm with `r` rounds: the final step over the `r` greedy trees.
* `finalOf G r`: the final step over the first `r` trees of a sequence `G` of greedy trees.
* `dynamicRepeats`, `dynamicRounds`: the dynamic choice of `r` of the main text, for a function `v`
  giving the optimal score with `r` rounds; `dynamicRepeatsTree`, `dynamicRoundsTree`: that of the
  Supplementary Material, for a function `t` giving the output tree with `r` rounds.
* `astralPro2Dynamic`, `astralPro2DynamicTree`: the final step with the dynamic number of rounds,
  by either rule.
* `astralPro2_spec`, `finalOf_mono`, `dynamicRounds_spec`, `dynamicRoundsTree_spec`,
  `astralPro2Dynamic_spec`, `astralPro2DynamicTree_spec`: their properties.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One round of the greedy search, steps (i) and (ii): the greedy tree built by placing the species
in the order `order`, then improved by at most `b` nearest-neighbor interchanges, examined in the
order of the scan `scan`. -/
def greedyRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (b : ℕ) (order : List X) : Finset (Finset X) :=
  nniPhase (quartetSupport w) scan b (unroot (greedyTree w order))

/-- ASTRAL-Pro 2 with `r` rounds, steps (iii) and (iv): the final step over the greedy trees of the
rounds, with the orders `orders j`, the scan `scan` and the budget `b` of NNI moves, and the dynamic
program rooted at the species `x₀`. -/
def astralPro2 (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) {r : ℕ}
    (orders : Fin r → List X) : Finset (Finset X) :=
  finalTree w x₀ fun j => greedyRound w scan b (orders j)

/-- A greedy round on an order of all the species gives a binary tree. -/
theorem isBinaryTree_greedyRound [Nonempty X] (hT3 : Theorem3 X)
    {scan : Finset (Finset X) → List (Finset (Finset X))} (hscan : IsNNIScan scan)
    (w : QuartetTree X → ℝ) (b : ℕ) {order : List X} (hnd : order.Nodup) (hall : ∀ x, x ∈ order) :
    IsBinaryTree (greedyRound w scan b order) :=
  (nniPath_spec hscan _ b
    (isBinaryClusterTree_greedyTree hT3 w hnd hall).isBinaryTree_unroot).2.2.2.2.1

/-- **ASTRAL-Pro 2 with `r` rounds** (Zhang, Mirarab 2022, Section 2, steps (i) to (iv)), given
Theorem 3 of wASTRAL and the correctness of its final dynamic program, for a scan of the
interchanges and `r ≥ 1` rounds on orders of all the species: the output is a binary tree, each of
its internal nodes is an internal node of a greedy tree, its weighted quartet score is the largest
among the binary trees with that property, and so at least that of each greedy tree. -/
theorem astralPro2_spec (hT3 : Theorem3 X) (hDP : DynamicProgram X)
    {scan : Finset (Finset X) → List (Finset (Finset X))} (hscan : IsNNIScan scan)
    (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ} (hr : 0 < r)
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    IsBinaryTree (astralPro2 w x₀ scan b orders) ∧
      NodesIn (fun j => greedyRound w scan b (orders j)) (astralPro2 w x₀ scan b orders) ∧
      (∀ T, IsBinaryTree T → NodesIn (fun j => greedyRound w scan b (orders j)) T →
        quartetSupport w T ≤ quartetSupport w (astralPro2 w x₀ scan b orders)) ∧
      ∀ j, quartetSupport w (greedyRound w scan b (orders j)) ≤
        quartetSupport w (astralPro2 w x₀ scan b orders) := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨h1, h2, h3⟩ := hDP w x₀ r (fun j => greedyRound w scan b (orders j)) hr
    fun j => isBinaryTree_greedyRound hT3 hscan w b (hnd j) (hall j)
  exact ⟨h1, h2, h3, fun j => h3 _ (isBinaryTree_greedyRound hT3 hscan w b (hnd j) (hall j))
    fun _ hP => ⟨j, hP⟩⟩

/-! ### The final step over the first trees of a sequence -/

/-- The output of the final step over the first `r` trees of the sequence `G` of greedy trees, with
the dynamic program rooted at the species `x₀`. -/
def finalOf (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) (r : ℕ) :
    Finset (Finset X) :=
  finalTree w x₀ fun j : Fin r => G j

/-- The output with the rounds `orders j`, `j < r`, is the final step over the first `r` greedy
trees of the rounds. -/
theorem astralPro2_eq_finalOf (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (orders : ℕ → List X) (r : ℕ) :
    (astralPro2 w x₀ scan b fun j : Fin r => orders j) =
      finalOf w x₀ (fun j => greedyRound w scan b (orders j)) r :=
  rfl

/-- The final step over the first `r ≥ 1` trees of a sequence of binary trees, given the correctness
of wASTRAL's final dynamic program: a binary tree, each of whose internal nodes is an internal node
of one of these trees, of largest weighted quartet score among such binary trees, and so at least
that of each of these trees. -/
theorem finalOf_spec (hDP : DynamicProgram X) (w : QuartetTree X → ℝ) (x₀ : X)
    {G : ℕ → Finset (Finset X)} (hG : ∀ j, IsBinaryTree (G j)) {r : ℕ} (hr : 0 < r) :
    IsBinaryTree (finalOf w x₀ G r) ∧ NodesIn (fun j : Fin r => G j) (finalOf w x₀ G r) ∧
      (∀ T, IsBinaryTree T → NodesIn (fun j : Fin r => G j) T →
        quartetSupport w T ≤ quartetSupport w (finalOf w x₀ G r)) ∧
      ∀ j < r, quartetSupport w (G j) ≤ quartetSupport w (finalOf w x₀ G r) := by
  obtain ⟨h1, h2, h3⟩ := hDP w x₀ r (fun j : Fin r => G j) hr fun j => hG j
  exact ⟨h1, h2, h3, fun j hj => h3 _ (hG j) fun _ hP => ⟨⟨j, hj⟩, hP⟩⟩

/-- **More rounds do not lower the optimal score**: for a sequence of binary greedy trees, the
output over the first `r` of them scores at most as well as the output over the first `r'`, for
`1 ≤ r ≤ r'`. -/
theorem finalOf_mono (hDP : DynamicProgram X) (w : QuartetTree X → ℝ) (x₀ : X)
    {G : ℕ → Finset (Finset X)} (hG : ∀ j, IsBinaryTree (G j)) {r r' : ℕ} (hr : 0 < r)
    (hrr' : r ≤ r') :
    quartetSupport w (finalOf w x₀ G r) ≤ quartetSupport w (finalOf w x₀ G r') := by
  obtain ⟨h1, h2, -⟩ := finalOf_spec hDP w x₀ hG hr
  refine (finalOf_spec hDP w x₀ hG (hr.trans_le hrr')).2.2.1 _ h1 fun P hP => ?_
  obtain ⟨j, hj⟩ := h2 P hP
  exact ⟨⟨j, j.2.trans_le hrr'⟩, hj⟩

/-! ### The dynamic number of rounds -/

/-- The first `m` from `1` to `5` at which `p m` holds, or `5` if there is none: it is from `1` to
`5`, `p` fails before it, and `p` holds at it when it is less than `5`. -/
private theorem firstOfFive_spec (p : ℕ → Bool) :
    1 ≤ (((List.range 5).map (· + 1)).find? p).getD 5 ∧
      (((List.range 5).map (· + 1)).find? p).getD 5 ≤ 5 ∧
      (∀ m, 1 ≤ m → m < (((List.range 5).map (· + 1)).find? p).getD 5 → p m = false) ∧
      ((((List.range 5).map (· + 1)).find? p).getD 5 < 5 →
        p ((((List.range 5).map (· + 1)).find? p).getD 5) = true) := by
  have h : (List.range 5).map (· + 1) = [1, 2, 3, 4, 5] := by decide
  rw [h]
  cases h1 : p 1
  · cases h2 : p 2
    · cases h3 : p 3
      · cases h4 : p 4
        · rw [show (List.find? p [1, 2, 3, 4, 5]).getD 5 = 5 by
            cases h5 : p 5 <;> simp [h1, h2, h3, h4, h5]]
          refine ⟨by norm_num, le_rfl, fun m hm hm' => ?_, fun h => absurd h (lt_irrefl 5)⟩
          obtain rfl | rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
          all_goals assumption
        · rw [show (List.find? p [1, 2, 3, 4, 5]).getD 5 = 4 by simp [h1, h2, h3, h4]]
          refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h4⟩
          obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
          all_goals assumption
      · rw [show (List.find? p [1, 2, 3, 4, 5]).getD 5 = 3 by simp [h1, h2, h3]]
        refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h3⟩
        obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
        all_goals assumption
    · rw [show (List.find? p [1, 2, 3, 4, 5]).getD 5 = 2 by simp [h1, h2]]
      refine ⟨by norm_num, by norm_num, fun m hm hm' => ?_, fun _ => h2⟩
      obtain rfl : m = 1 := by omega
      exact h1
  · rw [show (List.find? p [1, 2, 3, 4, 5]).getD 5 = 1 by simp [h1]]
    exact ⟨le_rfl, by norm_num, fun m hm hm' => absurd hm' (not_lt.2 hm), fun _ => h1⟩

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
  obtain ⟨h1, h2, h3, h4⟩ := firstOfFive_spec fun m => decide (v (4 + 4 * m) ≤ v (4 * m))
  exact ⟨h1, h2, fun m hm hm' => lt_of_not_ge (of_decide_eq_false (h3 m hm hm')),
    fun h => of_decide_eq_true (h4 h)⟩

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

/-- The number of repetitions of step 2 in the overall algorithm of the Supplementary Material, for
the output `t r` with `r` rounds: the first `m` from `1` to `5` at which the updated tree does not
change, `t (4 + 4 m) = t (4 m)`, or `5` if it changes at each of them. -/
def dynamicRepeatsTree (t : ℕ → Finset (Finset X)) : ℕ :=
  (((List.range 5).map (· + 1)).find? fun m => decide (t (4 + 4 * m) = t (4 * m))).getD 5

omit [Fintype X] in
/-- The number of repetitions of step 2 is from `1` to `5`; every repetition before the last changed
the tree; and if there are fewer than `5`, the last one did not change it. -/
theorem dynamicRepeatsTree_spec (t : ℕ → Finset (Finset X)) :
    1 ≤ dynamicRepeatsTree t ∧ dynamicRepeatsTree t ≤ 5 ∧
      (∀ m, 1 ≤ m → m < dynamicRepeatsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRepeatsTree t < 5 →
        t (4 + 4 * dynamicRepeatsTree t) = t (4 * dynamicRepeatsTree t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := firstOfFive_spec fun m => decide (t (4 + 4 * m) = t (4 * m))
  exact ⟨h1, h2, fun m hm hm' => of_decide_eq_false (h3 m hm hm'),
    fun h => of_decide_eq_true (h4 h)⟩

/-- The number of rounds that the rule of the Supplementary Material settles on: four, and four
more for each repetition of step 2. -/
def dynamicRoundsTree (t : ℕ → Finset (Finset X)) : ℕ := 4 + 4 * dynamicRepeatsTree t

omit [Fintype X] in
/-- **The dynamic number of rounds of the Supplementary Material** (overall optimization algorithm,
step 3): it settles on a number of rounds from `8` to `24`, a multiple of `4`; every repetition of
step 2 before the last changed the tree; and if it stops before the fifth repetition, the last one
did not change it. -/
theorem dynamicRoundsTree_spec (t : ℕ → Finset (Finset X)) :
    8 ≤ dynamicRoundsTree t ∧ dynamicRoundsTree t ≤ 24 ∧ 4 ∣ dynamicRoundsTree t ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRoundsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRoundsTree t < 24 → t (dynamicRoundsTree t) = t (dynamicRoundsTree t - 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dynamicRepeatsTree_spec t
  unfold dynamicRoundsTree
  refine ⟨by omega, by omega, ⟨1 + dynamicRepeatsTree t, by ring⟩,
    fun m hm hm' => h3 m hm (by omega), fun h => ?_⟩
  rw [show 4 + 4 * dynamicRepeatsTree t - 4 = 4 * dynamicRepeatsTree t by omega]
  exact h4 (by omega)

omit [Fintype X] in
/-- **The rule on the score stops no later than the rule on the tree**: for any score `f` of the
output trees `t r`, a repetition that does not change the tree does not improve the score. -/
theorem dynamicRepeats_le_dynamicRepeatsTree (f : Finset (Finset X) → ℝ)
    (t : ℕ → Finset (Finset X)) : dynamicRepeats (f ∘ t) ≤ dynamicRepeatsTree t := by
  obtain ⟨-, h2, h3, -⟩ := dynamicRepeats_spec (f ∘ t)
  obtain ⟨h1', -, -, h4'⟩ := dynamicRepeatsTree_spec t
  by_contra hlt
  push Not at hlt
  have heq := h4' (by omega)
  have := h3 _ h1' hlt
  simp only [Function.comp_apply, heq, lt_irrefl] at this

omit [Fintype X] in
/-- The dynamic number of rounds of the main text settles on no more rounds than that of the
Supplementary Material. -/
theorem dynamicRounds_le_dynamicRoundsTree (f : Finset (Finset X) → ℝ)
    (t : ℕ → Finset (Finset X)) : dynamicRounds (f ∘ t) ≤ dynamicRoundsTree t := by
  have := dynamicRepeats_le_dynamicRepeatsTree f t
  unfold dynamicRounds dynamicRoundsTree
  omega

/-! ### The algorithm with the dynamic number of rounds -/

/-- ASTRAL-Pro 2 with the dynamic heuristic of the main text for the number of rounds, over the
sequence `G` of greedy trees: the optimal score with `r` rounds is that of the output over the
first `r` greedy trees, and the heuristic settles on `dynamicRounds` of them. The default search
has the greedy trees `G j = greedyRound w scan b (orders j)`. -/
def astralPro2Dynamic (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    Finset (Finset X) :=
  finalOf w x₀ G (dynamicRounds fun r => quartetSupport w (finalOf w x₀ G r))

/-- ASTRAL-Pro 2 with the rule of the Supplementary Material for the number of rounds, over the
sequence `G` of greedy trees: the output tree with `r` rounds is the output over the first `r`
greedy trees, and the rule settles on `dynamicRoundsTree` of them. -/
def astralPro2DynamicTree (w : QuartetTree X → ℝ) (x₀ : X) (G : ℕ → Finset (Finset X)) :
    Finset (Finset X) :=
  finalOf w x₀ G (dynamicRoundsTree (finalOf w x₀ G))

/-- **ASTRAL-Pro 2 with the dynamic heuristic**, given the correctness of wASTRAL's final dynamic
program, for a sequence of binary greedy trees: it uses from `8` to `24` rounds; its output is a
binary tree that scores at least as well as the output with any smaller number of rounds and as
each greedy tree it uses; every repetition before the last improved the score; and if it stops
before `24` rounds, the last four rounds did not improve the score. -/
theorem astralPro2Dynamic_spec (hDP : DynamicProgram X) (w : QuartetTree X → ℝ) (x₀ : X)
    {G : ℕ → Finset (Finset X)} (hG : ∀ j, IsBinaryTree (G j)) :
    let v := fun r => quartetSupport w (finalOf w x₀ G r)
    8 ≤ dynamicRounds v ∧ dynamicRounds v ≤ 24 ∧ IsBinaryTree (astralPro2Dynamic w x₀ G) ∧
      (∀ r, 0 < r → r ≤ dynamicRounds v → v r ≤ quartetSupport w (astralPro2Dynamic w x₀ G)) ∧
      (∀ j < dynamicRounds v, quartetSupport w (G j) ≤
        quartetSupport w (astralPro2Dynamic w x₀ G)) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRounds v → v (4 * m) < v (4 + 4 * m)) ∧
      (dynamicRounds v < 24 →
        quartetSupport w (astralPro2Dynamic w x₀ G) = v (dynamicRounds v - 4)) := by
  intro v
  obtain ⟨h8, h24, -, hrep, hstop⟩ := dynamicRounds_spec v
  obtain ⟨hbin, -, -, hgreedy⟩ := finalOf_spec hDP w x₀ hG (r := dynamicRounds v) (by omega)
  have hmono : ∀ r, 0 < r → r ≤ dynamicRounds v → v r ≤ v (dynamicRounds v) :=
    fun r hr hrn => finalOf_mono hDP w x₀ hG hr hrn
  refine ⟨h8, h24, hbin, hmono, hgreedy, hrep, fun h => ?_⟩
  exact le_antisymm (hstop h) (hmono _ (by omega) (Nat.sub_le _ _))

/-- **ASTRAL-Pro 2 with the rule of the Supplementary Material**, given the correctness of
wASTRAL's final dynamic program, for a sequence of binary greedy trees: it uses from `8` to `24`
rounds; its output is a binary tree that scores at least as well as the output with any smaller
number of rounds and as each greedy tree it uses; every repetition before the last changed the
tree; and if it stops before `24` rounds, the output is the tree of four rounds earlier. -/
theorem astralPro2DynamicTree_spec (hDP : DynamicProgram X) (w : QuartetTree X → ℝ) (x₀ : X)
    {G : ℕ → Finset (Finset X)} (hG : ∀ j, IsBinaryTree (G j)) :
    let t := finalOf w x₀ G
    8 ≤ dynamicRoundsTree t ∧ dynamicRoundsTree t ≤ 24 ∧
      IsBinaryTree (astralPro2DynamicTree w x₀ G) ∧
      (∀ r, 0 < r → r ≤ dynamicRoundsTree t →
        quartetSupport w (t r) ≤ quartetSupport w (astralPro2DynamicTree w x₀ G)) ∧
      (∀ j < dynamicRoundsTree t, quartetSupport w (G j) ≤
        quartetSupport w (astralPro2DynamicTree w x₀ G)) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRoundsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRoundsTree t < 24 → astralPro2DynamicTree w x₀ G = t (dynamicRoundsTree t - 4)) := by
  intro t
  obtain ⟨h8, h24, -, hrep, hstop⟩ := dynamicRoundsTree_spec t
  obtain ⟨hbin, -, -, hgreedy⟩ := finalOf_spec hDP w x₀ hG (r := dynamicRoundsTree t) (by omega)
  exact ⟨h8, h24, hbin, fun r hr hrn => finalOf_mono hDP w x₀ hG hr hrn, hgreedy, hrep, hstop⟩

end AstralPro2
