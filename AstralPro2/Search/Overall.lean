module

public import AstralPro2.Search.TwoStep

/-!
# The overall optimization algorithm

The Supplementary Material of Zhang, Mirarab 2022, "The overall optimization algorithm":

1. "Perform default DP tree search procedure when `n < 100` or two-step DP tree search procedure
   when `n ≥ 100` to get an initial tree (recall that each of these algorithms internally has `r`
   rounds);
2. perform the default DP tree search procedure (when `n < 100`) or two-step DP tree search
   procedure again (i.e., with an additional `r` round) to get an updated tree with an enlarged set
   of tripartitions that also includes tripartitions from all previous rounds;
3. repeat step 2 until the updated tree does not change compared to the previous tree or step 2 is
   repeated 5 times."

with `r = 4` by default. A round gives one greedy tree: a default greedy tree (`greedyRound`) for
fewer than `100` species, a two-step greedy tree (`twoStepRound`) otherwise (`overallRound`). The
random choices of each round are parameters, gathered in `RoundChoices`.

* `overallRound`, `astralPro2Overall`: the greedy tree of a round, and the algorithm.
* `isBinaryTree_overallRound`, `astralPro2Overall_spec`: every greedy tree is binary, and the
  output's properties.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The random choices of the rounds: for the default greedy search, the order of the species of
each round; for the two-step greedy search, the taxa of the backbone of each round, the orders of
the backbone's own rounds, and an order of all the taxa. -/
structure RoundChoices (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The order of the species in round `j` (default greedy search). -/
  orders : ℕ → List X
  /-- The taxa of the backbone in round `j` (two-step greedy search). -/
  backboneTaxa : ℕ → Finset X
  /-- The orders of the rounds that build the backbone of round `j`. -/
  backboneOrders : ∀ j, Fin (backboneTaxa j).card → List (backboneTaxa j)
  /-- The order of all the taxa in round `j` (two-step greedy search). -/
  taxonOrder : ℕ → List X

/-- The choices are valid: every order lists each of its taxa once, and every backbone has at least
two taxa. -/
def RoundChoices.Valid (c : RoundChoices X) : Prop :=
  (∀ j, (c.orders j).Nodup ∧ ∀ x, x ∈ c.orders j) ∧
    (∀ j, 2 ≤ (c.backboneTaxa j).card) ∧
    (∀ j i, (c.backboneOrders j i).Nodup ∧ ∀ y, y ∈ c.backboneOrders j i) ∧
    ∀ j, (c.taxonOrder j).Nodup ∧ ∀ x, x ∈ c.taxonOrder j

/-- The greedy tree of round `j` of the overall algorithm: a default greedy tree with the budget
`b` of interchanges when there are fewer than `100` species, a two-step greedy tree otherwise, the
backbone's rounds with the budget `bY`. -/
def overallRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) (j : ℕ) : Finset (Finset X) :=
  if Fintype.card X < 100 then greedyRound w scan b (c.orders j)
  else twoStepRound w scan scanSub bY (c.backboneTaxa j) (c.backboneOrders j) (c.taxonOrder j)

/-- **ASTRAL-Pro 2, the overall optimization algorithm** (Supplementary Material): the rounds of
`overallRound`, four at a time, and the dynamic program over the nodes of all the greedy trees so
far, rooted at `x₀`, until the tree does not change or after five repetitions of step 2. -/
def astralPro2Overall (w : QuartetTree X → ℝ) (x₀ : X)
    (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (b bY : ℕ)
    (c : RoundChoices X) : Finset (Finset X) :=
  astralPro2DynamicTree w x₀ (overallRound w scan scanSub b bY c)

/-- Every greedy tree of the overall algorithm is binary, given Theorem 3 of wASTRAL on all the
species and on the subtypes of the backbones and the correctness of its final dynamic program on the
latter. -/
theorem isBinaryTree_overallRound [Nonempty X] (hT3 : Theorem3 X)
    (hT3Y : ∀ Y : Finset X, Theorem3 Y) (hDPY : ∀ Y : Finset X, DynamicProgram Y)
    {w : QuartetTree X → ℝ} {scan : Finset (Finset X) → List (Finset (Finset X))}
    (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (b bY : ℕ) {c : RoundChoices X} (hc : c.Valid)
    (j : ℕ) : IsBinaryTree (overallRound w scan scanSub b bY c j) := by
  obtain ⟨ho, hY, hYo, hσ⟩ := hc
  rw [overallRound]
  split_ifs
  · exact isBinaryTree_greedyRound hT3 hscan w b (ho j).1 (ho j).2
  · exact isBinaryTree_twoStepRound hT3 (hT3Y _) (hDPY _) hscan hscanSub bY (hY j)
      (fun i => (hYo j i).1) (fun i => (hYo j i).2) (hσ j).1 (hσ j).2

/-- **ASTRAL-Pro 2, the overall optimization algorithm** (Supplementary Material), for any quartet
weights, given Theorem 3 of wASTRAL and the correctness of its final dynamic program, on all the
species and on the subtypes of the backbones, for valid random choices and scans of the
interchanges: the algorithm settles on `8` to `24` rounds; its output is a binary tree whose
internal nodes are internal nodes of the greedy trees of those rounds, of largest score among the
binary trees with that property, so at least that of the output with fewer rounds and of each greedy
tree; every repetition of step 2 before the last changed the tree; and if it stops before `24`
rounds, the last four rounds did not change it. -/
theorem astralPro2Overall_spec [Nonempty X] (hT3 : Theorem3 X) (hDP : DynamicProgram X)
    (hT3Y : ∀ Y : Finset X, Theorem3 Y) (hDPY : ∀ Y : Finset X, DynamicProgram Y)
    (w : QuartetTree X → ℝ) (x₀ : X) {scan : Finset (Finset X) → List (Finset (Finset X))}
    (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (b bY : ℕ) {c : RoundChoices X} (hc : c.Valid) :
    let G := overallRound w scan scanSub b bY c
    let t := finalOf w x₀ G
    let out := astralPro2Overall w x₀ scan scanSub b bY c
    8 ≤ dynamicRoundsTree t ∧ dynamicRoundsTree t ≤ 24 ∧ IsBinaryTree out ∧
      NodesIn (fun j : Fin (dynamicRoundsTree t) => G j) out ∧
      (∀ T', IsBinaryTree T' → NodesIn (fun j : Fin (dynamicRoundsTree t) => G j) T' →
        quartetSupport w T' ≤ quartetSupport w out) ∧
      (∀ r, 0 < r → r ≤ dynamicRoundsTree t → quartetSupport w (t r) ≤ quartetSupport w out) ∧
      (∀ j < dynamicRoundsTree t, quartetSupport w (G j) ≤ quartetSupport w out) ∧
      (∀ m, 1 ≤ m → 4 + 4 * m < dynamicRoundsTree t → t (4 + 4 * m) ≠ t (4 * m)) ∧
      (dynamicRoundsTree t < 24 → out = t (dynamicRoundsTree t - 4)) := by
  intro G t out
  have hG : ∀ j, IsBinaryTree (G j) :=
    isBinaryTree_overallRound hT3 hT3Y hDPY hscan hscanSub b bY hc
  obtain ⟨h8, h24, hbin, hmono, hgreedy, hrep, hstop⟩ := astralPro2DynamicTree_spec hDP w x₀ hG
  obtain ⟨-, hnodes, hopt, -⟩ := finalOf_spec hDP w x₀ hG (r := dynamicRoundsTree t)
    (lt_of_lt_of_le (by norm_num) h8)
  exact ⟨h8, h24, hbin, hnodes, hopt, hmono, hgreedy, hrep, hstop⟩

end AstralPro2
