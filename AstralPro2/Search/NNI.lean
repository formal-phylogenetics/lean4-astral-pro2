module

public import Phylogenetics.Tree.Splits

/-!
# Nearest-neighbor interchanges

Step (ii) of ASTRAL-Pro 2 (Zhang, Mirarab 2022, Section 2): "on the full tree, perform up to
`O(√n)` NNI moves to improve its score".

An internal edge of a binary unrooted tree `T`, given by the sides of its splits, has the side
`A = A₁ ∪ A₂` and the other side `Aᶜ = B₁ ∪ B₂`, where `A₁`, `A₂`, `B₁`, `B₂` are the sides of the
four edges around it. A nearest-neighbor interchange swaps two of these subtrees across the edge:
`A₁ ∪ A₂ | B₁ ∪ B₂` becomes `A₁ ∪ B₁ | A₂ ∪ B₂`, and the other sides stay (`nniMove`).

* `IsNNI`, `nniMove`, `nniNeighbors`: moves and the trees one move away.
* `IsBinaryTree.nniMove`: a move keeps a binary tree.
* `nniPath f b T`: the moves of step (ii), with the budget `b` of moves and the score `f`: while a
  neighbor scores higher and the budget lasts, move to a best-scoring neighbor. `nniPhase f b T`
  is the tree it ends on.
* `nniPath_spec`: the path starts at `T`, makes at most `b` moves, each to a neighbor with a higher
  score, and ends on a binary tree; if it stops before the budget is spent, no neighbor of its last
  tree scores higher.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `A₁`, `A₂`, `B₁` are sides of edges around the internal edge with side `A₁ ∪ A₂`: the four
subtrees around it are `A₁`, `A₂`, `B₁` and `(A₁ ∪ A₂)ᶜ \ B₁`. -/
def IsNNI (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Prop :=
  A₁ ∈ T ∧ A₂ ∈ T ∧ B₁ ∈ T ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ ∈ T ∧ B₁ ⊂ (A₁ ∪ A₂)ᶜ ∧
    (A₁ ∪ A₂)ᶜ \ B₁ ∈ T

/-- The nearest-neighbor interchange that swaps `A₂` and `B₁` across the edge with side `A₁ ∪ A₂`:
the split `A₁ ∪ A₂ | B₁ ∪ B₂` becomes `A₁ ∪ B₁ | A₂ ∪ B₂`. -/
def nniMove (T : Finset (Finset X)) (A₁ A₂ B₁ : Finset X) : Finset (Finset X) :=
  insert (A₁ ∪ B₁) (insert (A₁ ∪ B₁)ᶜ ((T.erase (A₁ ∪ A₂)).erase (A₁ ∪ A₂)ᶜ))

/-- The trees one nearest-neighbor interchange away from `T`. -/
def nniNeighbors (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  ((T ×ˢ T ×ˢ T).filter fun t => IsNNI T t.1 t.2.1 t.2.2).image fun t => nniMove T t.1 t.2.1 t.2.2

/-- **A nearest-neighbor interchange keeps a binary tree.** -/
theorem IsBinaryTree.nniMove {T : Finset (Finset X)} (hT : IsBinaryTree T) {A₁ A₂ B₁ : Finset X}
    (h : IsNNI T A₁ A₂ B₁) : IsBinaryTree (AstralPro2.nniMove T A₁ A₂ B₁) := by
  sorry

/-- The neighbors of a binary tree are binary trees. -/
theorem IsBinaryTree.of_mem_nniNeighbors {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (h : T' ∈ nniNeighbors T) : IsBinaryTree T' := by
  sorry

/-- A best-scoring neighbor of `T` for the score `f` (or `T` itself if it has none). -/
def bestNeighbor (f : Finset (Finset X) → ℝ) (T : Finset (Finset X)) : Finset (Finset X) :=
  if h : (nniNeighbors T).Nonempty then (exists_max_image (nniNeighbors T) f h).choose else T

/-- The trees visited by step (ii), with the score `f` and the budget `b` of moves: while a
neighbor scores higher and the budget lasts, move to a best-scoring neighbor. -/
def nniPath (f : Finset (Finset X) → ℝ) : ℕ → Finset (Finset X) → List (Finset (Finset X))
  | 0, T => [T]
  | b + 1, T =>
    if ∃ T' ∈ nniNeighbors T, f T < f T' then T :: nniPath f b (bestNeighbor f T) else [T]

/-- The tree on which step (ii) ends. -/
def nniPhase (f : Finset (Finset X) → ℝ) : ℕ → Finset (Finset X) → Finset (Finset X)
  | 0, T => T
  | b + 1, T =>
    if ∃ T' ∈ nniNeighbors T, f T < f T' then nniPhase f b (bestNeighbor f T) else T

/-- **Step (ii)** (Zhang, Mirarab 2022, Section 2): from a binary tree `T`, the path of moves starts
at `T`, makes at most `b` moves, each to a neighbor of strictly higher score, and ends on the
binary tree `nniPhase f b T`; if it makes fewer than `b` moves, no neighbor of that tree scores
higher. -/
theorem nniPath_spec (f : Finset (Finset X) → ℝ) (b : ℕ) {T : Finset (Finset X)}
    (hT : IsBinaryTree T) :
    (nniPath f b T).head? = some T ∧ (nniPath f b T).getLast? = some (nniPhase f b T) ∧
      (nniPath f b T).length ≤ b + 1 ∧
      List.IsChain (fun T₁ T₂ => T₂ ∈ nniNeighbors T₁ ∧ f T₁ < f T₂) (nniPath f b T) ∧
      IsBinaryTree (nniPhase f b T) ∧
      ((nniPath f b T).length ≤ b →
        ∀ T' ∈ nniNeighbors (nniPhase f b T), f T' ≤ f (nniPhase f b T)) := by
  sorry

/-- Step (ii) never lowers the score. -/
theorem le_nniPhase (f : Finset (Finset X) → ℝ) (b : ℕ) (T : Finset (Finset X)) :
    f T ≤ f (nniPhase f b T) := by
  sorry

end AstralPro2
