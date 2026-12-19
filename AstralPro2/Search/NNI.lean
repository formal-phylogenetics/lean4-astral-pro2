module

public import Phylogenetics.Tree.NNI

/-!
# Nearest-neighbor interchanges

Step (ii) of ASTRAL-Pro 2 (Zhang, Mirarab 2022, Section 2): "on the full tree, perform up to
`O(√n)` NNI moves to improve its score". The Supplementary Material, default greedy tree search,
step 4, says how: "perform NNI moves to improve the A-Pro objective score and stop when no
improvement is possible or reaching m = O(√n) successful NNI moves. We examine NNIs of all
previously unexplored branches in post-order and stop once we find a NNI move that improves the
A-Pro objective score (i.e., a successful move)."

An internal edge of a binary unrooted tree `T`, given by the sides of its splits, has the side
`A = A₁ ∪ A₂` and the other side `Aᶜ = B₁ ∪ B₂`, where `A₁`, `A₂`, `B₁`, `B₂` are the sides of the
four edges around it. A nearest-neighbor interchange swaps two of these subtrees across the edge:
`A₁ ∪ A₂ | B₁ ∪ B₂` becomes `A₁ ∪ B₁ | A₂ ∪ B₂`, and the other sides stay (`nniMove`).

The order in which the search examines the interchanges is a parameter: a scan `scan T` lists the
trees one interchange away from `T` (`IsNNIScan`) in the order of the search, which the
Supplementary Material takes along the branches in post order. A scan depends on the tree alone,
and every order is allowed; which branches the search has explored before is not modelled.

* `IsNNI`, `nniMove`, `nniNeighbors`: moves and the trees one move away.
* `isNNI_iff_isNNIQuad`, `nniMove_eq_nni`: a move given by three of the four subtrees around the
  edge is the root's `Phylogenetics.nni`, given by all four, the fourth being `(A₁ ∪ A₂)ᶜ \ B₁`.
* `IsBinaryTree.nniMove`: a move keeps a binary tree, from the root's `IsBinaryTree.nni`.
* `IsNNIScan`, `firstImproving`: a scan of the interchanges, and the successful move, the first tree
  of the scan that scores higher (`firstImproving_eq_some_iff`, `firstImproving_eq_none_iff`).
* `nniPath f scan b T`: the moves of step (ii), with the budget `b` of successful moves and the
  score `f`: while the budget lasts, make the successful move, and stop when there is none.
  `nniPhase f scan b T` is the tree it ends on.
* `nniPath_spec`: the path starts at `T`, makes at most `b` moves, each the successful move of its
  tree, to a neighbor with a higher score, and ends on a binary tree; if it stops before the budget
  is spent, no neighbor of its last tree scores higher.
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

@[deprecated (since := "2026-12-14")] protected alias isBinaryHierarchy_rootedAt :=
  Phylogenetics.IsBinaryTree.isBinaryHierarchy_rootedAt

/-- An interchange in the parametrization by three subtrees is one in the root's parametrization by
the four subtrees around the edge (`Phylogenetics.IsNNIQuad`), the fourth being
`(A₁ ∪ A₂)ᶜ \ B₁`, for a tree whose sides are nonempty. -/
theorem isNNI_iff_isNNIQuad {T : Finset (Finset X)} (hT : ∅ ∉ T) {A₁ A₂ B₁ : Finset X} :
    IsNNI T A₁ A₂ B₁ ↔ IsNNIQuad T A₁ A₂ B₁ ((A₁ ∪ A₂)ᶜ \ B₁) := by
  constructor
  · rintro ⟨hA₁, hA₂, hB₁, h12, hA, hB₁A, hD⟩
    have hAB : Disjoint (A₁ ∪ A₂) B₁ :=
      disjoint_left.2 fun x hxA hxB => mem_compl.1 (hB₁A.subset hxB) hxA
    have hAD : Disjoint (A₁ ∪ A₂) ((A₁ ∪ A₂)ᶜ \ B₁) :=
      disjoint_left.2 fun x hxA hxD => mem_compl.1 (mem_sdiff.1 hxD).1 hxA
    refine ⟨hA₁, hA₂, hB₁, hD, hA, h12, hAB.mono_left subset_union_left,
      hAD.mono_left subset_union_left, hAB.mono_left subset_union_right,
      hAD.mono_left subset_union_right, disjoint_sdiff, ?_⟩
    ext x
    simp only [mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]
    tauto
  · intro h
    have hsub : B₁ ⊆ (A₁ ∪ A₂)ᶜ := fun x hx => mem_compl.2 fun hxA => (mem_union.1 hxA).elim
      (fun h1 => disjoint_left.1 h.disjoint_AC h1 hx) fun h2 => disjoint_left.1 h.disjoint_BC h2 hx
    obtain ⟨x, hx⟩ := nonempty_of_ne_empty fun he => hT (he ▸ h.mem_D)
    exact ⟨h.mem_A, h.mem_B, h.mem_C, h.disjoint_AB, h.mem_AB,
      (ssubset_iff_of_subset hsub).2 ⟨x, (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩, h.mem_D⟩

/-- The interchange `nniMove T A₁ A₂ B₁` is the root's `Phylogenetics.nni` with the fourth subtree
`(A₁ ∪ A₂)ᶜ \ B₁`. -/
theorem nniMove_eq_nni {T : Finset (Finset X)} {A₁ A₂ B₁ : Finset X} (h : IsNNI T A₁ A₂ B₁) :
    nniMove T A₁ A₂ B₁ = nni T A₁ A₂ B₁ ((A₁ ∪ A₂)ᶜ \ B₁) := by
  obtain ⟨-, -, -, h12, -, hB₁A, -⟩ := h
  have e : A₂ ∪ ((A₁ ∪ A₂)ᶜ \ B₁) = (A₁ ∪ B₁)ᶜ := by
    ext x
    have h1 : x ∈ A₁ → x ∉ A₂ := fun hx => disjoint_left.1 h12 hx
    have h2 : x ∈ B₁ → x ∉ A₁ ∪ A₂ := fun hx => mem_compl.1 (hB₁A.subset hx)
    simp only [mem_union, mem_sdiff, mem_compl] at h2 ⊢
    tauto
  rw [nniMove, nni, e, union_sdiff_of_subset hB₁A.subset]

/-- **A nearest-neighbor interchange keeps a binary tree.** -/
theorem IsBinaryTree.nniMove {T : Finset (Finset X)} (hT : IsBinaryTree T) {A₁ A₂ B₁ : Finset X}
    (h : IsNNI T A₁ A₂ B₁) : IsBinaryTree (AstralPro2.nniMove T A₁ A₂ B₁) := by
  obtain ⟨H₀, hH₀, hH₀T⟩ := isBinaryTree_iff.1 hT
  have hTu : IsUnrootedTree T := ⟨H₀, hH₀.1, hH₀T⟩
  have hSF := hTu.isSplitFamily (hTu.two_le_card_of_mem h.1)
  have hne : ∅ ∉ T := fun h0 => (hSF.nonempty _ h0).ne_empty rfl
  rw [nniMove_eq_nni h]
  exact hT.nni ((isNNI_iff_isNNIQuad hne).1 h)

/-- The neighbors of a binary tree are binary trees. -/
theorem IsBinaryTree.of_mem_nniNeighbors {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (h : T' ∈ nniNeighbors T) : IsBinaryTree T' := by
  obtain ⟨⟨A₁, A₂, B₁⟩, ht, rfl⟩ := mem_image.1 h
  exact IsBinaryTree.nniMove hT (mem_filter.1 ht).2

/-- A scan of the nearest-neighbor interchanges: for each tree, the trees one interchange away, in
the order in which the search examines them (the branches in post order, in the Supplementary
Material). -/
def IsNNIScan (scan : Finset (Finset X) → List (Finset (Finset X))) : Prop :=
  ∀ T T', T' ∈ scan T ↔ T' ∈ nniNeighbors T

/-- The successful move from `T`: the first tree of the scan of `T` that scores higher. -/
def firstImproving (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (T : Finset (Finset X)) : Option (Finset (Finset X)) :=
  (scan T).find? fun T' => decide (f T < f T')

/-- The trees visited by step (ii), with the score `f`, the scan `scan` and the budget `b` of moves:
while the budget lasts, move to the first tree of the scan that scores higher, and stop when there
is none. -/
def nniPath (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X))) :
    ℕ → Finset (Finset X) → List (Finset (Finset X))
  | 0, T => [T]
  | b + 1, T =>
    match firstImproving f scan T with
    | some T' => T :: nniPath f scan b T'
    | none => [T]

/-- The tree on which step (ii) ends. -/
def nniPhase (f : Finset (Finset X) → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X))) :
    ℕ → Finset (Finset X) → Finset (Finset X)
  | 0, T => T
  | b + 1, T =>
    match firstImproving f scan T with
    | some T' => nniPhase f scan b T'
    | none => T

section Moves

variable {f : Finset (Finset X) → ℝ} {scan : Finset (Finset X) → List (Finset (Finset X))}
  {T T' : Finset (Finset X)}

omit [Fintype X] [DecidableEq X] in
/-- **The successful move** is the first tree of the scan that scores higher than `T`: the trees
before it in the scan score at most as well as `T`. -/
theorem firstImproving_eq_some_iff :
    firstImproving f scan T = some T' ↔
      ∃ l₁ l₂, scan T = l₁ ++ T' :: l₂ ∧ f T < f T' ∧ ∀ T'' ∈ l₁, f T'' ≤ f T := by
  unfold firstImproving
  rw [List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    not_lt]
  constructor
  · rintro ⟨hlt, l₁, l₂, hl, hle⟩
    exact ⟨l₁, l₂, hl, hlt, hle⟩
  · rintro ⟨l₁, l₂, hl, hlt, hle⟩
    exact ⟨hlt, l₁, l₂, hl, hle⟩

omit [Fintype X] [DecidableEq X] in
/-- There is no successful move from `T` exactly when no tree of the scan scores higher. -/
theorem firstImproving_eq_none_iff :
    firstImproving f scan T = none ↔ ∀ T' ∈ scan T, f T' ≤ f T := by
  unfold firstImproving
  rw [List.find?_eq_none]
  simp only [decide_eq_true_eq, not_lt]

omit [Fintype X] [DecidableEq X] in
/-- The successful move scores higher than `T`. -/
theorem lt_of_firstImproving_eq_some (h : firstImproving f scan T = some T') : f T < f T' := by
  obtain ⟨-, -, -, hlt, -⟩ := firstImproving_eq_some_iff.1 h
  exact hlt

/-- For a scan of the interchanges, the successful move is a neighbor of `T` that scores higher. -/
theorem firstImproving_spec (hscan : IsNNIScan scan) (h : firstImproving f scan T = some T') :
    T' ∈ nniNeighbors T ∧ f T < f T' :=
  ⟨(hscan T T').1 (List.mem_of_find?_eq_some h), lt_of_firstImproving_eq_some h⟩

/-- For a scan of the interchanges, there is no successful move from `T` exactly when no neighbor
of `T` scores higher. -/
theorem firstImproving_eq_none_iff_of_isNNIScan (hscan : IsNNIScan scan) :
    firstImproving f scan T = none ↔ ∀ T' ∈ nniNeighbors T, f T' ≤ f T := by
  rw [firstImproving_eq_none_iff]
  exact forall_congr' fun T' => imp_congr_left (hscan T T')

omit [Fintype X] [DecidableEq X] in
/-- A successful move from `T` is the first move of the path. -/
theorem nniPath_succ_of_eq_some (b : ℕ) (h : firstImproving f scan T = some T') :
    nniPath f scan (b + 1) T = T :: nniPath f scan b T' := by
  rw [nniPath, h]

omit [Fintype X] [DecidableEq X] in
/-- With no successful move from `T`, the path stays at `T`. -/
theorem nniPath_succ_of_eq_none (b : ℕ) (h : firstImproving f scan T = none) :
    nniPath f scan (b + 1) T = [T] := by
  rw [nniPath, h]

omit [Fintype X] [DecidableEq X] in
/-- A successful move from `T` is the first move of step (ii). -/
theorem nniPhase_succ_of_eq_some (b : ℕ) (h : firstImproving f scan T = some T') :
    nniPhase f scan (b + 1) T = nniPhase f scan b T' := by
  rw [nniPhase, h]

omit [Fintype X] [DecidableEq X] in
/-- With no successful move from `T`, step (ii) ends at `T`. -/
theorem nniPhase_succ_of_eq_none (b : ℕ) (h : firstImproving f scan T = none) :
    nniPhase f scan (b + 1) T = T := by
  rw [nniPhase, h]

end Moves

omit [Fintype X] [DecidableEq X] in
/-- The path of moves starts at the tree it is run from. -/
private theorem nniPath_eq_cons (f : Finset (Finset X) → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (T : Finset (Finset X)) :
    ∃ l, nniPath f scan b T = T :: l := by
  cases b with
  | zero => exact ⟨[], rfl⟩
  | succ b =>
    cases h : firstImproving f scan T with
    | some T' => exact ⟨_, nniPath_succ_of_eq_some b h⟩
    | none => exact ⟨[], nniPath_succ_of_eq_none b h⟩

/-- **Step (ii)** (Zhang, Mirarab 2022, Section 2, and Supplementary Material, default greedy tree
search, step 4): from a binary tree `T`, for a scan of the interchanges, the path of moves starts at
`T`, makes at most `b` moves, each the successful move of its tree (the first tree of the scan that
scores higher, so a neighbor of strictly higher score), and ends on the binary tree
`nniPhase f scan b T`; if it makes fewer than `b` moves, no neighbor of that tree scores higher. -/
theorem nniPath_spec {scan : Finset (Finset X) → List (Finset (Finset X))} (hscan : IsNNIScan scan)
    (f : Finset (Finset X) → ℝ) (b : ℕ) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (nniPath f scan b T).head? = some T ∧
      (nniPath f scan b T).getLast? = some (nniPhase f scan b T) ∧
      (nniPath f scan b T).length ≤ b + 1 ∧
      List.IsChain (fun T₁ T₂ => T₂ ∈ nniNeighbors T₁ ∧ f T₁ < f T₂ ∧
        firstImproving f scan T₁ = some T₂) (nniPath f scan b T) ∧
      IsBinaryTree (nniPhase f scan b T) ∧
      ((nniPath f scan b T).length ≤ b →
        ∀ T' ∈ nniNeighbors (nniPhase f scan b T), f T' ≤ f (nniPhase f scan b T)) := by
  induction b generalizing T with
  | zero =>
    simp only [nniPath, nniPhase]
    exact ⟨rfl, rfl, le_rfl, List.isChain_singleton _, hT, fun h => by simp at h⟩
  | succ b ih =>
    cases hc : firstImproving f scan T with
    | some T' =>
      obtain ⟨hmem, hlt⟩ := firstImproving_spec hscan hc
      obtain ⟨-, h2, h3, h4, h5, h6⟩ := ih (IsBinaryTree.of_mem_nniNeighbors hT hmem)
      obtain ⟨l, hl⟩ := nniPath_eq_cons f scan b T'
      rw [nniPath_succ_of_eq_some b hc, nniPhase_succ_of_eq_some b hc]
      refine ⟨rfl, ?_, ?_, ?_, h5, ?_⟩
      · rw [List.getLast?_cons, h2]
        rfl
      · rw [List.length_cons]
        omega
      · rw [hl] at h4 ⊢
        exact List.isChain_cons_cons.2 ⟨⟨hmem, hlt, hc⟩, h4⟩
      · intro hlen
        rw [List.length_cons] at hlen
        exact h6 (by omega)
    | none =>
      rw [nniPath_succ_of_eq_none b hc, nniPhase_succ_of_eq_none b hc]
      exact ⟨rfl, rfl, by simp, List.isChain_singleton _, hT, fun _ =>
        (firstImproving_eq_none_iff_of_isNNIScan hscan).1 hc⟩

omit [Fintype X] [DecidableEq X] in
/-- Step (ii) never lowers the score. -/
theorem le_nniPhase (f : Finset (Finset X) → ℝ)
    (scan : Finset (Finset X) → List (Finset (Finset X))) (b : ℕ) (T : Finset (Finset X)) :
    f T ≤ f (nniPhase f scan b T) := by
  induction b generalizing T with
  | zero =>
    rw [nniPhase]
  | succ b ih =>
    cases hc : firstImproving f scan T with
    | some T' =>
      rw [nniPhase_succ_of_eq_some b hc]
      exact (lt_of_firstImproving_eq_some hc).le.trans (ih _)
    | none =>
      rw [nniPhase_succ_of_eq_none b hc]

end AstralPro2
