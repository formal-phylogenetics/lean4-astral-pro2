module

public import Phylogenetics.Tree.Splits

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
* `IsBinaryTree.nniMove`: a move keeps a binary tree.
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

/-- A cluster of a hierarchy strictly inside the union of two disjoint clusters lies inside one of
them. -/
private theorem subset_or_subset_of_ssubset_union {H : Finset (Finset X)} (hH : IsHierarchy H)
    {B D E : Finset X} (hB : B ∈ H) (hD : D ∈ H) (hBD : Disjoint B D) (hE : E ∈ H)
    (hEBD : E ⊂ B ∪ D) : E ⊆ B ∨ E ⊆ D := by
  obtain ⟨F, hF, hEF⟩ := hH.exists_mem_childClusters_superset hE hEBD
  rw [hH.childClusters_eq_pair hB hD hBD rfl, mem_insert, mem_singleton] at hF
  rcases hF with rfl | rfl
  · exact Or.inl hEF
  · exact Or.inr hEF

/-- In a hierarchy, the clusters `A ∪ B` and `A ∪ D`, with `B` and `D` disjoint from `A`, are both
the parent of `A`, so they are equal. -/
private theorem union_eq_union_of_disjoint {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A B D : Finset X} (hA : A ∈ H) (hB : B ∈ H) (hD : D ∈ H) (hAB : Disjoint A B)
    (hAD : Disjoint A D) (hAB' : A ∪ B ∈ H) (hAD' : A ∪ D ∈ H) : A ∪ B = A ∪ D := by
  have h1 : A ∈ childClusters H (A ∪ B) := by
    rw [hH.childClusters_eq_pair hA hB hAB rfl]
    exact mem_insert_self _ _
  have h2 : A ∈ childClusters H (A ∪ D) := by
    rw [hH.childClusters_eq_pair hA hD hAD rfl]
    exact mem_insert_self _ _
  rw [← hH.parentCluster_eq_of_mem_childClusters hAB' h1,
    hH.parentCluster_eq_of_mem_childClusters hAD' h2]

/-- The rooting at a taxon of the unrooted tree of a binary hierarchy is a binary hierarchy. -/
private theorem isBinaryHierarchy_rootedAt_unroot {H₀ : Finset (Finset X)}
    (hH₀ : IsBinaryHierarchy H₀) (hX : 2 ≤ Fintype.card X) (r : X) :
    IsBinaryHierarchy (rootedAt (unroot H₀) r) := by
  have hSF : IsSplitFamily (unroot H₀) := isSplitFamily_unroot hH₀.1 hX
  have hmem : ∀ {D : Finset X}, D ∈ unroot H₀ → r ∉ D → D ∈ rootedAt (unroot H₀) r :=
    fun hD hr => mem_rootedAt.2 (Or.inr (Or.inr ⟨hD, hr⟩))
  have hside : ∀ {E : Finset X}, E ∈ H₀ → E ≠ univ → E ∈ unroot H₀ :=
    fun hE hEu => mem_unroot.2 (Or.inl ⟨hE, hEu⟩)
  refine ⟨rootedAt_isHierarchy hSF r, fun C hC hC2 => ?_⟩
  rcases mem_rootedAt.1 hC with rfl | rfl | ⟨hCT, hrC⟩
  · exact ⟨{r}, mem_rootedAt.2 (Or.inr (Or.inl rfl)), {r}ᶜ,
      hmem (hSF.compl_mem _ (hSF.singleton_mem r)) (by simp), disjoint_compl_right,
      union_compl _⟩
  · simp at hC2
  have hCu : ∀ {E : Finset X}, E ⊆ C → E ≠ univ := fun hE h => hrC (hE (h ▸ mem_univ r))
  by_cases hCH : C ∈ H₀
  · obtain ⟨B, hB, D, hD, hBD, hBDC⟩ := hH₀.2 C hCH hC2
    have hBC : B ⊆ C := hBDC ▸ subset_union_left
    have hDC : D ⊆ C := hBDC ▸ subset_union_right
    exact ⟨B, hmem (hside hB (hCu hBC)) (fun h => hrC (hBC h)), D,
      hmem (hside hD (hCu hDC)) (fun h => hrC (hDC h)), hBD, hBDC⟩
  obtain ⟨hCc, hCcu⟩ : Cᶜ ∈ H₀ ∧ Cᶜ ≠ univ := by
    rcases mem_unroot.1 hCT with h | h
    · exact absurd h.1 hCH
    · exact h
  have hrCc : r ∈ Cᶜ := mem_compl.2 hrC
  have hP := hH₀.1.parentCluster_mem hCc hCcu
  have hCP := hH₀.1.mem_childClusters_parentCluster hCc hCcu
  have hCPs := hH₀.1.ssubset_parentCluster hCc hCcu
  have hP2 : 2 ≤ #(parentCluster H₀ Cᶜ) := by
    have h1 := card_lt_card hCPs
    have h2 := card_pos.2 ⟨r, hrCc⟩
    omega
  obtain ⟨B, hB, D, hD, hBD, hBDP⟩ := hH₀.2 _ hP hP2
  rw [hH₀.1.childClusters_eq_pair hB hD hBD hBDP, mem_insert, mem_singleton] at hCP
  obtain ⟨S, hS, hCS, hCSP⟩ : ∃ S ∈ H₀, Disjoint Cᶜ S ∧ Cᶜ ∪ S = parentCluster H₀ Cᶜ := by
    rcases hCP with h | h
    · exact ⟨D, hD, h ▸ hBD, h ▸ hBDP⟩
    · exact ⟨B, hB, h ▸ hBD.symm,
        (congrArg (· ∪ B) h).trans ((union_comm _ _).trans hBDP)⟩
  have hSC : S ⊆ C := fun x hx => by
    by_contra hxC
    exact disjoint_left.1 hCS (mem_compl.2 hxC) hx
  have hSP : S ⊆ parentCluster H₀ Cᶜ := hCSP ▸ subset_union_right
  have hPu : parentCluster H₀ Cᶜ ≠ univ := by
    intro hPu
    have hSeq : S = C := by
      refine Subset.antisymm hSC fun x hx => ?_
      have : x ∈ Cᶜ ∪ S := hCSP ▸ hPu ▸ mem_univ x
      rcases mem_union.1 this with h | h
      · exact absurd hx (mem_compl.1 h)
      · exact h
    exact hCH (hSeq ▸ hS)
  refine ⟨S, hmem (hside hS (hCu hSC)) (fun h => disjoint_left.1 hCS hrCc h), _,
    hmem (mem_unroot.2 (Or.inr ⟨by rwa [compl_compl], by rwa [compl_compl]⟩))
      (fun h => mem_compl.1 h (hCPs.subset hrCc)),
    disjoint_left.2 fun x hx h => mem_compl.1 h (hSP hx), ?_⟩
  ext x
  simp only [mem_union, mem_compl]
  constructor
  · rintro (h | h)
    · exact hSC h
    · by_contra hxC
      exact h (hCPs.subset (mem_compl.2 hxC))
  · intro hx
    by_cases hxP : x ∈ parentCluster H₀ Cᶜ
    · left
      rw [← hCSP, mem_union, mem_compl] at hxP
      exact hxP.resolve_left (not_not.2 hx)
    · exact Or.inr hxP

/-- The rooting of a binary tree on at least two taxa at a taxon is a binary hierarchy. -/
theorem isBinaryHierarchy_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (r : X) : IsBinaryHierarchy (rootedAt T r) := by
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  exact isBinaryHierarchy_rootedAt_unroot hH hX r

/-- In a binary hierarchy with the clusters `A₁`, `A₂`, `B₁`, `A₁ ∪ A₂` and `A₁ ∪ A₂ ∪ B₁`, where
`A₁`, `A₂` and `B₁` are pairwise disjoint, replacing the cluster `A₁ ∪ A₂` by `A₁ ∪ B₁` gives a
binary hierarchy. -/
private theorem isBinaryHierarchy_insert_erase {H : Finset (Finset X)} (hHb : IsBinaryHierarchy H)
    {A₁ A₂ B₁ : Finset X} (hA₁ : A₁ ∈ H) (hA₂ : A₂ ∈ H) (hB₁ : B₁ ∈ H) (hA : A₁ ∪ A₂ ∈ H)
    (hAB : A₁ ∪ A₂ ∪ B₁ ∈ H) (h12 : Disjoint A₁ A₂) (hAB₁ : Disjoint (A₁ ∪ A₂) B₁) :
    IsBinaryHierarchy (insert (A₁ ∪ B₁) (H.erase (A₁ ∪ A₂))) := by
  obtain ⟨hH, hbin⟩ := hHb
  obtain ⟨a₁, ha₁⟩ := hH.2.2.1 A₁ hA₁
  obtain ⟨a₂, ha₂⟩ := hH.2.2.1 A₂ hA₂
  obtain ⟨b₁, hb₁⟩ := hH.2.2.1 B₁ hB₁
  have hne : ∀ {x : X} {E F : Finset X}, x ∈ E → x ∉ F → E ≠ F := fun hx hy h => hy (h ▸ hx)
  have ha₂A₁ : a₂ ∉ A₁ := fun h => disjoint_left.1 h12 h ha₂
  have ha₁A₂ : a₁ ∉ A₂ := fun h => disjoint_left.1 h12 ha₁ h
  have hb₁A : b₁ ∉ A₁ ∪ A₂ := fun h => disjoint_left.1 hAB₁ h hb₁
  have h1B : Disjoint A₁ B₁ := disjoint_of_subset_left subset_union_left hAB₁
  have h2B : Disjoint A₂ B₁ := disjoint_of_subset_left subset_union_right hAB₁
  have hmem : ∀ {E : Finset X}, E ∈ H → E ≠ A₁ ∪ A₂ →
      E ∈ insert (A₁ ∪ B₁) (H.erase (A₁ ∪ A₂)) :=
    fun hE hEA => mem_insert_of_mem (mem_erase.2 ⟨hEA, hE⟩)
  have hA₁ne : A₁ ≠ A₁ ∪ A₂ := (hne (mem_union_right _ ha₂) ha₂A₁).symm
  have hA₂ne : A₂ ≠ A₁ ∪ A₂ := (hne (mem_union_left _ ha₁) ha₁A₂).symm
  have hB₁ne : B₁ ≠ A₁ ∪ A₂ := hne hb₁ hb₁A
  have hnest : ∀ E ∈ H, E ≠ A₁ ∪ A₂ →
      E ⊆ A₁ ∪ B₁ ∨ A₁ ∪ B₁ ⊆ E ∨ Disjoint E (A₁ ∪ B₁) := by
    intro E hE hEA
    have hsub : A₁ ∪ B₁ ⊆ A₁ ∪ A₂ ∪ B₁ := union_subset_union subset_union_left subset_rfl
    rcases hH.2.2.2 E hE _ hAB with h | h | h
    · rcases h.eq_or_ssubset with rfl | h
      · exact Or.inr (Or.inl hsub)
      rcases subset_or_subset_of_ssubset_union hH hA hB₁ hAB₁ hE h with h | h
      · rcases subset_or_subset_of_ssubset_union hH hA₁ hA₂ h12 hE (h.ssubset_of_ne hEA)
          with h | h
        · exact Or.inl (h.trans subset_union_left)
        · exact Or.inr (Or.inr (disjoint_union_right.2 ⟨h12.symm.mono_left h, h2B.mono_left h⟩))
      · exact Or.inl (h.trans subset_union_right)
    · exact Or.inr (Or.inl (hsub.trans h))
    · exact Or.inr (Or.inr (h.mono_right hsub))
  have hH' : IsHierarchy (insert (A₁ ∪ B₁) (H.erase (A₁ ∪ A₂))) := by
    refine ⟨hmem hH.1 (hne (mem_univ b₁) hb₁A), fun x => hmem (hH.2.1 x) ?_, ?_, ?_⟩
    · intro h
      have h1 : a₁ ∈ ({x} : Finset X) := by rw [h]; exact mem_union_left _ ha₁
      have h2 : a₂ ∈ ({x} : Finset X) := by rw [h]; exact mem_union_right _ ha₂
      rw [mem_singleton] at h1 h2
      exact ha₂A₁ (by rw [h2, ← h1]; exact ha₁)
    · intro E hE
      rcases mem_insert.1 hE with rfl | hE
      · exact ⟨a₁, mem_union_left _ ha₁⟩
      · exact hH.2.2.1 E (mem_erase.1 hE).2
    · intro C hC D hD
      rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
      · exact Or.inl subset_rfl
      · obtain ⟨hDA, hD⟩ := mem_erase.1 hD
        rcases hnest D hD hDA with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · obtain ⟨hCA, hC⟩ := mem_erase.1 hC
        exact hnest C hC hCA
      · exact hH.2.2.2 C (mem_erase.1 hC).2 D (mem_erase.1 hD).2
  refine ⟨hH', fun C hC hC2 => ?_⟩
  rcases mem_insert.1 hC with rfl | hC
  · exact ⟨A₁, hmem hA₁ hA₁ne, B₁, hmem hB₁ hB₁ne, h1B, rfl⟩
  obtain ⟨hCA, hC⟩ := mem_erase.1 hC
  by_cases hCAB : C = A₁ ∪ A₂ ∪ B₁
  · refine ⟨A₁ ∪ B₁, mem_insert_self _ _, A₂, hmem hA₂ hA₂ne,
      disjoint_union_left.2 ⟨h12, h2B.symm⟩, ?_⟩
    rw [hCAB]
    ext x
    simp only [mem_union]
    tauto
  obtain ⟨B, hB, D, hD, hBD, hBDC⟩ := hbin C hC hC2
  have hnotA : ∀ {P Q : Finset X}, P ∈ H → Q ∈ H → Disjoint P Q → P ∪ Q = C →
      P ≠ A₁ ∪ A₂ := by
    rintro P Q hP hQ hPQ hPQC rfl
    apply hCAB
    rw [← hPQC]
    exact union_eq_union_of_disjoint hH hA hQ hB₁ hPQ hAB₁ (hPQC ▸ hC) hAB
  exact ⟨B, hmem hB (hnotA hB hD hBD hBDC), D,
    hmem hD (hnotA hD hB hBD.symm ((union_comm _ _).trans hBDC)), hBD, hBDC⟩

/-- Unrooting the rooting of `T` at `x₀` with the cluster `A` replaced by a set `C` that avoids
`x₀` gives `T` with the sides `A`, `Aᶜ` replaced by `C`, `Cᶜ`, when `Aᶜ` is not a cluster of the
rooting. -/
private theorem unroot_insert_erase_rootedAt {T : Finset (Finset X)} (hT : IsSplitFamily T)
    {x₀ : X} {A C : Finset X} (hAc : Aᶜ ∉ rootedAt T x₀) (hC : x₀ ∉ C) :
    unroot (insert C ((rootedAt T x₀).erase A)) =
      insert C (insert Cᶜ ((T.erase A).erase Aᶜ)) := by
  have hTm : ∀ S, S ∈ T ↔ (S ∈ rootedAt T x₀ ∧ S ≠ univ) ∨
      (Sᶜ ∈ rootedAt T x₀ ∧ Sᶜ ≠ univ) := fun S => by
    rw [← mem_unroot, unroot_rootedAt hT x₀]
  have hCu : C ≠ univ := fun h => hC (h ▸ mem_univ x₀)
  ext S
  rw [mem_unroot]
  simp only [mem_insert, mem_erase]
  rw [hTm S]
  constructor
  · rintro (⟨rfl | ⟨hSA, hSH⟩, hSu⟩ | ⟨hSc | ⟨hSA, hSH⟩, hSu⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨fun h => hAc (h ▸ hSH), hSA, Or.inl ⟨hSH, hSu⟩⟩)
    · exact Or.inr (Or.inl (by rw [← hSc, compl_compl]))
    · exact Or.inr (Or.inr ⟨fun h => hSA (by rw [h, compl_compl]),
        fun h => hAc (h ▸ hSH), Or.inr ⟨hSH, hSu⟩⟩)
  · rintro (rfl | rfl | ⟨hSAc, hSA, ⟨hSH, hSu⟩ | ⟨hSH, hSu⟩⟩)
    · exact Or.inl ⟨Or.inl rfl, hCu⟩
    · exact Or.inr ⟨Or.inl (compl_compl _), by rwa [compl_compl]⟩
    · exact Or.inl ⟨Or.inr ⟨hSA, hSH⟩, hSu⟩
    · exact Or.inr ⟨Or.inr ⟨fun h => hSAc (by rw [← h, compl_compl]), hSH⟩, hSu⟩

/-- **A nearest-neighbor interchange keeps a binary tree.** -/
theorem IsBinaryTree.nniMove {T : Finset (Finset X)} (hT : IsBinaryTree T) {A₁ A₂ B₁ : Finset X}
    (h : IsNNI T A₁ A₂ B₁) : IsBinaryTree (AstralPro2.nniMove T A₁ A₂ B₁) := by
  obtain ⟨hA₁, hA₂, hB₁, h12, hA, hB₁A, hB₂⟩ := h
  obtain ⟨H₀, hH₀, hH₀T⟩ := isBinaryTree_iff.1 hT
  have hTu : IsUnrootedTree T := ⟨H₀, hH₀.1, hH₀T⟩
  have hX := hTu.two_le_card_of_mem hA₁
  have hSF := hTu.isSplitFamily hX
  obtain ⟨x₀, hx₀⟩ := hSF.nonempty _ hB₂
  rw [mem_sdiff, mem_compl] at hx₀
  obtain ⟨hx₀A, hx₀B⟩ := hx₀
  have hx₀A₁ : x₀ ∉ A₁ := fun h => hx₀A (mem_union_left _ h)
  have hx₀A₂ : x₀ ∉ A₂ := fun h => hx₀A (mem_union_right _ h)
  have hHb : IsBinaryHierarchy (rootedAt T x₀) :=
    hH₀T ▸ isBinaryHierarchy_rootedAt_unroot hH₀ hX x₀
  have hmem : ∀ {E : Finset X}, E ∈ T → x₀ ∉ E → E ∈ rootedAt T x₀ :=
    fun hE hx => mem_rootedAt.2 (Or.inr (Or.inr ⟨hE, hx⟩))
  have hAB₁ : Disjoint (A₁ ∪ A₂) B₁ :=
    disjoint_left.2 fun x hxA hxB => mem_compl.1 (hB₁A.subset hxB) hxA
  have hABeq : A₁ ∪ A₂ ∪ B₁ = ((A₁ ∪ A₂)ᶜ \ B₁)ᶜ := by
    ext x
    simp only [mem_union, mem_compl, mem_sdiff]
    tauto
  have hABmem : A₁ ∪ A₂ ∪ B₁ ∈ rootedAt T x₀ := by
    refine hmem (hABeq ▸ hSF.compl_mem _ hB₂) ?_
    rw [hABeq, mem_compl, not_not, mem_sdiff, mem_compl]
    exact ⟨hx₀A, hx₀B⟩
  have hAc : (A₁ ∪ A₂)ᶜ ∉ rootedAt T x₀ := by
    obtain ⟨b₁, hb₁⟩ := hSF.nonempty _ hB₁
    intro h
    rcases mem_rootedAt.1 h with h | h | h
    · exact (hSF.nonempty _ hA).ne_empty ((compl_eq_univ_iff _).1 h)
    · have hb : b₁ ∈ (A₁ ∪ A₂)ᶜ := hB₁A.subset hb₁
      rw [h, mem_singleton] at hb
      exact hx₀B (hb ▸ hb₁)
    · exact h.2 (mem_compl.2 hx₀A)
  refine isBinaryTree_iff.2 ⟨_, isBinaryHierarchy_insert_erase hHb (hmem hA₁ hx₀A₁)
    (hmem hA₂ hx₀A₂) (hmem hB₁ hx₀B) (hmem hA hx₀A) hABmem h12 hAB₁, ?_⟩
  exact unroot_insert_erase_rootedAt hSF hAc fun h => (mem_union.1 h).elim hx₀A₁ hx₀B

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
