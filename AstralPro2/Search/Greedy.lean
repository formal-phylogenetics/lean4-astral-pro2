module

public import AstralPro2.External.ZhangMirarab2022.Defs

/-!
# The greedy rounds of placements

Step (i) of ASTRAL-Pro 2 (Zhang, Mirarab 2022, Section 2): "starting from an empty tree, add
species one-by-one with a random order at a place maximizing the per-locus quartet score". Each
placement is wASTRAL's `Place` (`External.ZhangMirarab2022.placeBest`), whose optimality is
Theorem 3 of Zhang, Mirarab 2022 (wASTRAL), a named hypothesis here.

A tree on the species placed so far is a rooted binary tree `R` on a set `C` of species, given by
its clusters. Placing `i ∉ C` above a node `U` of `R` (`External.ZhangMirarab2022.place`) gives a
binary tree on `insert i C` (`IsBinaryClusterTree.place`).

* `greedyFrom`, `greedyTree`: a round of placements, from a backbone tree or from one species.
* `IsBinaryClusterTree.greedyFrom`, `isBinaryClusterTree_greedyTree`: a round gives a binary tree
  on all its species.
* `restrictTo`, `restrict_greedyFrom`: placing species onto a backbone tree keeps the backbone,
  restricted to its species (ASTRAL-Pro 2, Section 2, feature (iii)).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A binary tree with clusters in `𝒞` is a binary tree with clusters in `univ`. -/
theorem isBinaryClusterTree_univ {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ hAB _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

omit [Fintype X] in
/-- Placing `i` above `U` leaves the clusters that do not contain `U` unchanged. -/
theorem image_place_of_forall_not_subset {U : Finset X} {i : X} {S : Finset (Finset X)}
    (h : ∀ V ∈ S, ¬ U ⊆ V) : S.image (fun V => if U ⊆ V then insert i V else V) = S := by
  ext W
  simp only [mem_image]
  constructor
  · rintro ⟨V, hV, rfl⟩
    rw [ite_eq_right (h V hV)]
    exact hV
  · intro hW
    exact ⟨W, hW, ite_eq_right (h W hW)⟩

omit [Fintype X] in
/-- Placing `i` above the root `C` of a tree `R` on `C` gives the tree with children `{i}` and `C`,
the latter with the subtree `R`. -/
theorem place_root {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) (i : X) :
    place R C i = insert ({i} ∪ C) ({{i}} ∪ R) := by
  ext W
  simp only [place, mem_insert, mem_union, mem_singleton, mem_image]
  constructor
  · rintro (rfl | rfl | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hR.self_mem)
    · by_cases hCV : C ⊆ V
      · rw [ite_eq_left hCV, subset_antisymm (hR.subset V hV) hCV, insert_eq]
        exact Or.inl rfl
      · rw [ite_eq_right hCV]
        exact Or.inr (Or.inr hV)
  · rintro (rfl | rfl | hW)
    · exact Or.inr (Or.inr ⟨C, hR.self_mem, by rw [ite_eq_left (Subset.refl C), insert_eq]⟩)
    · exact Or.inl rfl
    · by_cases hWC : W = C
      · exact Or.inr (Or.inl hWC)
      · exact Or.inr (Or.inr
          ⟨W, hW, ite_eq_right fun h => hWC (subset_antisymm (hR.subset W hW) h)⟩)

/-- Placing `i ∉ C` above the root of a binary tree on `C` gives a binary tree on `insert i C`. -/
theorem isBinaryClusterTree_place_root {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) :
    IsBinaryClusterTree univ (insert i C) (place R C i) := by
  have h := IsBinaryClusterTree.node (mem_univ {i}) (mem_univ C) (disjoint_singleton_left.2 hi)
    (IsBinaryClusterTree.leaf i) (isBinaryClusterTree_univ hR)
  rwa [← place_root hR, ← insert_eq i C] at h

omit [Fintype X] in
/-- Placing `i` above a node `U` of the left subtree `RA` of a tree: the node `insert i A`, with the
placement of `i` on `RA`, and `B`, with `RB`, are the children of the root. -/
theorem place_node_left {𝒞 : Finset (Finset X)} {A B : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    {U : Finset X} (hU : U ∈ RA) (i : X) :
    place (insert (A ∪ B) (RA ∪ RB)) U i = insert (insert i A ∪ B) (place RA U i ∪ RB) := by
  have hUA := hRA.subset U hU
  obtain ⟨x, hx⟩ := hRA.nonempty U hU
  have hRB' : ∀ V ∈ RB, ¬ U ⊆ V := fun V hV hUV =>
    disjoint_left.1 hAB (hUA hx) (hRB.subset V hV (hUV hx))
  simp only [place, image_insert, image_union, image_place_of_forall_not_subset hRB',
    ite_eq_left (hUA.trans subset_union_left), insert_union]
  ext W
  simp only [mem_insert, mem_union]
  tauto

omit [Fintype X] in
/-- Placing `i` above a node `U` of the right subtree `RB` of a tree: the node `A`, with `RA`, and
`insert i B`, with the placement of `i` on `RB`, are the children of the root. -/
theorem place_node_right {𝒞 : Finset (Finset X)} {A B : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    {U : Finset X} (hU : U ∈ RB) (i : X) :
    place (insert (A ∪ B) (RA ∪ RB)) U i = insert (A ∪ insert i B) (RA ∪ place RB U i) := by
  have hUB := hRB.subset U hU
  obtain ⟨x, hx⟩ := hRB.nonempty U hU
  have hRA' : ∀ V ∈ RA, ¬ U ⊆ V := fun V hV hUV =>
    disjoint_left.1 hAB (hRA.subset V hV (hUV hx)) (hUB hx)
  simp only [place, image_insert, image_union, image_place_of_forall_not_subset hRA',
    ite_eq_left (hUB.trans subset_union_right), union_insert]
  ext W
  simp only [mem_insert, mem_union]
  tauto

/-- A placement of `i ∉ C` above a node of a binary tree on `C` is a binary tree on `insert i C`. -/
theorem IsBinaryClusterTree.place {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U : Finset X} (hU : U ∈ R) :
    IsBinaryClusterTree univ (insert i C) (place R U i) := by
  induction hR generalizing U with
  | leaf x =>
    rw [mem_singleton] at hU
    subst hU
    exact isBinaryClusterTree_place_root (IsBinaryClusterTree.leaf (𝒞 := 𝒞) x) hi
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    rcases mem_insert.1 hU with rfl | hU
    · exact isBinaryClusterTree_place_root (.node hA hB hAB hRA hRB) hi
    · have hiA : i ∉ A := fun h => hi (mem_union_left _ h)
      have hiB : i ∉ B := fun h => hi (mem_union_right _ h)
      rcases mem_union.1 hU with hU | hU
      · rw [place_node_left hRA hRB hAB hU, ← insert_union]
        exact .node (mem_univ _) (mem_univ _) (disjoint_insert_left.2 ⟨hiB, hAB⟩)
          (ihA hiA hU) (isBinaryClusterTree_univ hRB)
      · rw [place_node_right hRA hRB hAB hU, ← union_insert]
        exact .node (mem_univ _) (mem_univ _) (disjoint_insert_right.2 ⟨hiA, hAB⟩)
          (isBinaryClusterTree_univ hRA) (ihB hiB hU)

/-- The placements of `i ∉ C` on a binary tree on `C` are binary trees on `insert i C`. -/
theorem IsBinaryClusterTree.of_mem_placements {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C)
    {P : Finset (Finset X)} (hP : P ∈ placements R i) :
    IsBinaryClusterTree univ (insert i C) P := by
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
  exact IsBinaryClusterTree.place hR hi hU

/-- Placing the species of a list one by one, each by `Place`, from the tree `R` on the species
`C`. -/
def greedyFrom (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset X × Finset (Finset X)
  | t, [] => t
  | (C, R), i :: rest => greedyFrom w (insert i C, placeBest w R C i) rest

/-- A round of the greedy search (Zhang, Mirarab 2022, Section 2, step (i)): starting from the tree
with the first species alone, place the others one by one, in the order of the list. -/
def greedyTree (w : QuartetTree X → ℝ) : List X → Finset (Finset X)
  | [] => ∅
  | x :: rest => (greedyFrom w ({x}, {{x}}) rest).2

omit [Fintype X] in
/-- The species after the first one of a list without repetitions, none of them in `C`, are not in
`C` with the first one added. -/
theorem forall_notMem_insert_of_nodup {i : X} {rest : List X} {C : Finset X}
    (hl : (i :: rest).Nodup) (hdisj : ∀ j ∈ i :: rest, j ∉ C) : ∀ j ∈ rest, j ∉ insert i C := by
  intro j hj hjC
  rcases mem_insert.1 hjC with rfl | hjC
  · exact (List.nodup_cons.1 hl).1 hj
  · exact hdisj j (List.mem_cons_of_mem _ hj) hjC

/-- Placing the species of a list, none of them already on the tree and none twice, gives a binary
tree on them and the species of the starting tree, given Theorem 3 of wASTRAL. -/
theorem IsBinaryClusterTree.greedyFrom (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {l : List X} (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C) :
    (AstralPro2.greedyFrom w (C, R) l).1 = C ∪ l.toFinset ∧
      IsBinaryClusterTree univ (C ∪ l.toFinset) (AstralPro2.greedyFrom w (C, R) l).2 := by
  induction l generalizing 𝒞 C R with
  | nil =>
    rw [List.toFinset_nil, union_empty]
    exact ⟨rfl, isBinaryClusterTree_univ hR⟩
  | cons i rest ih =>
    have hi : i ∉ C := hdisj i List.mem_cons_self
    have hP := IsBinaryClusterTree.of_mem_placements hR hi (hT3 w 𝒞 C R i hR hi).1
    rw [List.toFinset_cons, union_insert, ← insert_union]
    exact ih hP (List.nodup_cons.1 hl).2 (forall_notMem_insert_of_nodup hl hdisj)

/-- A round of the greedy search on an order of all the species gives a binary tree on all of
them, given Theorem 3 of wASTRAL. -/
theorem isBinaryClusterTree_greedyTree [Nonempty X] (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    IsBinaryClusterTree univ univ (greedyTree w l) := by
  cases l with
  | nil => exact absurd (hall (Classical.arbitrary X)) List.not_mem_nil
  | cons x rest =>
    have hdisj : ∀ j ∈ rest, j ∉ ({x} : Finset X) := fun j hj hjx =>
      (List.nodup_cons.1 hl).1 (mem_singleton.1 hjx ▸ hj)
    have h := (IsBinaryClusterTree.greedyFrom hT3 w (IsBinaryClusterTree.leaf (𝒞 := univ) x)
      (List.nodup_cons.1 hl).2 hdisj).2
    have hu : ({x} : Finset X) ∪ rest.toFinset = univ := eq_univ_iff_forall.2 fun y => by
      rcases List.mem_cons.1 (hall y) with rfl | hy
      · exact mem_union_left _ (mem_singleton_self _)
      · exact mem_union_right _ (List.mem_toFinset.2 hy)
    rw [hu] at h
    exact h

/-- The restriction of a tree, given by its clusters, to the species `C`: the nonempty traces of
its clusters on `C`. -/
def restrictTo (C : Finset X) (R : Finset (Finset X)) : Finset (Finset X) :=
  (R.image (· ∩ C)).filter Finset.Nonempty

omit [Fintype X] in
/-- A tree on `C`, restricted to `C`, is the tree. -/
theorem restrictTo_eq_self {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) : restrictTo C R = R := by
  ext W
  simp only [restrictTo, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨V, hV, rfl⟩, -⟩
    rwa [inter_eq_left.2 (hR.subset V hV)]
  · intro hW
    exact ⟨⟨W, hW, inter_eq_left.2 (hR.subset W hW)⟩, hR.nonempty W hW⟩

omit [Fintype X] in
/-- Placing a species outside `C₀` above a node of a tree does not change the restriction of the
tree to `C₀`. -/
theorem restrictTo_place_of_notMem {R : Finset (Finset X)} {U : Finset X} (hU : U ∈ R) {i : X}
    {C₀ : Finset X} (hi : i ∉ C₀) : restrictTo C₀ (place R U i) = restrictTo C₀ R := by
  have key : ∀ V : Finset X, (if U ⊆ V then insert i V else V) ∩ C₀ = V ∩ C₀ := fun V => by
    split_ifs
    · exact insert_inter_of_notMem hi
    · rfl
  ext W
  simp only [restrictTo, place, mem_filter, mem_image, mem_insert]
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, hne⟩
    refine ⟨?_, hne⟩
    rcases hP with rfl | rfl | ⟨V, hV, rfl⟩
    · rw [singleton_inter_of_notMem hi] at hne
      exact absurd hne not_nonempty_empty
    · exact ⟨_, hU, rfl⟩
    · exact ⟨V, hV, (key V).symm⟩
  · rintro ⟨⟨V, hV, rfl⟩, hne⟩
    exact ⟨⟨_, Or.inr (Or.inr ⟨V, hV, rfl⟩), key V⟩, hne⟩

omit [Fintype X] in
/-- A placement of `i ∉ C` on a tree on `C`, restricted to `C`, is the tree. -/
theorem restrictTo_place {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U : Finset X} (hU : U ∈ R) :
    restrictTo C (place R U i) = R := by
  rw [restrictTo_place_of_notMem hU hi, restrictTo_eq_self hR]

/-- Placing species outside `C₀ ⊆ C` onto a tree on `C`, given Theorem 3 of wASTRAL, does not
change the restriction of the tree to `C₀`. -/
theorem restrictTo_greedyFrom_of_subset (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {C₀ : Finset X} (hC₀ : C₀ ⊆ C) {l : List X} (hl : l.Nodup)
    (hdisj : ∀ i ∈ l, i ∉ C) :
    restrictTo C₀ (greedyFrom w (C, R) l).2 = restrictTo C₀ R := by
  induction l generalizing 𝒞 C R with
  | nil => rfl
  | cons i rest ih =>
    have hi : i ∉ C := hdisj i List.mem_cons_self
    have hmem := (hT3 w 𝒞 C R i hR hi).1
    have hP := IsBinaryClusterTree.of_mem_placements hR hi hmem
    obtain ⟨U, hU, hUe⟩ := mem_image.1 hmem
    change restrictTo C₀ (greedyFrom w (insert i C, placeBest w R C i) rest).2 = _
    rw [ih hP (hC₀.trans (subset_insert i C)) (List.nodup_cons.1 hl).2
      (forall_notMem_insert_of_nodup hl hdisj), ← hUe,
      restrictTo_place_of_notMem hU fun h => hi (hC₀ h)]

/-- **Placing species onto a backbone keeps the backbone** (Zhang, Mirarab 2022, Section 2,
feature (iii)): given Theorem 3 of wASTRAL, placing the species of a list, none of them on the
backbone tree `R₀` on `C₀`, gives a tree whose restriction to `C₀` is `R₀`. -/
theorem restrict_greedyFrom (hT3 : Theorem3 X) (w : QuartetTree X → ℝ) {𝒞 : Finset (Finset X)}
    {C₀ : Finset X} {R₀ : Finset (Finset X)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List X}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ := by
  rw [restrictTo_greedyFrom_of_subset hT3 w hR₀ Subset.rfl hl hdisj, restrictTo_eq_self hR₀]

end AstralPro2
