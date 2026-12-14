module

public import AstralPro2.Search.Greedy

/-!
# The super-tree of the partition trees

The two-step greedy tree search of ASTRAL-Pro 2 (Zhang, Mirarab 2022, Supplementary Material,
"Two-step greedy tree search") builds a backbone tree on some taxa `Y`, places every other taxon on
it, partitions those taxa by the branch of the backbone they are placed on, and places the taxa of
each partition onto a copy of the backbone, removing those placed on the wrong branches. Its step 5
reads: "compute the super-tree of all partition trees from step 4, as the partition trees are
compatible with each others and trivially define a unique super-tree".

The backbone is a binary tree `B` on `Y`, given by its clusters; the branch above a node `U` of `B`
carries the taxa `K U`, outside `Y` and disjoint from those of the other branches, and its partition
tree `T U` is a binary tree on `Y ∪ K U`. Each partition tree restricts to the backbone on `Y`, and
each of its taxa `x ∈ K U` sits, relative to the backbone, above `U`: the restriction of `T U` to
`insert x Y` is the placement `place B U x`.

* `IsBinaryClusterTree.restrictTo`, `restrictTo_restrictTo`: restricting a binary tree to a
  nonempty subset of its taxa gives a binary tree, and restrictions compose.
* `place_injOn`: distinct nodes give distinct placements.
* `IsBinaryClusterTree.exists_eq_place`: a binary tree on at least two taxa is a placement of any of
  its taxa onto its restriction to the others.
* `restrictTo_insert_place`: restricting a placement is placing onto the restriction.
* `existsUnique_supertree`: the partition trees define a unique super-tree, a binary tree on `Y`
  and all the taxa of the partitions whose restriction to the taxa of each partition tree is that
  tree. `existsUnique_supertree_of_nonempty` is the case where every branch carries a taxon, in
  which the restriction of the partition trees to `Y` follows from the placements.

The super-tree is built by grafting the partition trees one at a time (`exists_graft`): removing
the taxa of a partition tree one by one exhibits it as successive placements onto the backbone, and
the same placements onto the tree built so far keep its other restrictions. It is unique because a
cluster that meets `Y`, with trace `V` on `Y`, holds the partitions of the nodes strictly inside `V`
and no other taxa outside `Y ∪ K V`, so its trace on `Y ∪ K V` determines it, and a cluster that
misses `Y` lies inside one partition.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Restrictions -/

omit [Fintype X] in
/-- The clusters of the restriction of `R` to `C` are the nonempty traces of its clusters on `C`. -/
theorem mem_restrictTo {C W : Finset X} {R : Finset (Finset X)} :
    W ∈ restrictTo C R ↔ (∃ V ∈ R, V ∩ C = W) ∧ W.Nonempty := by
  simp only [restrictTo, mem_filter, mem_image]

omit [Fintype X] in
/-- Two sets of taxa with the same traces on the clusters of `R` give the same restriction. -/
theorem restrictTo_congr {C C' : Finset X} {R : Finset (Finset X)}
    (h : ∀ V ∈ R, V ∩ C = V ∩ C') : restrictTo C R = restrictTo C' R := by
  ext W
  simp only [mem_restrictTo]
  constructor
  · rintro ⟨⟨V, hV, rfl⟩, hne⟩
    exact ⟨⟨V, hV, (h V hV).symm⟩, hne⟩
  · rintro ⟨⟨V, hV, rfl⟩, hne⟩
    exact ⟨⟨V, hV, h V hV⟩, hne⟩

omit [Fintype X] in
/-- The restriction of a union of families of clusters is the union of their restrictions. -/
theorem restrictTo_union (C : Finset X) (R₁ R₂ : Finset (Finset X)) :
    restrictTo C (R₁ ∪ R₂) = restrictTo C R₁ ∪ restrictTo C R₂ := by
  simp only [restrictTo, image_union, filter_union]

omit [Fintype X] in
/-- A cluster that meets `C` contributes its trace to the restriction to `C`. -/
theorem restrictTo_insert_of_nonempty {C V : Finset X} (R : Finset (Finset X))
    (h : (V ∩ C).Nonempty) : restrictTo C (insert V R) = insert (V ∩ C) (restrictTo C R) := by
  simp only [restrictTo, image_insert, filter_insert, ite_eq_left h]

omit [Fintype X] in
/-- The restriction to `C` of clusters disjoint from `C` is empty. -/
theorem restrictTo_eq_empty {C : Finset X} {R : Finset (Finset X)}
    (h : ∀ V ∈ R, Disjoint V C) : restrictTo C R = ∅ := by
  ext W
  simp only [mem_restrictTo, notMem_empty, iff_false, not_and]
  rintro ⟨V, hV, rfl⟩
  rw [disjoint_iff_inter_eq_empty.1 (h V hV)]
  exact not_nonempty_empty

omit [Fintype X] in
/-- Restricting to `C` and then to `C' ⊆ C` is restricting to `C'`. -/
theorem restrictTo_restrictTo {C C' : Finset X} (h : C' ⊆ C) (R : Finset (Finset X)) :
    restrictTo C' (restrictTo C R) = restrictTo C' R := by
  ext W
  simp only [mem_restrictTo]
  constructor
  · rintro ⟨⟨_, ⟨⟨V, hV, rfl⟩, -⟩, rfl⟩, hne⟩
    exact ⟨⟨V, hV, by rw [inter_assoc, inter_eq_right.2 h]⟩, hne⟩
  · rintro ⟨⟨V, hV, rfl⟩, hne⟩
    exact ⟨⟨V ∩ C, ⟨⟨V, hV, rfl⟩, hne.mono (inter_subset_inter_left h)⟩,
      by rw [inter_assoc, inter_eq_right.2 h]⟩, hne⟩

omit [Fintype X] in
/-- The trace on `C'` of a set `V ⊆ A` is its trace on `C' ∩ A`. -/
private theorem inter_eq_inter_inter_of_subset {V A : Finset X} (C' : Finset X) (h : V ⊆ A) :
    V ∩ C' = V ∩ (C' ∩ A) := by
  rw [inter_comm C' A, ← inter_assoc, inter_eq_left.2 h]

omit [Fintype X] in
/-- The restriction of a tree with root `A ∪ B` to a nonempty `C' ⊆ A ∪ B`. -/
private theorem restrictTo_node {A B C' : Finset X}
    {RA RB : Finset (Finset X)} (hC' : C' ⊆ A ∪ B) (hne : C'.Nonempty) :
    restrictTo C' (insert (A ∪ B) (RA ∪ RB)) = insert C' (restrictTo C' RA ∪ restrictTo C' RB) := by
  rw [restrictTo_insert_of_nonempty _ (by rwa [inter_eq_right.2 hC']), inter_eq_right.2 hC',
    restrictTo_union]

/-- **Restriction of a binary tree**: the restriction of a binary tree on `C` to a nonempty
`C' ⊆ C` is a binary tree on `C'`. -/
theorem IsBinaryClusterTree.restrictTo {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) {C' : Finset X} (hC' : C' ⊆ C)
    (hne : C'.Nonempty) : IsBinaryClusterTree univ C' (AstralPro2.restrictTo C' R) := by
  induction h generalizing C' with
  | leaf x =>
    obtain rfl : C' = {x} := (subset_singleton_iff.1 hC').resolve_left hne.ne_empty
    rw [restrictTo_eq_self (.leaf (𝒞 := univ) x)]
    exact .leaf x
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    rw [restrictTo_node hC' hne]
    by_cases hCA : C' ⊆ A
    · rw [restrictTo_eq_empty (R := RB) fun V hV =>
          disjoint_of_subset_right hCA (disjoint_of_subset_left (hRB.subset V hV) hAB.symm),
        union_empty, insert_eq_of_mem (mem_restrictTo.2 ⟨⟨A, hRA.self_mem, inter_eq_right.2 hCA⟩,
          hne⟩)]
      exact ihA hCA hne
    by_cases hCB : C' ⊆ B
    · rw [restrictTo_eq_empty (R := RA) fun V hV =>
          disjoint_of_subset_right hCB (disjoint_of_subset_left (hRA.subset V hV) hAB),
        empty_union, insert_eq_of_mem (mem_restrictTo.2 ⟨⟨B, hRB.self_mem, inter_eq_right.2 hCB⟩,
          hne⟩)]
      exact ihB hCB hne
    have hA' : (C' ∩ A).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      refine hCB fun y hy => (mem_union.1 (hC' hy)).resolve_left fun hyA => ?_
      have : y ∈ C' ∩ A := mem_inter.2 ⟨hy, hyA⟩
      rw [h] at this
      exact notMem_empty y this
    have hB' : (C' ∩ B).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      refine hCA fun y hy => (mem_union.1 (hC' hy)).resolve_right fun hyB => ?_
      have : y ∈ C' ∩ B := mem_inter.2 ⟨hy, hyB⟩
      rw [h] at this
      exact notMem_empty y this
    have hCe : C' ∩ A ∪ C' ∩ B = C' := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hC']
    rw [restrictTo_congr fun V hV => inter_eq_inter_inter_of_subset C' (hRA.subset V hV),
      restrictTo_congr (R := RB) fun V hV => inter_eq_inter_inter_of_subset C' (hRB.subset V hV)]
    have := IsBinaryClusterTree.node (mem_univ (C' ∩ A)) (mem_univ (C' ∩ B))
      (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hAB))
      (ihA inter_subset_right hA') (ihB inter_subset_right hB')
    rwa [hCe] at this

/-! ### Placements -/

omit [Fintype X] in
/-- **Distinct nodes give distinct placements**: placing `i ∉ C` above two nodes of a binary tree
on `C` gives the same tree only when the nodes are the same. -/
theorem place_injOn {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U U' : Finset X} (hU : U ∈ R)
    (hU' : U' ∈ R) (h : place R U i = place R U' i) : U = U' := by
  have hxR : ∀ V ∈ R, i ∉ V := fun V hV hiV => hi (hR.subset V hV hiV)
  have key : ∀ {U U'}, U ∈ R → U' ∈ R → place R U i = place R U' i → U' ⊆ U := by
    intro U U' hU hU' h
    have hmem : insert i U ∈ place R U' i := by
      rw [← h]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨U, hU, ite_eq_left Subset.rfl⟩))
    simp only [place, mem_insert, mem_image] at hmem
    rcases hmem with hmem | hmem | ⟨V, hV, hmem⟩
    · obtain ⟨y, hy⟩ := hR.nonempty U hU
      have : y ∈ ({i} : Finset X) := hmem ▸ mem_insert_of_mem hy
      rw [mem_singleton] at this
      exact absurd (this ▸ hy) (hxR U hU)
    · exact absurd (hmem ▸ mem_insert_self i U) (hxR U' hU')
    · split_ifs at hmem with hUV
      · have : V = U := by rw [← erase_insert (hxR V hV), hmem, erase_insert (hxR U hU)]
        exact this ▸ hUV
      · exact absurd (hmem ▸ mem_insert_self i U) (hxR V hV)
  exact subset_antisymm (key hU' hU h.symm) (key hU hU' h)

omit [Fintype X] in
/-- **Restricting a placement**: in a laminar family `S` of clusters without `x`, placing `x` above
`W` and restricting to `insert x C` is placing `x` above the trace of `W` on the restriction to `C`,
when that trace is nonempty. -/
theorem restrictTo_insert_place {S : Finset (Finset X)}
    (hS : ∀ V ∈ S, ∀ V' ∈ S, V ⊆ V' ∨ V' ⊆ V ∨ Disjoint V V') {W C : Finset X} (hW : W ∈ S)
    (hWC : (W ∩ C).Nonempty) {x : X} (hxS : ∀ V ∈ S, x ∉ V) :
    restrictTo (insert x C) (place S W x) = place (restrictTo C S) (W ∩ C) x := by
  have hins : ∀ V : Finset X, insert x V ∩ insert x C = insert x (V ∩ C) := fun V =>
    (insert_inter_distrib V C x).symm
  have hnot : ∀ V ∈ S, V ∩ insert x C = V ∩ C := fun V hV => inter_insert_of_notMem (hxS V hV)
  have hsx : ({x} : Finset X) ∩ insert x C = {x} := singleton_inter_of_mem (mem_insert_self x C)
  have key : ∀ V ∈ S, ¬ W ⊆ V → W ∩ C ⊆ V ∩ C → V ∩ C = W ∩ C := by
    intro V hV hWV hsub
    rcases hS V hV W hW with hVW | hWV' | hdisj
    · exact subset_antisymm (inter_subset_inter_right hVW) hsub
    · exact absurd hWV' hWV
    · obtain ⟨y, hy⟩ := hWC
      have hyV := (mem_inter.1 (hsub hy)).1
      exact absurd hyV (disjoint_right.1 hdisj (mem_inter.1 hy).1)
  ext D
  constructor
  · intro hD
    obtain ⟨⟨P, hP, rfl⟩, hne⟩ := mem_restrictTo.1 hD
    simp only [place, mem_insert, mem_image] at hP ⊢
    rcases hP with rfl | rfl | ⟨V, hV, rfl⟩
    · exact Or.inl hsx
    · exact Or.inr (Or.inl (hnot _ hW))
    · by_cases hWV : W ⊆ V
      · rw [ite_eq_left hWV, hins]
        refine Or.inr (Or.inr ⟨V ∩ C, mem_restrictTo.2 ⟨⟨V, hV, rfl⟩,
          hWC.mono (inter_subset_inter_right hWV)⟩, ?_⟩)
        rw [ite_eq_left (inter_subset_inter_right hWV)]
      · rw [ite_eq_right hWV, hnot V hV] at hne ⊢
        by_cases hsub : W ∩ C ⊆ V ∩ C
        · exact Or.inr (Or.inl (key V hV hWV hsub))
        · exact Or.inr (Or.inr ⟨V ∩ C, mem_restrictTo.2 ⟨⟨V, hV, rfl⟩, hne⟩, ite_eq_right hsub⟩)
  · intro hD
    simp only [place, mem_insert, mem_image] at hD
    rw [mem_restrictTo]
    simp only [place, mem_insert, mem_image]
    rcases hD with rfl | rfl | ⟨_, hV', rfl⟩
    · exact ⟨⟨{x}, Or.inl rfl, hsx⟩, singleton_nonempty x⟩
    · exact ⟨⟨W, Or.inr (Or.inl rfl), hnot W hW⟩, hWC⟩
    · obtain ⟨⟨V, hV, rfl⟩, hne⟩ := mem_restrictTo.1 hV'
      by_cases hsub : W ∩ C ⊆ V ∩ C
      · rw [ite_eq_left hsub]
        refine ⟨?_, insert_nonempty _ _⟩
        by_cases hWV : W ⊆ V
        · exact ⟨insert x V, Or.inr (Or.inr ⟨V, hV, ite_eq_left hWV⟩), hins V⟩
        · rw [key V hV hWV hsub]
          exact ⟨insert x W, Or.inr (Or.inr ⟨W, hW, ite_eq_left Subset.rfl⟩), hins W⟩
      · have hWV : ¬ W ⊆ V := fun h => hsub (inter_subset_inter_right h)
        rw [ite_eq_right hsub]
        exact ⟨⟨V, Or.inr (Or.inr ⟨V, hV, ite_eq_right hWV⟩), hnot V hV⟩, hne⟩

omit [Fintype X] in
/-- A binary tree on one taxon is the leaf. -/
theorem IsBinaryClusterTree.eq_singleton {𝒞 : Finset (Finset X)} {x : X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 {x} R) : R = {{x}} := by
  ext V
  rw [mem_singleton]
  constructor
  · intro hV
    exact (subset_singleton_iff.1 (h.subset V hV)).resolve_left (h.nonempty V hV).ne_empty
  · rintro rfl
    exact h.self_mem

/-- The step of `IsBinaryClusterTree.exists_eq_place` at a root whose left child `A` contains the
taxon. -/
private theorem exists_eq_place_node {𝒞 : Finset (Finset X)} {A B : Finset X}
    {RA RB : Finset (Finset X)} (hRA : IsBinaryClusterTree 𝒞 A RA)
    (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B) {x : X} (hx : x ∈ A)
    (ih : A ≠ {x} → ∃ W ∈ restrictTo (A.erase x) RA,
      RA = place (restrictTo (A.erase x) RA) W x) :
    ∃ W ∈ restrictTo ((A ∪ B).erase x) (insert (A ∪ B) (RA ∪ RB)),
      insert (A ∪ B) (RA ∪ RB) =
        place (restrictTo ((A ∪ B).erase x) (insert (A ∪ B) (RA ∪ RB))) W x := by
  have hxB : x ∉ B := disjoint_left.1 hAB hx
  have hBne := hRB.nonempty B hRB.self_mem
  rw [erase_union_distrib, erase_eq_of_notMem hxB]
  have hRBr : restrictTo (A.erase x ∪ B) RB = RB := by
    rw [restrictTo_congr (C' := B) fun V hV => ?_, restrictTo_eq_self hRB]
    rw [inter_eq_left.2 ((hRB.subset V hV).trans subset_union_right),
      inter_eq_left.2 (hRB.subset V hV)]
  have hRAr : restrictTo (A.erase x ∪ B) RA = restrictTo (A.erase x) RA :=
    restrictTo_congr fun V hV => by
      ext y
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hy, hy' | hy'⟩
        · exact ⟨hy, hy'⟩
        · exact absurd hy' (disjoint_left.1 hAB (hRA.subset V hV hy))
      · rintro ⟨hy, hy'⟩
        exact ⟨hy, Or.inl hy'⟩
  have hsub : A.erase x ∪ B ⊆ A ∪ B := union_subset_union (erase_subset x A) Subset.rfl
  have hne' : ((A ∪ B) ∩ (A.erase x ∪ B)).Nonempty := by
    rw [inter_eq_right.2 hsub]
    exact hBne.mono subset_union_right
  rw [restrictTo_insert_of_nonempty _ hne', restrictTo_union, hRAr, hRBr, inter_eq_right.2 hsub]
  by_cases hA : A = {x}
  · subst hA
    rw [IsBinaryClusterTree.eq_singleton hRA, erase_singleton, empty_union,
      restrictTo_eq_empty fun V _ => disjoint_empty_right V, empty_union,
      insert_eq_of_mem hRB.self_mem]
    exact ⟨B, hRB.self_mem, (place_root hRB x).symm⟩
  · obtain ⟨W, hW, hRAe⟩ := ih hA
    have hne : (A.erase x).Nonempty := (erase_nonempty hx).2 ((nontrivial_iff_ne_singleton hx).2 hA)
    have hRA' := IsBinaryClusterTree.restrictTo hRA (erase_subset x A) hne
    refine ⟨W, mem_insert_of_mem (mem_union_left _ hW), ?_⟩
    rw [place_node_left hRA' (isBinaryClusterTree_univ hRB)
      (disjoint_of_subset_left (erase_subset x A) hAB) hW x, insert_erase hx, ← hRAe]

/-- **Removing a taxon from a binary tree**: a binary tree on at least two taxa is the placement of
any of its taxa `x` above a node of its restriction to the other taxa. -/
theorem IsBinaryClusterTree.exists_eq_place {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) {x : X} (hx : x ∈ C)
    (hC : C ≠ {x}) :
    ∃ W ∈ AstralPro2.restrictTo (C.erase x) R,
      R = External.ZhangMirarab2022.place (AstralPro2.restrictTo (C.erase x) R) W x := by
  induction h with
  | leaf y =>
    rw [mem_singleton] at hx
    subst hx
    exact absurd rfl hC
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    rcases mem_union.1 hx with hxA | hxB
    · exact exists_eq_place_node hRA hRB hAB hxA (ihA hxA)
    · have := exists_eq_place_node hRB hRA hAB.symm hxB (ihB hxB)
      rwa [union_comm B A, union_comm RB RA] at this

/-! ### Existence -/

/-- **Grafting a tree onto a tree**: given a binary tree `S₀` on `C ⊇ Y` and a binary tree `T` on
`Y ∪ K`, with `K` disjoint from `C`, that agree on `Y`, some binary tree on `C ∪ K` restricts to
`S₀` on `C` and to `T` on `Y ∪ K`. -/
theorem exists_graft {C Y K : Finset X} {S₀ T : Finset (Finset X)}
    (hS₀ : IsBinaryClusterTree univ C S₀) (hYC : Y ⊆ C) (hY : Y.Nonempty) (hKC : Disjoint K C)
    (hT : IsBinaryClusterTree univ (Y ∪ K) T) (hTY : restrictTo Y T = restrictTo Y S₀) :
    ∃ S, IsBinaryClusterTree univ (C ∪ K) S ∧ restrictTo C S = S₀ ∧
      restrictTo (Y ∪ K) S = T := by
  induction K using Finset.induction_on generalizing T with
  | empty =>
    simp only [union_empty] at hT ⊢
    refine ⟨S₀, hS₀, restrictTo_eq_self hS₀, ?_⟩
    rw [← hTY, restrictTo_eq_self hT]
  | insert x K hxK ih =>
    have hxC : x ∉ C := disjoint_left.1 hKC (mem_insert_self x K)
    have hxYK : x ∉ Y ∪ K := fun h =>
      (mem_union.1 h).elim (fun h => hxC (hYC h)) fun h => hxK h
    have hxCK : x ∉ C ∪ K := fun h =>
      (mem_union.1 h).elim (fun h => hxC h) fun h => hxK h
    simp only [union_insert] at hT ⊢
    have hT₀ := IsBinaryClusterTree.restrictTo hT (subset_insert x (Y ∪ K))
      (hY.mono subset_union_left)
    have hT₀Y : restrictTo Y (restrictTo (Y ∪ K) T) = restrictTo Y S₀ := by
      rw [restrictTo_restrictTo subset_union_left, hTY]
    obtain ⟨S₁, hS₁, hS₁C, hS₁T⟩ :=
      ih (disjoint_of_subset_left (subset_insert x K) hKC) hT₀ hT₀Y
    have hne : insert x (Y ∪ K) ≠ {x} := by
      intro h
      obtain ⟨y, hy⟩ := hY
      have : y ∈ ({x} : Finset X) := h ▸ mem_insert_of_mem (mem_union_left _ hy)
      rw [mem_singleton] at this
      exact hxC (hYC (this ▸ hy))
    obtain ⟨W₀, hW₀, hTe⟩ := IsBinaryClusterTree.exists_eq_place hT (mem_insert_self x _) hne
    rw [erase_insert hxYK] at hW₀ hTe
    rw [← hS₁T] at hW₀
    obtain ⟨⟨W, hW, hWe⟩, hWne⟩ := mem_restrictTo.1 hW₀
    have hxS₁ : ∀ V ∈ S₁, x ∉ V := fun V hV hxV => hxCK (hS₁.subset V hV hxV)
    refine ⟨place S₁ W x, ?_, ?_, ?_⟩
    · exact IsBinaryClusterTree.place hS₁ hxCK hW
    · rw [restrictTo_place_of_notMem hW hxC, hS₁C]
    · rw [restrictTo_insert_place hS₁.laminar hW (hWe ▸ hWne) hxS₁, hS₁T, hWe, ← hTe]

/-- The partition trees of the branches in `P ⊆ B` have a super-tree, which restricts to the
backbone on `Y`. -/
private theorem exists_supertree_of_subset {𝒞 : Finset (Finset X)} {Y : Finset X}
    {B : Finset (Finset X)} (hB : IsBinaryClusterTree 𝒞 Y B) (K : Finset X → Finset X)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y)
    (hK : ∀ U ∈ B, ∀ U' ∈ B, U ≠ U' → Disjoint (K U) (K U'))
    (T : Finset X → Finset (Finset X)) (hT : ∀ U ∈ B, IsBinaryClusterTree univ (Y ∪ K U) (T U))
    (hTY : ∀ U ∈ B, restrictTo Y (T U) = B) {P : Finset (Finset X)} (hP : P ⊆ B) :
    ∃ S, IsBinaryClusterTree univ (Y ∪ P.biUnion K) S ∧ restrictTo Y S = B ∧
      ∀ U ∈ P, restrictTo (Y ∪ K U) S = T U := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨B, ?_, restrictTo_eq_self hB, fun U hU => absurd hU (notMem_empty U)⟩
    rw [biUnion_empty, union_empty]
    exact isBinaryClusterTree_univ hB
  | insert U P hUP ih =>
    have hUB : U ∈ B := hP (mem_insert_self U P)
    obtain ⟨S₀, hS₀, hS₀Y, hS₀T⟩ := ih ((subset_insert U P).trans hP)
    have hdisj : Disjoint (K U) (Y ∪ P.biUnion K) := by
      rw [disjoint_union_right, disjoint_biUnion_right]
      exact ⟨hKY U hUB, fun U' hU' =>
        hK U hUB U' (hP (mem_insert_of_mem hU')) fun h => hUP (h ▸ hU')⟩
    obtain ⟨S, hS, hSC, hSU⟩ := exists_graft hS₀ subset_union_left (hB.nonempty Y hB.self_mem)
      hdisj (hT U hUB) (by rw [hTY U hUB, hS₀Y])
    refine ⟨S, ?_, ?_, ?_⟩
    · have he : Y ∪ (insert U P).biUnion K = Y ∪ P.biUnion K ∪ K U := by
        rw [biUnion_insert]
        ac_rfl
      rw [he]
      exact hS
    · rw [← restrictTo_restrictTo (subset_union_left : Y ⊆ Y ∪ P.biUnion K) S, hSC, hS₀Y]
    · intro U' hU'
      rcases mem_insert.1 hU' with rfl | hU'
      · exact hSU
      · have hsub : Y ∪ K U' ⊆ Y ∪ P.biUnion K :=
          union_subset_union Subset.rfl (subset_biUnion_of_mem K hU')
        rw [← restrictTo_restrictTo hsub S, hSC, hS₀T U' hU']

/-! ### Uniqueness -/

omit [Fintype X] in
/-- A cluster `insert x W` of the placement of `x ∉ Y` above `U`, with `∅ ≠ W ⊆ Y`, has `U ⊆ W`. -/
private theorem subset_of_insert_mem_place {𝒞 : Finset (Finset X)} {Y : Finset X}
    {B : Finset (Finset X)} (hB : IsBinaryClusterTree 𝒞 Y B) {U W : Finset X} {x : X}
    (hU : U ∈ B) (hx : x ∉ Y) (hWY : W ⊆ Y) (hW : W.Nonempty)
    (h : insert x W ∈ place B U x) : U ⊆ W := by
  have hxW : x ∉ W := fun h => hx (hWY h)
  simp only [place, mem_insert, mem_image] at h
  rcases h with h | h | ⟨V, hV, h⟩
  · obtain ⟨y, hy⟩ := hW
    have : y ∈ ({x} : Finset X) := h ▸ mem_insert_of_mem hy
    rw [mem_singleton] at this
    exact absurd (this ▸ hy) hxW
  · exact absurd (h ▸ mem_insert_self x W) fun h' => hx (hB.subset U hU h')
  · split_ifs at h with hUV
    · have hxV : x ∉ V := fun h' => hx (hB.subset V hV h')
      have : V = W := by rw [← erase_insert hxV, h, erase_insert hxW]
      exact this ▸ hUV
    · exact absurd (h ▸ mem_insert_self x W) fun h' => hx (hB.subset V hV h')

omit [Fintype X] in
/-- A cluster `W ⊆ Y` of the placement of `x ∉ Y` above `U` does not strictly contain `U`. -/
private theorem not_ssubset_of_mem_place {Y : Finset X}
    {B : Finset (Finset X)} {U W : Finset X} {x : X} (hx : x ∉ Y) (hWY : W ⊆ Y)
    (h : W ∈ place B U x) : ¬ U ⊂ W := by
  intro hUW
  have hxW : x ∉ W := fun h => hx (hWY h)
  simp only [place, mem_insert, mem_image] at h
  rcases h with rfl | rfl | ⟨V, hV, h⟩
  · exact hxW (mem_singleton_self x)
  · exact ssubset_irrefl _ hUW
  · split_ifs at h with hUV
    · exact hxW (h ▸ mem_insert_self x V)
    · exact hUV (h ▸ hUW.subset)

variable {𝒞 : Finset (Finset X)} {Y : Finset X} {B : Finset (Finset X)} {K : Finset X → Finset X}
  {S : Finset (Finset X)}

omit [Fintype X] in
/-- In a tree whose restriction to `insert x Y`, for `x ∈ K U`, is the placement of `x` above `U`,
a cluster containing `x` and meeting `Y` contains `U`. -/
private theorem subset_inter_of_mem (hB : IsBinaryClusterTree 𝒞 Y B)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y)
    (hSx : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S = place B U x) {D : Finset X}
    (hD : D ∈ S) {U : Finset X} (hU : U ∈ B) {x : X} (hx : x ∈ K U) (hxD : x ∈ D)
    (hDY : (D ∩ Y).Nonempty) : U ⊆ D ∩ Y := by
  have hmem : D ∩ insert x Y ∈ restrictTo (insert x Y) S :=
    mem_restrictTo.2 ⟨⟨D, hD, rfl⟩, ⟨x, mem_inter.2 ⟨hxD, mem_insert_self x Y⟩⟩⟩
  rw [hSx U hU x hx, inter_insert_of_mem hxD] at hmem
  exact subset_of_insert_mem_place hB hU (disjoint_left.1 (hKY U hU) hx) inter_subset_right hDY
    hmem

omit [Fintype X] in
/-- In a tree whose restriction to `insert x Y`, for `x ∈ K U`, is the placement of `x` above `U`,
a cluster whose trace on `Y` strictly contains `U` contains `x`. -/
private theorem mem_of_ssubset_inter (hKY : ∀ U ∈ B, Disjoint (K U) Y)
    (hSx : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S = place B U x) {D : Finset X}
    (hD : D ∈ S) {U : Finset X} (hU : U ∈ B) {x : X} (hx : x ∈ K U) (hUD : U ⊂ D ∩ Y) :
    x ∈ D := by
  by_contra hxD
  have hne : (D ∩ Y).Nonempty := by
    obtain ⟨y, hy, -⟩ := exists_of_ssubset hUD
    exact ⟨y, hy⟩
  have hmem : D ∩ insert x Y ∈ restrictTo (insert x Y) S :=
    mem_restrictTo.2 ⟨⟨D, hD, rfl⟩, by rw [inter_insert_of_notMem hxD]; exact hne⟩
  rw [hSx U hU x hx, inter_insert_of_notMem hxD] at hmem
  exact not_ssubset_of_mem_place (disjoint_left.1 (hKY U hU) hx) inter_subset_right hmem hUD

/-- A cluster `D` meeting `Y` contains a taxon `z` outside `Y` and `K (D ∩ Y)` exactly when `z` is
in the partition of a node strictly inside `D ∩ Y`. -/
private theorem mem_iff_exists_ssubset (hB : IsBinaryClusterTree 𝒞 Y B)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y) (hS : IsBinaryClusterTree univ (Y ∪ B.biUnion K) S)
    (hSx : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S = place B U x) {D : Finset X}
    (hD : D ∈ S) (hDY : (D ∩ Y).Nonempty) {z : X} (hz : z ∉ Y ∪ K (D ∩ Y)) :
    z ∈ D ↔ ∃ U ∈ B, z ∈ K U ∧ U ⊂ D ∩ Y := by
  constructor
  · intro hzD
    rcases mem_union.1 (hS.subset D hD hzD) with hzY | hzK
    · exact absurd (mem_union_left _ hzY) hz
    · obtain ⟨U, hU, hzU⟩ := mem_biUnion.1 hzK
      refine ⟨U, hU, hzU, ssubset_of_subset_of_ne
        (subset_inter_of_mem hB hKY hSx hD hU hzU hzD hDY) ?_⟩
      rintro rfl
      exact hz (mem_union_right _ hzU)
  · rintro ⟨U, hU, hzU, hUD⟩
    exact mem_of_ssubset_inter hKY hSx hD hU hzU hUD

/-- A cluster missing `Y` that contains a taxon of the partition `K U` lies inside `K U`: the
smallest cluster `E` containing it and meeting `Y` has `E ∩ Y = U`. -/
private theorem subset_of_inter_eq_empty (hB : IsBinaryClusterTree 𝒞 Y B)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y) (hS : IsBinaryClusterTree univ (Y ∪ B.biUnion K) S)
    (hSx : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S = place B U x) {D : Finset X}
    (hD : D ∈ S) (hDY : D ∩ Y = ∅) {U : Finset X} (hU : U ∈ B) {x : X} (hx : x ∈ K U)
    (hxD : x ∈ D) : D ⊆ K U := by
  have hY := hB.nonempty Y hB.self_mem
  obtain ⟨E, hEF, hEmin⟩ := exists_min_image (S.filter fun E => D ⊆ E ∧ (E ∩ Y).Nonempty) card
    ⟨_, mem_filter.2 ⟨hS.self_mem, hS.subset D hD,
      by rw [inter_eq_right.2 subset_union_left]; exact hY⟩⟩
  obtain ⟨hE, hDE, hEY⟩ := mem_filter.1 hEF
  have key : ∀ U ∈ B, ∀ x ∈ K U, x ∈ D → E ∩ Y = U := by
    intro U hU x hx hxD
    have hxY : x ∉ Y := disjoint_left.1 (hKY U hU) hx
    refine subset_antisymm ?_ (subset_inter_of_mem hB hKY hSx hE hU hx (hDE hxD) hEY)
    have hG : insert x U ∈ restrictTo (insert x Y) S := by
      rw [hSx U hU x hx]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨U, hU, ite_eq_left Subset.rfl⟩))
    obtain ⟨⟨G, hG, hGe⟩, -⟩ := mem_restrictTo.1 hG
    have hxG : x ∈ G := (mem_inter.1 (hGe ▸ mem_insert_self x U : x ∈ G ∩ insert x Y)).1
    have hGY : G ∩ Y = U := by
      calc G ∩ Y = G ∩ insert x Y ∩ Y := by
            rw [inter_assoc, insert_inter_of_notMem hxY, inter_self]
        _ = U := by rw [hGe, insert_inter_of_notMem hxY, inter_eq_left.2 (hB.subset U hU)]
    have hDG : D ⊆ G := by
      rcases hS.laminar D hD G hG with h | h | h
      · exact h
      · obtain ⟨y, hy⟩ := hB.nonempty U hU
        have : y ∈ D ∩ Y := by
          rw [← hGY] at hy
          exact mem_inter.2 ⟨h (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩
        rw [hDY] at this
        exact absurd this (notMem_empty y)
      · exact absurd hxG (disjoint_left.1 h hxD)
    have hGF : G ∈ S.filter fun E => D ⊆ E ∧ (E ∩ Y).Nonempty :=
      mem_filter.2 ⟨hG, hDG, hGY ▸ hB.nonempty U hU⟩
    have hEG : E ⊆ G := by
      rcases hS.laminar E hE G hG with h | h | h
      · exact h
      · exact (eq_of_subset_of_card_le h (hEmin G hGF)).symm ▸ Subset.rfl
      · exact absurd hxG (disjoint_left.1 h (hDE hxD))
    exact hGY ▸ inter_subset_inter_right hEG
  intro z hzD
  have hzY : z ∉ Y := fun h => by
    have : z ∈ D ∩ Y := mem_inter.2 ⟨hzD, h⟩
    rw [hDY] at this
    exact notMem_empty z this
  obtain ⟨U', hU', hzU'⟩ := mem_biUnion.1 ((mem_union.1 (hS.subset D hD hzD)).resolve_left hzY)
  have : U' = U := (key U' hU' z hzU' hzD).symm.trans (key U hU x hx hxD)
  exact this ▸ hzU'

omit [Fintype X] in
/-- The trace on `Y` of a set is that of its trace on any `C ⊇ Y`. -/
private theorem inter_inter_of_subset {Y C : Finset X} (D : Finset X) (h : Y ⊆ C) :
    D ∩ C ∩ Y = D ∩ Y := by
  rw [inter_assoc, inter_eq_right.2 h]

/-- Two trees with the properties of the super-tree that agree on the taxa of each partition tree:
the clusters of the first are clusters of the second. -/
private theorem subset_of_restrictTo_eq (hB : IsBinaryClusterTree 𝒞 Y B)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y) {S₁ S₂ : Finset (Finset X)}
    (h₁ : IsBinaryClusterTree univ (Y ∪ B.biUnion K) S₁)
    (h₂ : IsBinaryClusterTree univ (Y ∪ B.biUnion K) S₂) (h₁Y : restrictTo Y S₁ = B)
    (h₁x : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S₁ = place B U x)
    (h₂x : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S₂ = place B U x)
    (h12 : ∀ U ∈ B, restrictTo (Y ∪ K U) S₁ = restrictTo (Y ∪ K U) S₂) : S₁ ⊆ S₂ := by
  intro D hD
  by_cases hDY : (D ∩ Y).Nonempty
  · have hV : D ∩ Y ∈ B := h₁Y ▸ mem_restrictTo.2 ⟨⟨D, hD, rfl⟩, hDY⟩
    have hmem : D ∩ (Y ∪ K (D ∩ Y)) ∈ restrictTo (Y ∪ K (D ∩ Y)) S₂ := by
      rw [← h12 _ hV]
      exact mem_restrictTo.2 ⟨⟨D, hD, rfl⟩, hDY.mono (inter_subset_inter_left subset_union_left)⟩
    obtain ⟨⟨E, hE, hEe⟩, -⟩ := mem_restrictTo.1 hmem
    have hEY : E ∩ Y = D ∩ Y := by
      rw [← inter_inter_of_subset E (subset_union_left : Y ⊆ Y ∪ K (D ∩ Y)), hEe,
        inter_inter_of_subset D subset_union_left]
    have hED : E = D := by
      ext z
      by_cases hz : z ∈ Y ∪ K (D ∩ Y)
      · have h := Finset.ext_iff.1 hEe z
        simp only [mem_inter, hz, and_true] at h
        exact h
      · have hz' : z ∉ Y ∪ K (E ∩ Y) := hEY ▸ hz
        rw [mem_iff_exists_ssubset hB hKY h₂ h₂x hE (hEY ▸ hDY) hz',
          mem_iff_exists_ssubset hB hKY h₁ h₁x hD hDY hz, hEY]
    exact hED ▸ hE
  · rw [not_nonempty_iff_eq_empty] at hDY
    obtain ⟨x, hxD⟩ := h₁.nonempty D hD
    have hxY : x ∉ Y := fun h => by
      have : x ∈ D ∩ Y := mem_inter.2 ⟨hxD, h⟩
      rw [hDY] at this
      exact notMem_empty x this
    obtain ⟨U, hU, hxU⟩ :=
      mem_biUnion.1 ((mem_union.1 (h₁.subset D hD hxD)).resolve_left hxY)
    have hDU := subset_of_inter_eq_empty hB hKY h₁ h₁x hD hDY hU hxU hxD
    have hmem : D ∈ restrictTo (Y ∪ K U) S₂ := by
      rw [← h12 U hU]
      exact mem_restrictTo.2 ⟨⟨D, hD, inter_eq_left.2 (hDU.trans subset_union_right)⟩, ⟨x, hxD⟩⟩
    obtain ⟨⟨E, hE, hEe⟩, -⟩ := mem_restrictTo.1 hmem
    have hEY : E ∩ Y = ∅ := by
      rw [← inter_inter_of_subset E (subset_union_left : Y ⊆ Y ∪ K U), hEe, hDY]
    have hxE : x ∈ E := (mem_inter.1 (hEe ▸ hxD : x ∈ E ∩ (Y ∪ K U))).1
    have hEU := subset_of_inter_eq_empty hB hKY h₂ h₂x hE hEY hU hxU hxE
    have hED : E = D := by rw [← hEe, inter_eq_left.2 (hEU.trans subset_union_right)]
    exact hED ▸ hE

/-! ### The super-tree -/

/-- **The partition trees define a unique super-tree** (Zhang, Mirarab 2022, Supplementary
Material, two-step greedy tree search, step 5: "compute the super-tree of all partition trees from
step 4, as the partition trees are compatible with each others and trivially define a unique
super-tree"). Let `B` be a binary backbone tree on the taxa `Y`, and for each node `U` of `B` let
`K U` be the taxa of the branch above `U`, outside `Y` and disjoint from those of the other
branches, and `T U` its partition tree: a binary tree on `Y ∪ K U` that restricts to `B` on `Y`
and in which each `x ∈ K U` sits above `U` relative to the backbone. Then exactly one binary tree
on `Y` and all the taxa of the partitions restricts to `T U` on the taxa of each partition tree. -/
theorem existsUnique_supertree {𝒞 : Finset (Finset X)} {Y : Finset X} {B : Finset (Finset X)}
    (hB : IsBinaryClusterTree 𝒞 Y B) (K : Finset X → Finset X)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y)
    (hK : ∀ U ∈ B, ∀ U' ∈ B, U ≠ U' → Disjoint (K U) (K U'))
    (T : Finset X → Finset (Finset X)) (hT : ∀ U ∈ B, IsBinaryClusterTree univ (Y ∪ K U) (T U))
    (hTY : ∀ U ∈ B, restrictTo Y (T U) = B)
    (hpos : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) (T U) = place B U x) :
    ∃! S, IsBinaryClusterTree univ (Y ∪ B.biUnion K) S ∧
      ∀ U ∈ B, restrictTo (Y ∪ K U) S = T U := by
  obtain ⟨S, hS, -, hST⟩ := exists_supertree_of_subset hB K hKY hK T hT hTY Subset.rfl
  have hprop : ∀ S' : Finset (Finset X), (∀ U ∈ B, restrictTo (Y ∪ K U) S' = T U) →
      restrictTo Y S' = B ∧ ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) S' = place B U x := by
    intro S' hS'
    refine ⟨?_, fun U hU x hx => ?_⟩
    · rw [← restrictTo_restrictTo (subset_union_left : Y ⊆ Y ∪ K Y) S', hS' Y hB.self_mem,
        hTY Y hB.self_mem]
    · rw [← restrictTo_restrictTo (insert_subset (mem_union_right _ hx) subset_union_left) S',
        hS' U hU, hpos U hU x hx]
  refine ⟨S, ⟨hS, hST⟩, fun S' ⟨hS', hS'T⟩ => ?_⟩
  obtain ⟨hSY, hSx⟩ := hprop S hST
  obtain ⟨hS'Y, hS'x⟩ := hprop S' hS'T
  have h12 : ∀ U ∈ B, restrictTo (Y ∪ K U) S' = restrictTo (Y ∪ K U) S := fun U hU =>
    (hS'T U hU).trans (hST U hU).symm
  exact subset_antisymm (subset_of_restrictTo_eq hB hKY hS' hS hS'Y hS'x hSx h12)
    (subset_of_restrictTo_eq hB hKY hS hS' hSY hSx hS'x fun U hU => (h12 U hU).symm)

/-- **The partition trees define a unique super-tree, every branch carrying a taxon**: when each
partition is nonempty, its partition tree restricts to the backbone on `Y` because of the
placement of any of its taxa, and `existsUnique_supertree` applies. -/
theorem existsUnique_supertree_of_nonempty {𝒞 : Finset (Finset X)} {Y : Finset X}
    {B : Finset (Finset X)} (hB : IsBinaryClusterTree 𝒞 Y B) (K : Finset X → Finset X)
    (hKY : ∀ U ∈ B, Disjoint (K U) Y)
    (hK : ∀ U ∈ B, ∀ U' ∈ B, U ≠ U' → Disjoint (K U) (K U'))
    (hKne : ∀ U ∈ B, (K U).Nonempty)
    (T : Finset X → Finset (Finset X)) (hT : ∀ U ∈ B, IsBinaryClusterTree univ (Y ∪ K U) (T U))
    (hpos : ∀ U ∈ B, ∀ x ∈ K U, restrictTo (insert x Y) (T U) = place B U x) :
    ∃! S, IsBinaryClusterTree univ (Y ∪ B.biUnion K) S ∧
      ∀ U ∈ B, restrictTo (Y ∪ K U) S = T U := by
  refine existsUnique_supertree hB K hKY hK T hT (fun U hU => ?_) hpos
  obtain ⟨x, hx⟩ := hKne U hU
  rw [← restrictTo_restrictTo (subset_insert x Y) (T U), hpos U hU x hx,
    restrictTo_place hB (disjoint_left.1 (hKY U hU) hx) hU]

end AstralPro2
