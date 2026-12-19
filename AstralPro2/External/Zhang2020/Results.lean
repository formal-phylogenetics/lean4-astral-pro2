module

public import AstralPro2.External.Zhang2020.Defs
public import AstralPro2.External.Zhang2020.Lemma4
public import AstralPro.Score.Quartets

/-!
# ASTRAL-Pro: Proposition 1, proved, and Lemmas 2 and 4 against lean4-astral-pro

Proposition 1 of Zhang et al. 2020 (ASTRAL-Pro), stated in `AstralPro2.External.Zhang2020.Defs` in
the source's terms, proved from its formalization,
[lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro)
(`AstralPro.GeneTree.prop1`). That repository's gene trees carry the left child of each node; a
gene family tree here gives one by choosing a child, and the tags, the speciation-driven quartets,
the anchors and the equivalence of quartets agree.

The score `w_pro` of Lemmas 2 and 4 (`AstralPro2.External.Zhang2020.Lemma4`) is that of the same
repository: formula (3) is `AstralPro.qiPro` (`qiPro_eq_astralPro`), and `wpro` of an ordered gene
tree `T` is `AstralPro.wPro` of `T.toGeneTree`, the gene tree of lean4-astral-pro with the leaves of
`T` numbered from left to right, its clusters, species, left children and tags (`wpro_eq_wPro`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.Zhang2020

open Phylogenetics

namespace GeneFamilyTree

variable {S : Type*} [DecidableEq S]

/-- The gene tree of lean4-astral-pro with the gene copies, clusters, species and tags of `G`, and a
child of each node that has children as its left child. -/
abbrev toGeneTree (G : GeneFamilyTree S) : AstralPro.GeneTree S where
  m := G.m
  clusters := G.clusters
  label := G.species
  left U := if h : (childClusters G.clusters U).Nonempty then h.choose else ∅
  spec := G.isSpeciation

omit [DecidableEq S] in
/-- In a binary hierarchy, the left child that `toGeneTree` gives a cluster with two gene copies or
more is one of its children. -/
theorem toGeneTree_left_mem {G : GeneFamilyTree S} (hG : IsBinaryHierarchy G.clusters)
    {U : Finset (Fin G.m)} (hU2 : 2 ≤ U.card) :
    G.toGeneTree.left U ∈ childClusters G.clusters U := by
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨B, hB, -⟩ := hG.1.exists_mem_childClusters hU2 hx
  have h : (childClusters G.clusters U).Nonempty := ⟨B, hB⟩
  change (if h : (childClusters G.clusters U).Nonempty then h.choose else ∅) ∈ _
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- `G.toGeneTree` with every node tagged as a duplication. -/
private def untagged (G : GeneFamilyTree S) : AstralPro.GeneTree S :=
  { G.toGeneTree with spec := fun _ => false }

/-- `G.untagged` is a tagged tree when the clusters of `G` form a binary hierarchy. -/
private theorem isTagged_untagged {G : GeneFamilyTree S} (hG : IsBinaryHierarchy G.clusters) :
    G.untagged.IsTagged where
  binary := hG
  left_mem _ _ hU2 := toGeneTree_left_mem hG hU2
  disjoint_of_spec _ _ _ h := absurd h Bool.false_ne_true

/-- A tagged gene family tree gives a tagged tree of lean4-astral-pro. -/
theorem isTagged_toGeneTree {G : GeneFamilyTree S} (hG : G.IsTagged) : G.toGeneTree.IsTagged where
  binary := hG.1
  left_mem _ _ hU2 := toGeneTree_left_mem hG.1 hU2
  disjoint_of_spec U hU hU2 hs := by
    have hG' := isTagged_untagged hG.1
    have hL : G.untagged.left U ∈ childClusters G.untagged.clusters U := hG'.left_mem U hU hU2
    obtain ⟨C, hC, hch⟩ := AstralPro.GeneTree.quartets_childClusters_eq hG' hU hL
    have hC' : C ∈ childClusters G.untagged.clusters U := by rw [hch]; simp
    have hR := AstralPro.GeneTree.quartets_right_eq hG' hU hL hC' hC.symm rfl
    change Disjoint (G.speciesOf (G.untagged.left U)) (G.speciesOf (G.untagged.right U))
    rw [hR]
    exact hG.2 U hU hs _ hL _ hC' hC.symm

/-- The speciation-driven quartets of `G` and of `G.toGeneTree` are the same. -/
theorem isSQ_toGeneTree_iff (G : GeneFamilyTree S) {Q : Finset (Fin G.m)} :
    G.toGeneTree.IsSQ Q ↔ G.IsSQ Q :=
  Iff.rfl

omit [DecidableEq S] in
/-- The anchors of `Q` are the `lca` of the traces on `Q` with two or three elements of the
clusters. -/
theorem mem_anchors_iff (G : GeneFamilyTree S) {Q U : Finset (Fin G.m)} :
    U ∈ G.anchors Q ↔ ∃ C ∈ G.clusters,
      (2 ≤ (C ∩ Q).card ∧ (C ∩ Q).card ≤ 3) ∧ lca G.clusters (C ∩ Q) = U := by
  simp only [anchors, mem_image, mem_filter]
  constructor
  · rintro ⟨P, ⟨⟨C, hC, rfl⟩, hP⟩, rfl⟩
    exact ⟨C, hC, hP, rfl⟩
  · rintro ⟨C, hC, hP, rfl⟩
    exact ⟨C ∩ Q, ⟨⟨C, hC, rfl⟩, hP⟩, rfl⟩

/-- On a tagged tree, the anchors of a quartet are those of lean4-astral-pro. -/
theorem anchors_toGeneTree {G : GeneFamilyTree S} (hG : G.IsTagged) {Q : Finset (Fin G.m)}
    (hQ : Q.card = 4) : G.toGeneTree.anchors Q = G.anchors Q := by
  have hG' := isTagged_toGeneTree hG
  ext U
  refine ((AstralPro.GeneTree.quartets_mem_anchors_iff hG' (Q := Q) (U := U)).trans ?_).trans
    (G.mem_anchors_iff (Q := Q) (U := U)).symm
  constructor
  · rintro ⟨T, hT, hT2, hTQ, rfl⟩
    obtain ⟨C, hC, -, rfl⟩ := mem_traceForest.1 hT
    have h3 : (C ∩ Q).card < Q.card := card_lt_card (ssubset_of_subset_of_ne inter_subset_right hTQ)
    exact ⟨C, hC, ⟨hT2, by omega⟩, rfl⟩
  · rintro ⟨C, hC, ⟨hP2, hP3⟩, rfl⟩
    refine ⟨C ∩ Q, mem_traceForest.2
      ⟨C, hC, card_pos.1 (by omega), rfl⟩, hP2, fun h => ?_, rfl⟩
    rw [h] at hP3
    omega

/-- On a tagged tree, the anchor LCA of a quartet is that of lean4-astral-pro. -/
theorem anchorLCA_toGeneTree {G : GeneFamilyTree S} (hG : G.IsTagged) {Q : Finset (Fin G.m)}
    (hQ : Q.card = 4) : G.toGeneTree.anchorLCA Q = G.anchorLCA Q := by
  rw [AstralPro.GeneTree.anchorLCA, anchorLCA, anchors_toGeneTree hG hQ]

omit [DecidableEq S] in
/-- Two traces with two elements of clusters of a hierarchy on a quartet `Q` are equal or
complementary in `Q`. -/
theorem inter_eq_or_eq_sdiff {G : GeneFamilyTree S} (hH : IsHierarchy G.clusters)
    {Q C D : Finset (Fin G.m)} (hQ : Q.card = 4) (hC : C ∈ G.clusters) (hD : D ∈ G.clusters)
    (hC2 : (C ∩ Q).card = 2) (hD2 : (D ∩ Q).card = 2) :
    C ∩ Q = D ∩ Q ∨ C ∩ Q = Q \ (D ∩ Q) := by
  rcases hH.2.2.2 C hC D hD with h | h | h
  · exact Or.inl (eq_of_subset_of_card_le (inter_subset_inter_right h) (by omega))
  · exact Or.inl (eq_of_subset_of_card_le (inter_subset_inter_right h) (by omega)).symm
  · refine Or.inr (eq_of_subset_of_card_le (fun x hx => ?_) ?_)
    · rw [mem_inter] at hx
      exact mem_sdiff.2 ⟨hx.2, fun hx' => disjoint_left.1 h hx.1 (mem_inter.1 hx').1⟩
    · rw [card_sdiff_of_subset inter_subset_right]
      omega

/-- The species are injective on an SQ. -/
theorem injOn_species_of_isSQ {G : GeneFamilyTree S} {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) :
    Set.InjOn G.species Q :=
  card_image_iff.1 (hQ.2.1.trans hQ.1.symm)

end GeneFamilyTree

open GeneFamilyTree in
/-- **Proposition 1** (`astral-pro:prop1`) of Zhang et al. 2020: equivalent SQs on a tagged gene
tree have the same topology, mapped to species. Proved from lean4-astral-pro
(`AstralPro.GeneTree.prop1`). -/
theorem proposition1 (S : Type*) [DecidableEq S] : Proposition1 S := by
  intro G hG Q₁ Q₂ hE P₁ hP₁ P₂ hP₂
  obtain ⟨h₁, h₂, hsp, hψ⟩ := hE
  have key : G.toGeneTree.speciesClusters Q₁ = G.toGeneTree.speciesClusters Q₂ :=
    AstralPro.GeneTree.prop1 (isTagged_toGeneTree hG) h₁ h₂
      ⟨hsp, by rw [anchorLCA_toGeneTree hG h₁.1, anchorLCA_toGeneTree hG h₂.1]; exact hψ⟩
  simp only [cherries, mem_filter, mem_image] at hP₁ hP₂
  obtain ⟨⟨C₁, hC₁, rfl⟩, hP₁2⟩ := hP₁
  obtain ⟨⟨C₂, hC₂, rfl⟩, hP₂2⟩ := hP₂
  have hne : (C₁ ∩ Q₁).Nonempty := card_pos.1 (by omega)
  have hmem : G.speciesOf (C₁ ∩ Q₁) ∈ G.toGeneTree.speciesClusters Q₂ := by
    rw [← key]
    exact mem_image.2 ⟨C₁, mem_filter.2 ⟨hC₁, hne⟩, rfl⟩
  obtain ⟨D, hD, hDeq⟩ := mem_image.1 hmem
  change G.speciesOf (D ∩ Q₂) = G.speciesOf (C₁ ∩ Q₁) at hDeq
  have hD2 : (D ∩ Q₂).card = 2 := by
    have e₁ : (G.speciesOf (D ∩ Q₂)).card = (D ∩ Q₂).card :=
      card_image_of_injOn ((injOn_species_of_isSQ h₂).mono inter_subset_right)
    have e₂ : (G.speciesOf (C₁ ∩ Q₁)).card = (C₁ ∩ Q₁).card :=
      card_image_of_injOn ((injOn_species_of_isSQ h₁).mono inter_subset_right)
    rw [hDeq] at e₁
    omega
  rw [← hDeq]
  rcases inter_eq_or_eq_sdiff hG.1.1 h₂.1 (mem_filter.1 hD).1 hC₂ hD2 hP₂2 with h | h
  · exact Or.inl (congrArg G.speciesOf h)
  · exact Or.inr (congrArg G.speciesOf h)

/-! ### Lemmas 2 and 4 against lean4-astral-pro -/

variable {S : Type*}

/-- Formula (3) of Lemma 2 is lean4-astral-pro's `AstralPro.qiPro`, for the tripartition
`P 0 | P 1 | P 2` and `M₁ | M₂ | M₃`, with the counts `I_ij = |M_i ∩ P_j|`. -/
theorem qiPro_eq_astralPro [DecidableEq S] (P : Fin 3 → Finset S) (M₁ M₂ M₃ : Finset S) :
    (qiPro (fun j => #(M₁ ∩ P j)) (fun j => #(M₂ ∩ P j)) (fun j => #(M₃ ∩ P j)) : ℝ) =
      AstralPro.qiPro (P 0) (P 1) (P 2) M₁ M₂ M₃ := by
  have hP : ![P 0, P 1, P 2] = P := by
    ext j : 1
    fin_cases j <;> rfl
  unfold qiPro AstralPro.qiPro
  simp only [hP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  push_cast
  rw [sum_filter]

/-! #### Gene trees of lean4-astral-pro joined at a root -/

section Join

variable {m n : ℕ}

private theorem univ_eq_map_union :
    (univ : Finset (Fin (m + n))) = univ.map (Fin.castAddEmb n) ∪ univ.map (Fin.natAddEmb m) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

private theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem disjoint_map_castAdd_natAdd (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Disjoint (A.map (Fin.castAddEmb n)) (B.map (Fin.natAddEmb m)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨i, -, rfl⟩ := mem_map.1 hx
  obtain ⟨j, -, hj⟩ := mem_map.1 hx'
  exact castAdd_ne_natAdd i j hj.symm

private theorem map_castAdd_ne_univ (A : Finset (Fin m)) (hn : 0 < n) :
    A.map (Fin.castAddEmb n) ≠ univ := fun h => by
  have : Fin.natAdd m (⟨0, hn⟩ : Fin n) ∈ A.map (Fin.castAddEmb n) := h ▸ mem_univ _
  exact disjoint_left.1 (disjoint_map_castAdd_natAdd A {⟨0, hn⟩}) this (by simp)

private theorem map_natAdd_ne_univ (B : Finset (Fin n)) (hm : 0 < m) :
    B.map (Fin.natAddEmb m) ≠ univ := fun h => by
  have : Fin.castAdd n (⟨0, hm⟩ : Fin m) ∈ B.map (Fin.natAddEmb m) := h ▸ mem_univ _
  exact disjoint_left.1 (disjoint_map_castAdd_natAdd {⟨0, hm⟩} B) (by simp) this

private theorem preimage_castAdd_map_castAdd (A : Finset (Fin m)) :
    (A.map (Fin.castAddEmb n)).preimage (Fin.castAdd n) (Fin.castAdd_injective _ _).injOn = A := by
  ext i
  simp

private theorem preimage_natAdd_map_natAdd (B : Finset (Fin n)) :
    (B.map (Fin.natAddEmb m)).preimage (Fin.natAdd m) (Fin.natAdd_injective _ _).injOn = B := by
  ext i
  simp

private theorem preimage_natAdd_map_castAdd (A : Finset (Fin m)) :
    (A.map (Fin.castAddEmb n)).preimage (Fin.natAdd m) (Fin.natAdd_injective _ _).injOn = ∅ := by
  ext j
  simp only [mem_preimage, mem_map, Fin.castAddEmb_apply, notMem_empty, iff_false, not_exists,
    not_and]
  exact fun i _ => castAdd_ne_natAdd i j

private theorem preimage_castAdd_map_natAdd (B : Finset (Fin n)) :
    (B.map (Fin.natAddEmb m)).preimage (Fin.castAdd n) (Fin.castAdd_injective _ _).injOn = ∅ := by
  ext i
  simp only [mem_preimage, mem_map, Fin.natAddEmb_apply, notMem_empty, iff_false, not_exists,
    not_and]
  exact fun j _ h => castAdd_ne_natAdd i j h.symm

end Join

/-- The gene tree of lean4-astral-pro with a root tagged `spec` whose left subtree is `Gl` and whose
right subtree is `Gr`: the leaves of `Gl` come first. -/
abbrev joinGeneTree (spec : Bool) (Gl Gr : AstralPro.GeneTree S) : AstralPro.GeneTree S where
  m := Gl.m + Gr.m
  clusters := insert univ (Gl.clusters.image (·.map (Fin.castAddEmb Gr.m)) ∪
    Gr.clusters.image (·.map (Fin.natAddEmb Gl.m)))
  label := Fin.append Gl.label Gr.label
  left U := if U = univ then univ.map (Fin.castAddEmb Gr.m) else
    (Gl.left (U.preimage (Fin.castAdd Gr.m) (Fin.castAdd_injective _ _).injOn)).map
        (Fin.castAddEmb Gr.m) ∪
      (Gr.left (U.preimage (Fin.natAdd Gl.m) (Fin.natAdd_injective _ _).injOn)).map
        (Fin.natAddEmb Gl.m)
  spec U := if U = univ then spec else
    Gl.spec (U.preimage (Fin.castAdd Gr.m) (Fin.castAdd_injective _ _).injOn) ||
      Gr.spec (U.preimage (Fin.natAdd Gl.m) (Fin.natAdd_injective _ _).injOn)

section JoinLemmas

variable {spec : Bool} {Gl Gr : AstralPro.GeneTree S}

private theorem join_left_map_castAdd (hr : Gr.left ∅ = ∅) (hn : 0 < Gr.m) (D : Finset (Fin Gl.m)) :
    (joinGeneTree spec Gl Gr).left (D.map (Fin.castAddEmb Gr.m)) =
      (Gl.left D).map (Fin.castAddEmb Gr.m) := by
  simp only [joinGeneTree, map_castAdd_ne_univ D hn, ite_false, preimage_castAdd_map_castAdd,
    preimage_natAdd_map_castAdd, hr, map_empty, union_empty]

private theorem join_left_map_natAdd (hl : Gl.left ∅ = ∅) (hm : 0 < Gl.m) (D : Finset (Fin Gr.m)) :
    (joinGeneTree spec Gl Gr).left (D.map (Fin.natAddEmb Gl.m)) =
      (Gr.left D).map (Fin.natAddEmb Gl.m) := by
  simp only [joinGeneTree, map_natAdd_ne_univ D hm, ite_false, preimage_castAdd_map_natAdd,
    preimage_natAdd_map_natAdd, hl, map_empty, empty_union]

private theorem join_spec_map_castAdd (hr : Gr.spec ∅ = false) (hn : 0 < Gr.m)
    (D : Finset (Fin Gl.m)) :
    (joinGeneTree spec Gl Gr).spec (D.map (Fin.castAddEmb Gr.m)) = Gl.spec D := by
  simp only [joinGeneTree, map_castAdd_ne_univ D hn, ite_false, preimage_castAdd_map_castAdd,
    preimage_natAdd_map_castAdd, hr, Bool.or_false]

private theorem join_spec_map_natAdd (hl : Gl.spec ∅ = false) (hm : 0 < Gl.m)
    (D : Finset (Fin Gr.m)) :
    (joinGeneTree spec Gl Gr).spec (D.map (Fin.natAddEmb Gl.m)) = Gr.spec D := by
  simp only [joinGeneTree, map_natAdd_ne_univ D hm, ite_false, preimage_castAdd_map_natAdd,
    preimage_natAdd_map_natAdd, hl, Bool.false_or]

variable (spec) in
private theorem isHierarchy_join (hl : IsHierarchy Gl.clusters) (hr : IsHierarchy Gr.clusters) :
    IsHierarchy (joinGeneTree spec Gl Gr).clusters := by
  obtain ⟨i₀, -⟩ := hl.2.2.1 univ hl.1
  refine ⟨mem_insert_self _ _, fun x => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.2 ⟨{i}, hl.2.1 i, by simp⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨{j}, hr.2.1 j, by simp⟩))
  · rcases mem_insert.1 hA with rfl | hA
    · exact ⟨Fin.castAdd _ i₀, mem_univ _⟩
    · rcases mem_union.1 hA with hA | hA <;> obtain ⟨D, hD, rfl⟩ := mem_image.1 hA
      · exact (hl.2.2.1 D hD).map
      · exact (hr.2.2.1 D hD).map
  · rcases mem_insert.1 hA with rfl | hA
    · exact Or.inr (Or.inl (subset_univ _))
    rcases mem_insert.1 hB with rfl | hB
    · exact Or.inl (subset_univ _)
    rcases mem_union.1 hA with hA | hA <;> obtain ⟨D, hD, rfl⟩ := mem_image.1 hA <;>
      rcases mem_union.1 hB with hB | hB <;> obtain ⟨E, hE, rfl⟩ := mem_image.1 hB
    · rcases hl.2.2.2 D hD E hE with h | h | h
      · exact Or.inl (map_subset_map.2 h)
      · exact Or.inr (Or.inl (map_subset_map.2 h))
      · exact Or.inr (Or.inr ((disjoint_map _).2 h))
    · exact Or.inr (Or.inr (disjoint_map_castAdd_natAdd D E))
    · exact Or.inr (Or.inr (disjoint_map_castAdd_natAdd E D).symm)
    · rcases hr.2.2.2 D hD E hE with h | h | h
      · exact Or.inl (map_subset_map.2 h)
      · exact Or.inr (Or.inl (map_subset_map.2 h))
      · exact Or.inr (Or.inr ((disjoint_map _).2 h))

private theorem lca_join_map_castAdd (hl : IsHierarchy Gl.clusters) (hr : IsHierarchy Gr.clusters)
    {A : Finset (Fin Gl.m)} (hA : A.Nonempty) :
    lca (joinGeneTree spec Gl Gr).clusters (A.map (Fin.castAddEmb Gr.m)) =
      (lca Gl.clusters A).map (Fin.castAddEmb Gr.m) := by
  refine ((isHierarchy_join spec hl hr).lca_eq_iff hA.map).2
    ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (hl.lca_mem hA))),
      map_subset_map.2 (subset_lca _ _), fun D hD hAD => ?_⟩
  rcases mem_insert.1 hD with rfl | hD
  · exact subset_univ _
  rcases mem_union.1 hD with hD | hD <;> obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
  · exact map_subset_map.2 (lca_subset hE (map_subset_map.1 hAD))
  · obtain ⟨a, ha⟩ := hA
    exact absurd (hAD (mem_map_of_mem _ ha))
      (disjoint_left.1 (disjoint_map_castAdd_natAdd A E) (mem_map_of_mem _ ha))

private theorem lca_join_map_natAdd (hl : IsHierarchy Gl.clusters) (hr : IsHierarchy Gr.clusters)
    {B : Finset (Fin Gr.m)} (hB : B.Nonempty) :
    lca (joinGeneTree spec Gl Gr).clusters (B.map (Fin.natAddEmb Gl.m)) =
      (lca Gr.clusters B).map (Fin.natAddEmb Gl.m) := by
  refine ((isHierarchy_join spec hl hr).lca_eq_iff hB.map).2
    ⟨mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (hr.lca_mem hB))),
      map_subset_map.2 (subset_lca _ _), fun D hD hBD => ?_⟩
  rcases mem_insert.1 hD with rfl | hD
  · exact subset_univ _
  rcases mem_union.1 hD with hD | hD <;> obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
  · obtain ⟨b, hb⟩ := hB
    exact absurd (hBD (mem_map_of_mem _ hb))
      (disjoint_right.1 (disjoint_map_castAdd_natAdd E B) (mem_map_of_mem _ hb))
  · exact map_subset_map.2 (lca_subset hE (map_subset_map.1 hBD))

private theorem lca_join_insert_natAdd (hl : IsHierarchy Gl.clusters) (hr : IsHierarchy Gr.clusters)
    {A : Finset (Fin Gl.m)} (hA : A.Nonempty) (j : Fin Gr.m) :
    lca (joinGeneTree spec Gl Gr).clusters
      (insert (Fin.natAdd Gl.m j) (A.map (Fin.castAddEmb Gr.m))) = univ := by
  refine ((isHierarchy_join spec hl hr).lca_eq_iff (insert_nonempty _ _)).2
    ⟨mem_insert_self _ _, subset_univ _, fun D hD hAD => ?_⟩
  rcases mem_insert.1 hD with rfl | hD
  · exact subset_rfl
  obtain ⟨a, ha⟩ := hA
  rcases mem_union.1 hD with hD | hD <;> obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
  · exact absurd (hAD (mem_insert_self _ _))
      (disjoint_right.1 (disjoint_map_castAdd_natAdd E {j}) (by simp))
  · exact absurd (hAD (mem_insert_of_mem (mem_map_of_mem _ ha)))
      (disjoint_left.1 (disjoint_map_castAdd_natAdd A E) (mem_map_of_mem _ ha))

private theorem lca_join_insert_castAdd (hl : IsHierarchy Gl.clusters)
    (hr : IsHierarchy Gr.clusters)
    {B : Finset (Fin Gr.m)} (hB : B.Nonempty) (i : Fin Gl.m) :
    lca (joinGeneTree spec Gl Gr).clusters
      (insert (Fin.castAdd Gr.m i) (B.map (Fin.natAddEmb Gl.m))) = univ := by
  refine ((isHierarchy_join spec hl hr).lca_eq_iff (insert_nonempty _ _)).2
    ⟨mem_insert_self _ _, subset_univ _, fun D hD hBD => ?_⟩
  rcases mem_insert.1 hD with rfl | hD
  · exact subset_rfl
  obtain ⟨b, hb⟩ := hB
  rcases mem_union.1 hD with hD | hD <;> obtain ⟨E, hE, rfl⟩ := mem_image.1 hD
  · exact absurd (hBD (mem_insert_of_mem (mem_map_of_mem _ hb)))
      (disjoint_right.1 (disjoint_map_castAdd_natAdd E B) (mem_map_of_mem _ hb))
  · exact absurd (hBD (mem_insert_self _ _))
      (disjoint_left.1 (disjoint_map_castAdd_natAdd {i} E) (by simp))

variable [DecidableEq S]

private theorem join_species_map_castAdd (D : Finset (Fin Gl.m)) :
    (joinGeneTree spec Gl Gr).species (D.map (Fin.castAddEmb Gr.m)) = Gl.species D := by
  simp only [AstralPro.GeneTree.species, map_eq_image, image_image]
  refine image_congr fun i _ => ?_
  simp

private theorem join_species_map_natAdd (D : Finset (Fin Gr.m)) :
    (joinGeneTree spec Gl Gr).species (D.map (Fin.natAddEmb Gl.m)) = Gr.species D := by
  simp only [AstralPro.GeneTree.species, map_eq_image, image_image]
  refine image_congr fun i _ => ?_
  simp

private theorem join_species_union (A B : Finset (Fin (Gl.m + Gr.m))) :
    (joinGeneTree spec Gl Gr).species (A ∪ B) =
      (joinGeneTree spec Gl Gr).species A ∪ (joinGeneTree spec Gl Gr).species B :=
  image_union _ _

private theorem join_outerSpecies_univ :
    (joinGeneTree spec Gl Gr).outerSpecies univ = ∅ := by
  simp [AstralPro.GeneTree.outerSpecies, AstralPro.GeneTree.species]

private theorem join_outerSpecies_map_castAdd (hl : IsHierarchy Gl.clusters)
    (hr : IsHierarchy Gr.clusters) (hrs : Gr.spec ∅ = false) {U : Finset (Fin Gl.m)}
    (hU : U.Nonempty) :
    (joinGeneTree spec Gl Gr).outerSpecies (U.map (Fin.castAddEmb Gr.m)) =
      Gl.outerSpecies U ∪ if spec then Gr.species univ else ∅ := by
  obtain ⟨j₀, -⟩ := hr.2.2.1 univ hr.1
  have hn : 0 < Gr.m := j₀.pos
  unfold AstralPro.GeneTree.outerSpecies
  rw [univ_eq_map_union, filter_union, filter_map, filter_map, join_species_union,
    join_species_map_castAdd, join_species_map_natAdd]
  congr 1
  · congr 1
    refine filter_congr fun i _ => ?_
    have e := lca_join_map_castAdd (spec := spec) hl hr (insert_nonempty i U)
    rw [map_insert] at e
    change (Fin.castAddEmb Gr.m i ∉ U.map (Fin.castAddEmb Gr.m) ∧
        (joinGeneTree spec Gl Gr).spec (lca (joinGeneTree spec Gl Gr).clusters
          (insert (Fin.castAddEmb Gr.m i) (U.map (Fin.castAddEmb Gr.m)))) = true) ↔ _
    rw [e, join_spec_map_castAdd hrs hn, mem_map' (Fin.castAddEmb Gr.m)]
  · have e : ∀ j : Fin Gr.m, (Fin.natAddEmb Gl.m j ∉ U.map (Fin.castAddEmb Gr.m) ∧
        (joinGeneTree spec Gl Gr).spec (lca (joinGeneTree spec Gl Gr).clusters
          (insert (Fin.natAddEmb Gl.m j) (U.map (Fin.castAddEmb Gr.m)))) = true) ↔ spec = true := by
      intro j
      have h1 := lca_join_insert_natAdd (spec := spec) hl hr hU j
      have h2 : Fin.natAddEmb Gl.m j ∉ U.map (Fin.castAddEmb Gr.m) := fun h =>
        disjoint_left.1 (disjoint_map_castAdd_natAdd U {j}) h (by simp)
      rw [Fin.natAddEmb_apply, h1]
      rw [Fin.natAddEmb_apply] at h2
      simp only [h2, not_false_eq_true, true_and]
      rfl
    refine (congrArg Gr.species (filter_congr fun j _ => e j)).trans ?_
    cases spec <;> simp [AstralPro.GeneTree.species]

private theorem join_outerSpecies_map_natAdd (hl : IsHierarchy Gl.clusters)
    (hr : IsHierarchy Gr.clusters) (hls : Gl.spec ∅ = false) {U : Finset (Fin Gr.m)}
    (hU : U.Nonempty) :
    (joinGeneTree spec Gl Gr).outerSpecies (U.map (Fin.natAddEmb Gl.m)) =
      Gr.outerSpecies U ∪ if spec then Gl.species univ else ∅ := by
  obtain ⟨i₀, -⟩ := hl.2.2.1 univ hl.1
  have hm : 0 < Gl.m := i₀.pos
  unfold AstralPro.GeneTree.outerSpecies
  rw [univ_eq_map_union, filter_union, filter_map, filter_map, join_species_union,
    join_species_map_castAdd, join_species_map_natAdd, union_comm]
  congr 1
  · congr 1
    refine filter_congr fun j _ => ?_
    have e := lca_join_map_natAdd (spec := spec) hl hr (insert_nonempty j U)
    rw [map_insert] at e
    change (Fin.natAddEmb Gl.m j ∉ U.map (Fin.natAddEmb Gl.m) ∧
        (joinGeneTree spec Gl Gr).spec (lca (joinGeneTree spec Gl Gr).clusters
          (insert (Fin.natAddEmb Gl.m j) (U.map (Fin.natAddEmb Gl.m)))) = true) ↔ _
    rw [e, join_spec_map_natAdd hls hm, mem_map' (Fin.natAddEmb Gl.m)]
  · have e : ∀ i : Fin Gl.m, (Fin.castAddEmb Gr.m i ∉ U.map (Fin.natAddEmb Gl.m) ∧
        (joinGeneTree spec Gl Gr).spec (lca (joinGeneTree spec Gl Gr).clusters
          (insert (Fin.castAddEmb Gr.m i) (U.map (Fin.natAddEmb Gl.m)))) = true) ↔ spec = true := by
      intro i
      have h1 := lca_join_insert_castAdd (spec := spec) hl hr hU i
      have h2 : Fin.castAddEmb Gr.m i ∉ U.map (Fin.natAddEmb Gl.m) := fun h =>
        disjoint_left.1 (disjoint_map_castAdd_natAdd {i} U) (by simp) h
      rw [Fin.castAddEmb_apply, h1]
      rw [Fin.castAddEmb_apply] at h2
      simp only [h2, not_false_eq_true, true_and]
      rfl
    refine (congrArg Gl.species (filter_congr fun i _ => e i)).trans ?_
    cases spec <;> simp [AstralPro.GeneTree.species]

omit [DecidableEq S] in
private theorem join_internal (hm : 0 < Gl.m) (hn : 0 < Gr.m) :
    (joinGeneTree spec Gl Gr).internal = insert univ
      (Gl.internal.image (·.map (Fin.castAddEmb Gr.m)) ∪
        Gr.internal.image (·.map (Fin.natAddEmb Gl.m))) := by
  have h2 : 2 ≤ #(univ : Finset (Fin (Gl.m + Gr.m))) := by
    rw [card_univ, Fintype.card_fin]
    omega
  unfold AstralPro.GeneTree.internal
  rw [filter_insert, ite_eq_left h2, filter_union, filter_image, filter_image]
  simp only [card_map]

/-- The sum of Lemma 4 over the internal nodes of a gene tree of lean4-astral-pro, for the
tripartition `P 0 | P 1 | P 2`, with the set `M` added to `M₃` of each node. -/
private def wproSum (P : Fin 3 → Finset S) (G : AstralPro.GeneTree S) (M : Finset S) : ℝ :=
  ∑ w ∈ G.internal, AstralPro.qiPro (P 0) (P 1) (P 2) (G.species (G.left w))
    (G.species (G.right w)) (M ∪ G.outerSpecies w) * if G.spec w then 1 else 0

private theorem wproSum_join (P : Fin 3 → Finset S) (hl : IsHierarchy Gl.clusters)
    (hr : IsHierarchy Gr.clusters) (hll : Gl.left ∅ = ∅) (hrl : Gr.left ∅ = ∅)
    (hls : Gl.spec ∅ = false) (hrs : Gr.spec ∅ = false) (M : Finset S) :
    wproSum P (joinGeneTree spec Gl Gr) M =
      AstralPro.qiPro (P 0) (P 1) (P 2) (Gl.species univ) (Gr.species univ) M *
          (if spec then 1 else 0) +
        wproSum P Gl (if spec then M ∪ Gr.species univ else M) +
        wproSum P Gr (if spec then M ∪ Gl.species univ else M) := by
  obtain ⟨i₀, -⟩ := hl.2.2.1 univ hl.1
  obtain ⟨j₀, -⟩ := hr.2.2.1 univ hr.1
  have hm : 0 < Gl.m := i₀.pos
  have hn : 0 < Gr.m := j₀.pos
  have hnu : univ ∉ Gl.internal.image (·.map (Fin.castAddEmb Gr.m)) ∪
      Gr.internal.image (·.map (Fin.natAddEmb Gl.m)) := by
    rw [mem_union, mem_image, mem_image]
    rintro (⟨D, -, hD⟩ | ⟨D, -, hD⟩)
    · exact map_castAdd_ne_univ D hn hD
    · exact map_natAdd_ne_univ D hm hD
  have hdisj : Disjoint (Gl.internal.image (·.map (Fin.castAddEmb Gr.m)))
      (Gr.internal.image (·.map (Fin.natAddEmb Gl.m))) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hA
    obtain ⟨E, hE, hE'⟩ := mem_image.1 hA'
    obtain ⟨a, ha⟩ := hl.2.2.1 D (mem_filter.1 hD).1
    exact disjoint_left.1 (disjoint_map_castAdd_natAdd D E) (mem_map_of_mem _ ha)
      (hE' ▸ mem_map_of_mem _ ha)
  have hinjl : Set.InjOn (fun x : Finset (Fin Gl.m) => x.map (Fin.castAddEmb Gr.m)) Gl.internal :=
    fun _ _ _ _ h => map_injective _ h
  have hinjr : Set.InjOn (fun x : Finset (Fin Gr.m) => x.map (Fin.natAddEmb Gl.m)) Gr.internal :=
    fun _ _ _ _ h => map_injective _ h
  unfold wproSum
  rw [join_internal hm hn, sum_insert hnu, sum_union hdisj, sum_image hinjl, sum_image hinjr,
    add_assoc]
  have hright : (univ : Finset (Fin (Gl.m + Gr.m))) \ univ.map (Fin.castAddEmb Gr.m) =
      univ.map (Fin.natAddEmb Gl.m) := by
    rw [univ_eq_map_union, union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (disjoint_map_castAdd_natAdd univ univ).symm
  have hleft : (joinGeneTree spec Gl Gr).left univ = univ.map (Fin.castAddEmb Gr.m) :=
    ite_eq_left_of_eq_true _ _ (eq_self univ)
  have hspec : (joinGeneTree spec Gl Gr).spec univ = spec :=
    ite_eq_left_of_eq_true _ _ (eq_self univ)
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (sum_congr rfl fun U hU => ?_)
    (sum_congr rfl fun U hU => ?_))
  · rw [AstralPro.GeneTree.right, hleft, hright, join_species_map_castAdd,
      join_species_map_natAdd, join_outerSpecies_univ, union_empty, hspec]
  · have hU' : U.Nonempty := hl.2.2.1 U (mem_filter.1 hU).1
    have hM : M ∪ (Gl.outerSpecies U ∪ if spec then Gr.species univ else ∅) =
        (if spec then M ∪ Gr.species univ else M) ∪ Gl.outerSpecies U := by
      cases spec
      · simp only [Bool.false_eq_true, ite_false, union_empty]
      · simp only [ite_true]
        rw [union_comm (Gl.outerSpecies U), union_assoc]
    rw [AstralPro.GeneTree.right, join_left_map_castAdd hrl hn, ← Finset.map_sdiff,
      join_species_map_castAdd, join_species_map_castAdd, join_spec_map_castAdd hrs hn,
      join_outerSpecies_map_castAdd hl hr hrs hU', hM]
    rfl
  · have hU' : U.Nonempty := hr.2.2.1 U (mem_filter.1 hU).1
    have hM : M ∪ (Gr.outerSpecies U ∪ if spec then Gl.species univ else ∅) =
        (if spec then M ∪ Gl.species univ else M) ∪ Gr.outerSpecies U := by
      cases spec
      · simp only [Bool.false_eq_true, ite_false, union_empty]
      · simp only [ite_true]
        rw [union_comm (Gr.outerSpecies U), union_assoc]
    rw [AstralPro.GeneTree.right, join_left_map_natAdd hll hm, ← Finset.map_sdiff,
      join_species_map_natAdd, join_species_map_natAdd, join_spec_map_natAdd hls hm,
      join_outerSpecies_map_natAdd hl hr hls hU', hM]
    rfl

end JoinLemmas

/-! #### The gene trees of Lemma 4 as gene trees of lean4-astral-pro -/

namespace GTree

/-- The gene tree of lean4-astral-pro with the leaves of `T`, numbered from left to right, the
clusters below its nodes, the species of its leaves, the left child and the tag of each internal
node. -/
def toGeneTree : GTree S → AstralPro.GeneTree S
  | leaf s => ⟨1, {univ}, fun _ => s, fun _ => ∅, fun _ => false⟩
  | node spec l r => joinGeneTree spec l.toGeneTree r.toGeneTree

theorem isHierarchy_toGeneTree : (T : GTree S) → IsHierarchy T.toGeneTree.clusters
  | leaf _ => by
    show IsHierarchy ({univ} : Finset (Finset (Fin 1)))
    refine ⟨mem_singleton_self _, fun x => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩
    · rw [mem_singleton, eq_univ_iff_forall]
      exact fun y => mem_singleton.2 (Subsingleton.elim y x)
    · rw [mem_singleton.1 hA]
      exact univ_nonempty
    · rw [mem_singleton.1 hA, mem_singleton.1 hB]
      exact Or.inl subset_rfl
  | node spec l r => isHierarchy_join spec l.isHierarchy_toGeneTree r.isHierarchy_toGeneTree

theorem toGeneTree_m_pos (T : GTree S) : 0 < T.toGeneTree.m := by
  obtain ⟨i, -⟩ := T.isHierarchy_toGeneTree.2.2.1 univ T.isHierarchy_toGeneTree.1
  exact i.pos

theorem toGeneTree_left_empty : (T : GTree S) → T.toGeneTree.left ∅ = ∅
  | leaf _ => rfl
  | node spec l r => by
    have h : (∅ : Finset (Fin (l.toGeneTree.m + r.toGeneTree.m))) ≠ univ := fun h =>
      notMem_empty (Fin.castAdd r.toGeneTree.m ⟨0, l.toGeneTree_m_pos⟩) (h ▸ mem_univ _)
    show (joinGeneTree spec l.toGeneTree r.toGeneTree).left ∅ = ∅
    simp only [joinGeneTree, h, ite_false]
    rw [preimage_empty, preimage_empty, l.toGeneTree_left_empty, r.toGeneTree_left_empty,
      map_empty, map_empty, union_empty]

theorem toGeneTree_spec_empty : (T : GTree S) → T.toGeneTree.spec ∅ = false
  | leaf _ => rfl
  | node spec l r => by
    have h : (∅ : Finset (Fin (l.toGeneTree.m + r.toGeneTree.m))) ≠ univ := fun h =>
      notMem_empty (Fin.castAdd r.toGeneTree.m ⟨0, l.toGeneTree_m_pos⟩) (h ▸ mem_univ _)
    show (joinGeneTree spec l.toGeneTree r.toGeneTree).spec ∅ = false
    simp only [joinGeneTree, h, ite_false]
    rw [preimage_empty, preimage_empty, l.toGeneTree_spec_empty, r.toGeneTree_spec_empty,
      Bool.false_or]

variable [DecidableEq S]

/-- The species of the leaves of `T`, read on its gene tree of lean4-astral-pro. -/
theorem species_univ_toGeneTree : (T : GTree S) → T.toGeneTree.species univ = T.species
  | leaf s => by
    show (univ : Finset (Fin 1)).image (fun _ => s) = {s}
    simp
  | node spec l r => by
    show (joinGeneTree spec l.toGeneTree r.toGeneTree).species univ = l.species ∪ r.species
    rw [univ_eq_map_union, join_species_union, join_species_map_castAdd, join_species_map_natAdd,
      l.species_univ_toGeneTree, r.species_univ_toGeneTree]

end GTree

open GTree

variable [DecidableEq S]

/-- The counts `I_j = |M ∩ P_j|` for the tripartition that a coloring describes. -/
private theorem cnt_eq [Fintype S] (col : S → Option (Fin 3)) (M : Finset S) :
    cnt col M = fun j => #(M ∩ univ.filter fun s => col s = some j) := by
  funext j
  rw [cnt, inter_filter, inter_univ]

private theorem wproAux_eq_wproSum [Fintype S] (col : S → Option (Fin 3)) :
    (T : GTree S) → (M : Finset S) →
      (wproAux col T M : ℝ) = wproSum (fun j => univ.filter fun s => col s = some j) T.toGeneTree M
  | leaf s, M => by
    rw [wproAux, Rat.cast_zero, wproSum, AstralPro.GeneTree.internal]
    show (0 : ℝ) = ∑ w ∈ ({univ} : Finset (Finset (Fin 1))).filter (fun U => 2 ≤ #U), _
    rw [filter_singleton, card_univ, Fintype.card_fin, ite_eq_right_iff.2 (by omega), sum_empty]
  | node spec l r, M => by
    show _ = wproSum _ (joinGeneTree spec l.toGeneTree r.toGeneTree) M
    rw [wproSum_join _ l.isHierarchy_toGeneTree r.isHierarchy_toGeneTree l.toGeneTree_left_empty
      r.toGeneTree_left_empty l.toGeneTree_spec_empty r.toGeneTree_spec_empty,
      ← wproAux_eq_wproSum col l, ← wproAux_eq_wproSum col r, species_univ_toGeneTree,
      species_univ_toGeneTree, wproAux]
    push_cast
    congr 2
    rw [cnt_eq, cnt_eq, cnt_eq]
    cases spec
    · simp
    · simp only [ite_true, mul_one]
      exact qiPro_eq_astralPro (fun j => univ.filter fun s => col s = some j) _ _ _

/-- **`w_pro` of Lemma 4 is that of lean4-astral-pro**: for the tripartition `P₀ | P₁ | P₂` that the
coloring `col` describes, `w_pro` of a gene tree `T` is `AstralPro.wPro` of the gene tree of
lean4-astral-pro with the leaves, clusters, species, left children and tags of `T`. -/
theorem wpro_eq_wPro [Fintype S] (col : S → Option (Fin 3)) (T : GTree S) :
    (wpro col T : ℝ) = AstralPro.wPro (fun _ : Fin 1 => T.toGeneTree)
      (univ.filter fun s => col s = some 0) (univ.filter fun s => col s = some 1)
      (univ.filter fun s => col s = some 2) := by
  rw [wpro, wproAux_eq_wproSum, wproSum, AstralPro.wPro, Fin.sum_univ_one]
  simp only [empty_union]
  rfl


end External.Zhang2020
