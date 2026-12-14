module

public import AstralPro2.External.Zhang2020.Defs
public import AstralPro.Score.Quartets

/-!
# ASTRAL-Pro: Proposition 1, proved

Proposition 1 of Zhang et al. 2020 (ASTRAL-Pro), stated in `AstralPro2.External.Zhang2020.Defs` in
the source's terms, proved from its formalization,
[lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro)
(`AstralPro.GeneTree.prop1`). That repository's gene trees carry the left child of each node; a
gene family tree here gives one by choosing a child, and the tags, the speciation-driven quartets,
the anchors and the equivalence of quartets agree.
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
    obtain ⟨C, hC, -, rfl⟩ := AstralPro.GeneTree.quartets_mem_restrict.1 hT
    have h3 : (C ∩ Q).card < Q.card := card_lt_card (ssubset_of_subset_of_ne inter_subset_right hTQ)
    exact ⟨C, hC, ⟨hT2, by omega⟩, rfl⟩
  · rintro ⟨C, hC, ⟨hP2, hP3⟩, rfl⟩
    refine ⟨C ∩ Q, AstralPro.GeneTree.quartets_mem_restrict.2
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

end External.Zhang2020
