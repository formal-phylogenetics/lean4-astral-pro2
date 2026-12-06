module

public import AstralPro2.Score.Weights

/-!
# Polytomies in gene trees

Zhang, Mirarab 2022, Section 2, feature (iv): "Unlike the original A-Pro that failed when input
trees were not binary, A-Pro2 randomly resolves polytomies; it tags resolved nodes as duplication
and hence ignores them."

A gene tree `G` with polytomies is a hierarchy of clusters, not necessarily binary, with tags on
its nodes. A resolution is a binary hierarchy `H` containing the clusters of `G`. The tags of the
resolution (`resolveTags G H`) keep those of the binary nodes of `G` (the clusters of `G` with two
children in `G`) and tag every other node of `H` as duplication: the nodes that the resolution
creates and the polytomies of `G` themselves, as ASTER's implementation of ASTRAL-Pro 2 does
(each node of the random binary resolution of a polytomy is marked, and a marked node is a
duplication). The per-locus quartet score does not depend on the resolution
(`perLocusScoreOn_resolveTags`): every SQ of a resolution has the LCAs of its triples at binary
nodes of `G` (`isSQ_resolveTags`), where all resolutions agree.

Tagging the polytomy itself as duplication matters: if it kept a speciation tag, a polytomy with
four leaves of four species would give an SQ whose topology is that of the random resolution.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The resolution `H` of the gene tree `G`, with the tags of ASTRAL-Pro 2: a node of `H` is a
speciation exactly when it is a node of `G` with two children in `G` tagged as speciation there;
the other nodes of `H` are duplications. -/
def resolveTags (G : GeneFamilyTree S) (H : Finset (Finset (Fin G.m))) : GeneFamilyTree S where
  m := G.m
  clusters := H
  species := G.species
  isSpeciation U :=
    decide (U ∈ G.clusters ∧ (childClusters G.clusters U).card = 2) && G.isSpeciation U

/-! ### Binary nodes of a hierarchy in a refinement -/

section Refinement

variable {X : Type*} [Fintype X] [DecidableEq X] {G H : Finset (Finset X)}

/-- A cluster with two children in a hierarchy `G` has the same children in any hierarchy `H`
containing `G`: they are disjoint clusters of `H` whose union is the cluster. -/
theorem childClusters_eq_of_card_childClusters_eq_two (hG : IsHierarchy G) (hH : IsHierarchy H)
    (hsub : G ⊆ H) {U : Finset X} (h2 : #(childClusters G U) = 2) :
    childClusters H U = childClusters G U := by
  obtain ⟨A, B, hAB, hch⟩ := card_eq_two.1 h2
  have hA : A ∈ childClusters G U := hch ▸ mem_insert_self _ _
  have hB : B ∈ childClusters G U := hch ▸ mem_insert_of_mem (mem_singleton_self _)
  have hAU := mem_childClusters.1 hA
  have hU2 : 2 ≤ #U := by
    have h1 := card_lt_card hAU.2.1
    have h2 := card_pos.2 (hG.2.2.1 A hAU.1)
    omega
  have hsup := hG.sup_childClusters hU2
  rw [hch, sup_insert, sup_singleton] at hsup
  rw [hch]
  exact hH.childClusters_eq_pair (hsub hAU.1) (hsub (mem_childClusters.1 hB).1)
    (hG.disjoint_of_mem_childClusters hA hB hAB) hsup

/-- If the smallest cluster of `G` containing `T` has two children in `G`, it is also the smallest
cluster containing `T` in any hierarchy `H` containing `G`. -/
theorem lca_eq_lca_of_card_childClusters_eq_two (hG : IsHierarchy G) (hH : IsHierarchy H)
    (hsub : G ⊆ H) {T : Finset X} (hT : T.Nonempty) (h2 : #(childClusters G (lca G T)) = 2) :
    lca H T = lca G T := by
  have hU : lca G T ∈ G := hG.lca_mem hT
  have hle : lca H T ⊆ lca G T := lca_subset (hsub hU) (subset_lca G T)
  by_contra hne
  obtain ⟨C, hC, hsubC⟩ :=
    hH.exists_mem_childClusters_superset (hH.lca_mem hT) (Finset.ssubset_iff_subset_ne.2 ⟨hle, hne⟩)
  rw [childClusters_eq_of_card_childClusters_eq_two hG hH hsub h2] at hC
  have hCG := mem_childClusters.1 hC
  exact not_subset_of_ssubset hCG.2.1 (lca_subset hCG.1 ((subset_lca H T).trans hsubC))

/-- The smallest cluster containing a set `R` with at least three elements is the smallest cluster
containing some three of its elements. -/
theorem exists_card_eq_three_lca_eq (hH : IsHierarchy H) {R : Finset X} (hR : 3 ≤ #R) :
    ∃ T ⊆ R, #T = 3 ∧ lca H T = lca H R := by
  have hRne : R.Nonempty := card_pos.1 (by omega)
  have hW : lca H R ∈ H := hH.lca_mem hRne
  have hW2 : 2 ≤ #(lca H R) := le_trans (by omega) (card_le_card (subset_lca H R))
  obtain ⟨r, hr⟩ := hRne
  obtain ⟨C₁, hC₁, hrC₁⟩ := hH.exists_mem_childClusters hW2 (subset_lca H R hr)
  have hRC₁ : ¬ R ⊆ C₁ := fun h => not_subset_of_ssubset (mem_childClusters.1 hC₁).2.1
    (lca_subset (mem_childClusters.1 hC₁).1 h)
  obtain ⟨s, hs, hsC₁⟩ := not_subset.1 hRC₁
  obtain ⟨C₂, hC₂, hsC₂⟩ := hH.exists_mem_childClusters hW2 (subset_lca H R hs)
  have hC₁₂ : C₁ ≠ C₂ := by
    rintro rfl
    exact hsC₁ hsC₂
  have hrs : r ≠ s := by
    rintro rfl
    exact hsC₁ hrC₁
  have hpair := hH.lca_pair_eq_of_mem_childClusters hW hC₁ hC₂ hC₁₂ hrC₁ hsC₂
  obtain ⟨t, ht, htrs⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt card_le_two (by omega : 2 < #R) : #({r, s} : Finset X) < #R)
  have hTR : insert t {r, s} ⊆ R := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨ht, hr, hs⟩
  refine ⟨insert t {r, s}, hTR, ?_, Subset.antisymm (lca_mono H hTR) ?_⟩
  · rw [card_insert_of_notMem htrs, card_pair hrs]
  · rw [← hpair]
    exact lca_mono H (subset_insert _ _)

/-- The smallest cluster containing the union of the smallest clusters containing the members of
a family of nonempty sets is the smallest cluster containing their union. -/
theorem lca_sup_image_lca (hH : IsHierarchy H) {F : Finset (Finset X)}
    (hF : ∀ P ∈ F, P.Nonempty) : lca H ((F.image (lca H)).sup id) = lca H (F.sup id) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  refine Subset.antisymm ?_ (lca_mono H (Finset.sup_le fun P hP => ?_))
  · have hne : (F.sup id).Nonempty :=
      (hF P₀ hP₀).mono (le_sup (f := id) hP₀)
    refine lca_subset (hH.lca_mem hne) (Finset.sup_le fun B hB => ?_)
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hB
    exact lca_mono H (le_sup (f := id) hP)
  · exact (subset_lca H P).trans (le_sup (f := id) (mem_image_of_mem _ hP))

/-- For a quartet `Q` of a binary hierarchy `H`, the sets `U ∩ Q` with two or three elements, for
`U` a cluster of `H`, cover at least three elements of `Q`: the two children of the LCA of `Q`
split it into one and three elements or into two and two. -/
theorem three_le_card_sup_filter_image_inter (hH : IsBinaryHierarchy H) {Q : Finset X}
    (hQ : #Q = 4) :
    3 ≤ #(((H.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id) := by
  have hQne : Q.Nonempty := card_pos.1 (by omega)
  have hW2 : 2 ≤ #(lca H Q) := le_trans (by omega) (card_le_card (subset_lca H Q))
  obtain ⟨B, hB, C, hC, hBC, hBCW⟩ := hH.2 _ (hH.1.lca_mem hQne) hW2
  have hQBC : B ∩ Q ∪ C ∩ Q = Q := by
    rw [← union_inter_distrib_right, hBCW]
    exact inter_eq_right.2 (subset_lca H Q)
  have hcard : #(B ∩ Q) + #(C ∩ Q) = 4 := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hBC), hQBC, hQ]
  have hmeet : ∀ D ∈ H, ∀ E ∈ H, Disjoint D E → D ∪ E = lca H Q → 1 ≤ #(D ∩ Q) := by
    intro D hD E hE hDE hDEW
    by_contra h0
    have hDQ : D ∩ Q = ∅ := card_eq_zero.1 (by omega)
    have hQE : Q ⊆ E := fun x hx => by
      have hxW : x ∈ D ∪ E := hDEW ▸ subset_lca H Q hx
      rcases mem_union.1 hxW with h | h
      · exact absurd (mem_inter.2 ⟨h, hx⟩) (hDQ ▸ notMem_empty x)
      · exact h
    obtain ⟨d, hd⟩ := hH.1.2.2.1 D hD
    exact disjoint_left.1 hDE hd (lca_subset hE hQE (hDEW ▸ mem_union_left _ hd))
  have hB1 := hmeet B hB C hC hBC hBCW
  have hC1 := hmeet C hC B hB hBC.symm (by rw [union_comm, hBCW])
  have hmem : ∀ D ∈ H, 2 ≤ #(D ∩ Q) → #(D ∩ Q) ≤ 3 →
      D ∩ Q ⊆ ((H.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id :=
    fun D hD h2 h3 => le_sup (f := id) (mem_filter.2 ⟨mem_image_of_mem _ hD, h2, h3⟩)
  rcases (by omega : #(B ∩ Q) = 1 ∨ #(B ∩ Q) = 2 ∨ #(B ∩ Q) = 3) with h | h | h
  · exact le_trans (by omega) (card_le_card (hmem C hC (by omega) (by omega)))
  · calc 3 ≤ #(B ∩ Q ∪ C ∩ Q) := by rw [hQBC, hQ]; omega
      _ ≤ _ := card_le_card (union_subset (hmem B hB (by omega) (by omega))
          (hmem C hC (by omega) (by omega)))
  · exact le_trans (by omega) (card_le_card (hmem B hB (by omega) (by omega)))

/-- Two filtered images of a finite set have the same cardinality when the filters agree and the
maps agree on the elements kept. -/
theorem card_image_filter_eq {α β : Type*} {_ : DecidableEq β} (s : Finset α) {p q : α → Prop}
    {_ : DecidablePred p} {_ : DecidablePred q} {f g : α → β} (hpq : ∀ x ∈ s, p x ↔ q x)
    (hfg : ∀ x ∈ s, p x → f x = g x) :
    ((s.filter p).image f).card = ((s.filter q).image g).card := by
  rw [← filter_congr hpq]
  exact congrArg card (image_congr fun x hx => hfg x (mem_filter.1 hx).1 (mem_filter.1 hx).2)

end Refinement

/-! ### The tags of a resolution -/

omit [Fintype S] [DecidableEq S] in
/-- A node of a resolution is a speciation exactly when it is a node of `G` with two children in
`G` tagged as speciation in `G`. -/
theorem resolveTags_isSpeciation_eq_true {G : GeneFamilyTree S} {H : Finset (Finset (Fin G.m))}
    {U : Finset (Fin G.m)} : (resolveTags G H).isSpeciation U = true ↔
      (U ∈ G.clusters ∧ #(childClusters G.clusters U) = 2) ∧ G.isSpeciation U = true := by
  simp [resolveTags]

/-- The tags of a resolution satisfy Definition 1 of Zhang et al. 2020 when those of the binary
nodes of `G` do. -/
theorem isTagged_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    (htag : ∀ U ∈ G.clusters, (childClusters G.clusters U).card = 2 → G.isSpeciation U = true →
      ∀ A ∈ childClusters G.clusters U, ∀ B ∈ childClusters G.clusters U, A ≠ B →
        Disjoint (G.speciesOf A) (G.speciesOf B))
    {H : Finset (Finset (Fin G.m))} (hH : IsBinaryHierarchy H) (hsub : G.clusters ⊆ H) :
    (resolveTags G H).IsTagged := by
  refine ⟨hH, fun U _ hspec A hA B hB hAB => ?_⟩
  obtain ⟨⟨hUG, h2⟩, hs⟩ := resolveTags_isSpeciation_eq_true.1 hspec
  have hch := childClusters_eq_of_card_childClusters_eq_two hG hH.1 hsub h2
  change A ∈ childClusters H U at hA
  change B ∈ childClusters H U at hB
  rw [hch] at hA hB
  exact htag U hUG h2 hs A hA B hB hAB

/-- **The resolved nodes are ignored**: in a resolution of `G`, the LCA of any three gene copies of
an SQ is a cluster of `G` with two children in `G`, and the same cluster in every resolution. -/
theorem isSQ_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H : Finset (Finset (Fin G.m))} (hH : IsBinaryHierarchy H) (hsub : G.clusters ⊆ H)
    {Q : Finset (Fin G.m)} (hQ : (resolveTags G H).IsSQ Q) {T : Finset (Fin G.m)} (hTQ : T ⊆ Q)
    (hT : T.card = 3) :
    lca H T ∈ G.clusters ∧ (childClusters G.clusters (lca H T)).card = 2 ∧
      lca H T = lca G.clusters T := by
  obtain ⟨⟨hmem, h2⟩, -⟩ := resolveTags_isSpeciation_eq_true.1 (hQ.2.2 T hTQ hT)
  have hTne : T.Nonempty := card_pos.1 (by omega)
  refine ⟨hmem, h2, ((hG.lca_eq_iff hTne).2 ⟨hmem, subset_lca _ _, fun D hD hTD => ?_⟩).symm⟩
  exact lca_subset (hsub hD) hTD

/-! ### An SQ of one resolution is an SQ of every resolution, with the same class and topology -/

/-- The LCA in `G` of three gene copies of an SQ of a resolution has two children in `G`. -/
theorem card_childClusters_lca_of_isSQ_resolveTags {G : GeneFamilyTree S}
    (hG : IsHierarchy G.clusters) {H : Finset (Finset (Fin G.m))} (hH : IsBinaryHierarchy H)
    (hsub : G.clusters ⊆ H) {Q : Finset (Fin G.m)} (hQ : (resolveTags G H).IsSQ Q)
    {T : Finset (Fin G.m)} (hTQ : T ⊆ Q) (hT : T.card = 3) :
    #(childClusters G.clusters (lca G.clusters T)) = 2 := by
  obtain ⟨-, h2, heq⟩ := isSQ_resolveTags hG hH hsub hQ hTQ hT
  rwa [← heq]

/-- An SQ of a resolution `H₁` of `G` is an SQ of any other resolution `H₂`: the LCAs of its
triples are the same nodes of `G` in both. -/
theorem isSQ_resolveTags_of_isSQ {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hsub₁ : G.clusters ⊆ H₁)
    (hH₂ : IsHierarchy H₂) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) : (resolveTags G H₂).IsSQ Q := by
  refine ⟨hQ.1, hQ.2.1, fun (T : Finset (Fin G.m)) hTQ (hT : #T = 3) => ?_⟩
  have hTne : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨-, h2, heq⟩ := isSQ_resolveTags hG hH₁ hsub₁ hQ hTQ hT
  rw [heq] at h2
  have e : lca H₂ T = lca H₁ T := by
    rw [lca_eq_lca_of_card_childClusters_eq_two hG hH₂ hsub₂ hTne h2, ← heq]
  exact (congrArg (resolveTags G H₂).isSpeciation e).trans (hQ.2.2 T hTQ hT)

/-- For an SQ `Q` of a resolution `H₁` of `G`, every set `U ∩ Q` with two or three elements, for
`U` a cluster of `H₁`, is `V ∩ Q` for a cluster `V` of `G`, hence for a cluster of any resolution
`H₂`. -/
theorem mem_image_inter_of_isSQ_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hsub₁ : G.clusters ⊆ H₁)
    (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)} (hQ : (resolveTags G H₁).IsSQ Q)
    {U : Finset (Fin G.m)} (hU : U ∈ H₁) (h2 : 2 ≤ #(U ∩ Q)) (h3 : #(U ∩ Q) ≤ 3) :
    U ∩ Q ∈ H₂.image (· ∩ Q) := by
  have hne : (U ∩ Q).Nonempty := card_pos.1 (by omega)
  refine mem_image.2 ⟨lca G.clusters (U ∩ Q), hsub₂ (hG.lca_mem hne), ?_⟩
  refine Subset.antisymm ?_ (subset_inter (subset_lca _ _) inter_subset_right)
  rcases (by omega : #(U ∩ Q) = 2 ∨ #(U ∩ Q) = 3) with hP | hP
  · intro y hy
    obtain ⟨hyV, hyQ⟩ := mem_inter.1 hy
    by_contra hyP
    have hyU : y ∉ U := fun h => hyP (mem_inter.2 ⟨h, hyQ⟩)
    have hTQ : insert y (U ∩ Q) ⊆ Q := insert_subset hyQ inter_subset_right
    have hT : #(insert y (U ∩ Q)) = 3 := by rw [card_insert_of_notMem hyP, hP]
    obtain ⟨hWG, h2W, hWeq⟩ := isSQ_resolveTags hG hH₁ hsub₁ hQ hTQ hT
    have hPW : lca G.clusters (U ∩ Q) = lca H₁ (insert y (U ∩ Q)) := by
      rw [hWeq]
      exact Subset.antisymm (lca_mono _ (subset_insert _ _))
        (lca_subset (hG.lca_mem hne) (insert_subset hyV (subset_lca _ _)))
    obtain ⟨a, ha⟩ := hne
    have haW : a ∈ lca H₁ (insert y (U ∩ Q)) := subset_lca _ _ (mem_insert_of_mem ha)
    have hyW : y ∈ lca H₁ (insert y (U ∩ Q)) := subset_lca _ _ (mem_insert_self _ _)
    rcases hH₁.1.subset_or_subset_of_mem hU (hsub₁ hWG) (mem_inter.1 ha).1 haW with h | h
    · have hUW : U ⊂ lca H₁ (insert y (U ∩ Q)) :=
        Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hyU (e ▸ hyW)⟩
      obtain ⟨C, hC, hUC⟩ := hH₁.1.exists_mem_childClusters_superset hU hUW
      rw [childClusters_eq_of_card_childClusters_eq_two hG hH₁.1 hsub₁ h2W] at hC
      have hCG := mem_childClusters.1 hC
      refine not_subset_of_ssubset hCG.2.1 ?_
      rw [← hPW]
      exact lca_subset hCG.1 (inter_subset_left.trans hUC)
    · exact hyU (h hyW)
  · obtain ⟨-, -, heq⟩ := isSQ_resolveTags hG hH₁ hsub₁ hQ inter_subset_right hP
    rw [← heq]
    exact inter_subset_inter (lca_subset hU inter_subset_left) Subset.rfl

/-- An SQ of two resolutions has the same sets `U ∩ Q` with two or three elements in both. -/
theorem filter_image_inter_resolveTags_eq {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) {p : Finset (Fin G.m) → Prop} [DecidablePred p]
    (hp : ∀ P, p P → 2 ≤ #P ∧ #P ≤ 3) :
    (H₁.image (· ∩ Q)).filter p = (H₂.image (· ∩ Q)).filter p := by
  have hQ₂ := isSQ_resolveTags_of_isSQ hG hH₁ hsub₁ hH₂.1 hsub₂ hQ
  ext P
  simp only [mem_filter]
  refine ⟨fun ⟨hP, hpP⟩ => ⟨?_, hpP⟩, fun ⟨hP, hpP⟩ => ⟨?_, hpP⟩⟩
  · obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
    exact mem_image_inter_of_isSQ_resolveTags hG hH₁ hsub₁ hsub₂ hQ hU (hp _ hpP).1 (hp _ hpP).2
  · obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
    exact mem_image_inter_of_isSQ_resolveTags hG hH₂ hsub₂ hsub₁ hQ₂ hU (hp _ hpP).1 (hp _ hpP).2

/-- An SQ of two resolutions has the same cherries in both. -/
theorem cherries_resolveTags_eq {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) :
    (resolveTags G H₁).cherries Q = (resolveTags G H₂).cherries Q :=
  filter_image_inter_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ hQ (p := fun P => #P = 2)
    fun P (hP : #P = 2) => by omega

/-- An SQ of two resolutions has the same anchor LCA in both: in each, it is the LCA of the union
`R` of the sets `U ∩ Q` with two or three elements, which are the same in both; `R` has at least
three elements, so its LCA in `G` is that of three gene copies of `Q`, a node of `G` with two
children, and the LCA of `R` in each resolution. -/
theorem anchorLCA_resolveTags_eq {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) :
    (resolveTags G H₁).anchorLCA Q = (resolveTags G H₂).anchorLCA Q := by
  have hF := filter_image_inter_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ hQ
    (p := fun P => 2 ≤ P.card ∧ P.card ≤ 3) fun P hP => hP
  have hFne : ∀ P ∈ (H₁.image (· ∩ Q)).filter (fun P => 2 ≤ P.card ∧ P.card ≤ 3),
      P.Nonempty := fun P hP => card_pos.1 (by have := (mem_filter.1 hP).2; omega)
  have h₁ : (resolveTags G H₁).anchorLCA Q =
      lca H₁ (((H₁.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id) :=
    lca_sup_image_lca hH₁.1 hFne
  have h₂ : (resolveTags G H₂).anchorLCA Q =
      lca H₂ (((H₁.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id) := by
    rw [hF] at hFne ⊢
    exact lca_sup_image_lca hH₂.1 hFne
  rw [h₁, h₂]
  have hRQ : ((H₁.image (· ∩ Q)).filter fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id ⊆ Q := by
    refine Finset.sup_le fun P hP => ?_
    obtain ⟨U, -, rfl⟩ := mem_image.1 (mem_filter.1 hP).1
    exact inter_subset_right
  have hR3 := three_le_card_sup_filter_image_inter hH₁ hQ.1
  obtain ⟨T, hTR, hT, hTeq⟩ := exists_card_eq_three_lca_eq hG hR3
  have h2 := card_childClusters_lca_of_isSQ_resolveTags hG hH₁ hsub₁ hQ (hTR.trans hRQ) hT
  rw [hTeq] at h2
  have hRne := card_pos.1 (by omega : 0 < #(((H₁.image (· ∩ Q)).filter
    fun P => 2 ≤ P.card ∧ P.card ≤ 3).sup id))
  rw [lca_eq_lca_of_card_childClusters_eq_two hG hH₁.1 hsub₁ hRne h2,
    lca_eq_lca_of_card_childClusters_eq_two hG hH₂.1 hsub₂ hRne h2]

/-- An SQ of two resolutions matches a tree `T` in one if and only if it does in the other. -/
theorem matches_resolveTags_iff {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) (T : Finset (Finset S)) :
    (resolveTags G H₁).Matches T Q ↔ (resolveTags G H₂).Matches T Q := by
  unfold GeneFamilyTree.Matches
  rw [cherries_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ hQ]
  rfl

/-- An SQ of two resolutions has the same equivalence class in both. -/
theorem classOf_resolveTags_eq {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) {Q : Finset (Fin G.m)}
    (hQ : (resolveTags G H₁).IsSQ Q) :
    (resolveTags G H₁).classOf Q = (resolveTags G H₂).classOf Q := by
  unfold GeneFamilyTree.classOf
  rw [anchorLCA_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ hQ]
  rfl

/-- **Polytomies are resolved without effect** (`feat:polytomy`; Zhang, Mirarab 2022, Section 2,
feature (iv)): the per-locus quartet score of any tree `T`, on any set `C` of species, is the same
for every binary resolution of the gene tree `G`, with the tags of ASTRAL-Pro 2. -/
theorem perLocusScoreOn_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (C : Finset S) (T : Finset (Finset S)) :
    perLocusScoreOn C (resolveTags G H₁) T = perLocusScoreOn C (resolveTags G H₂) T := by
  have h₂₁ : ∀ Q : Finset (Fin G.m), (resolveTags G H₂).IsSQ Q → (resolveTags G H₁).IsSQ Q :=
    fun Q hQ => isSQ_resolveTags_of_isSQ hG hH₂ hsub₂ hH₁.1 hsub₁ hQ
  refine card_image_filter_eq univ (fun Q _ => ⟨fun ⟨hQ, hC, hM⟩ => ?_, fun ⟨hQ, hC, hM⟩ => ?_⟩)
    (fun Q _ h => classOf_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ h.1)
  · exact ⟨isSQ_resolveTags_of_isSQ hG hH₁ hsub₁ hH₂.1 hsub₂ hQ, hC,
      (matches_resolveTags_iff hG hH₁ hH₂ hsub₁ hsub₂ hQ T).1 hM⟩
  · exact ⟨h₂₁ Q hQ, hC, (matches_resolveTags_iff hG hH₁ hH₂ hsub₁ hsub₂ (h₂₁ Q hQ) T).2 hM⟩

/-- The per-locus quartet score of Zhang et al. 2020 is the same for every binary resolution. -/
theorem perLocusScore_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  have h₂₁ : ∀ Q : Finset (Fin G.m), (resolveTags G H₂).IsSQ Q → (resolveTags G H₁).IsSQ Q :=
    fun Q hQ => isSQ_resolveTags_of_isSQ hG hH₂ hsub₂ hH₁.1 hsub₁ hQ
  refine card_image_filter_eq univ (fun Q _ => ⟨fun ⟨hQ, hM⟩ => ?_, fun ⟨hQ, hM⟩ => ?_⟩)
    (fun Q _ h => classOf_resolveTags_eq hG hH₁ hH₂ hsub₁ hsub₂ h.1)
  · exact ⟨isSQ_resolveTags_of_isSQ hG hH₁ hsub₁ hH₂.1 hsub₂ hQ,
      (matches_resolveTags_iff hG hH₁ hH₂ hsub₁ hsub₂ hQ T).1 hM⟩
  · exact ⟨h₂₁ Q hQ, (matches_resolveTags_iff hG hH₁ hH₂ hsub₁ hsub₂ (h₂₁ Q hQ) T).2 hM⟩

end AstralPro2
