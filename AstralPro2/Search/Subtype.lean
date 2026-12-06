module

public import AstralPro2.External.ZhangMirarab2022.Defs
public import Phylogenetics.Tree.Splice

/-!
# Trees on a set of species, as trees on its subtype

The search of ASTRAL-Pro 2 builds rooted trees on a set `Z : Finset X` of species, given by their
clusters as families of subsets of `X`, and scores them by the quartets on `Z`, with the weights
`restrictWeight Z w`. Nearest-neighbor interchanges and ASTRAL's dynamic program are defined for
unrooted trees on a whole type, and run at the subtype `↥Z`. This file passes between the two.

* `restrictClusters Z` (of `Phylogenetics.Hierarchy.Defs`) takes a family on `X` to `↥Z`: the
  traces on `Z` of the clusters that meet `Z`. `ofSub` takes a family on `↥Z` to `X`: the images of
  its clusters under `Subtype.val`. On the clusters of a tree on `Z` they are inverse to each other
  (`ofSub_restrictClusters`, `restrictClusters_ofSub`).
* `IsBinaryClusterTree.restrict` and `IsBinaryClusterTree.lift`: the binary rooted trees on
  `Z` are the binary rooted trees on all of `↥Z`.
  `IsBinaryClusterTree.isBinaryHierarchy_restrictClusters`,
  `IsBinaryClusterTree.isBinaryTree_unroot_restrictClusters` and
  `isBinaryClusterTree_ofSub_of_isBinaryHierarchy` state this in the forms that the search uses.
* A quartet tree on `↥Z` is carried to `X` by `QuartetTree.map Subtype.val_injective` (of
  `Phylogenetics.Tree.Splice`), which is injective; each quartet tree of `X` with taxa in `Z` is
  the image of exactly one quartet tree on `↥Z` (`QuartetTree.existsUnique_map_val`).
  `subWeight Z w` reads the weights `w` on the quartet trees of `↥Z`.
* The scores. A family on `↥Z` and its image in `X` display the same quartet trees
  (`displays_ofSub_iff`) and have the same score (`quartetSupport_subWeight`). Unrooting a family
  keeps the quartet trees displayed (`quartetSupport_unroot`), and so does rooting a family closed
  under complements, such as an unrooted tree, at a taxon (`quartetSupport_rootedAt`). Hence an
  unrooted tree on `↥Z` has the score of its rooting at a taxon read in `X`
  (`quartetSupport_subWeight_rootedAt`), and a rooted tree on `Z`, carried to `↥Z` and unrooted,
  keeps its score (`quartetSupport_subWeight_unroot_restrictClusters`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics External.ZhangMirarab2022
open scoped Classical

namespace AstralPro2

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Families of clusters on the subtype -/

/-- A family of clusters on the subtype `↥Z`, as a family on `X`: the images of its clusters under
`Subtype.val`. The map the other way is `restrictClusters Z`. -/
def ofSub {Z : Finset X} (H : Finset (Finset ↥Z)) : Finset (Finset X) :=
  H.image fun A => A.map (Function.Embedding.subtype _)

section OfSub

variable {Z : Finset X}

omit [Fintype X] in
theorem mem_ofSub {H : Finset (Finset ↥Z)} {A : Finset X} :
    A ∈ ofSub H ↔ ∃ B ∈ H, B.map (Function.Embedding.subtype _) = A := by
  simp only [ofSub, mem_image]

omit [Fintype X] in
theorem map_mem_ofSub {H : Finset (Finset ↥Z)} {B : Finset ↥Z} :
    B.map (Function.Embedding.subtype _) ∈ ofSub H ↔ B ∈ H :=
  (map_injective _).mem_finset_image

omit [Fintype X] in
theorem subset_of_mem_ofSub {H : Finset (Finset ↥Z)} {A : Finset X} (hA : A ∈ ofSub H) :
    A ⊆ Z := by
  obtain ⟨B, -, rfl⟩ := mem_ofSub.1 hA
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  exact y.2

omit [Fintype X] in
/-- The trace on `Z` of the image of a set of elements of `↥Z` is that set. -/
theorem subtype_map_subtype (B : Finset ↥Z) :
    (B.map (Function.Embedding.subtype _)).subtype (· ∈ Z) = B := by
  ext x
  simp

omit [Fintype X] in
theorem mem_ofSub_iff {H : Finset (Finset ↥Z)} {A : Finset X} :
    A ∈ ofSub H ↔ A ⊆ Z ∧ A.subtype (· ∈ Z) ∈ H := by
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_ofSub.1 hA
    exact ⟨subset_of_mem_ofSub hA, by rwa [subtype_map_subtype]⟩
  · rintro ⟨hAZ, hA⟩
    rw [← subtype_map_of_mem hAZ]
    exact map_mem_ofSub.2 hA

omit [Fintype X] in
/-- The traces on `Z` of a family, read in `X`: the intersections with `Z` of its clusters that meet
`Z`. -/
theorem ofSub_restrictClusters_eq (H : Finset (Finset X)) :
    ofSub (restrictClusters Z H) = (H.filter fun A => (A ∩ Z).Nonempty).image (· ∩ Z) := by
  unfold ofSub restrictClusters
  rw [image_image]
  exact image_congr fun A _ => map_subtype_eq_inter Z A

omit [Fintype X] in
/-- A family of nonempty subsets of `Z`, carried to `↥Z` and back, is unchanged. -/
theorem ofSub_restrictClusters {H : Finset (Finset X)} (hZ : ∀ A ∈ H, A ⊆ Z)
    (hne : ∀ A ∈ H, A.Nonempty) : ofSub (restrictClusters Z H) = H := by
  rw [ofSub_restrictClusters_eq, filter_true_of_mem fun A hA => by
    rw [inter_eq_left.2 (hZ A hA)]
    exact hne A hA]
  conv_rhs => rw [← image_id (s := H)]
  exact image_congr fun A hA => inter_eq_left.2 (hZ A hA)

omit [Fintype X] in
/-- A family of nonempty sets on `↥Z`, carried to `X` and back, is unchanged. -/
theorem restrictClusters_ofSub {H : Finset (Finset ↥Z)} (hne : ∀ A ∈ H, A.Nonempty) :
    restrictClusters Z (ofSub H) = H := by
  ext C
  rw [mem_restrictClusters]
  constructor
  · rintro ⟨A, hA, -, rfl⟩
    obtain ⟨B, hB, rfl⟩ := mem_ofSub.1 hA
    rwa [subtype_map_subtype]
  · intro hC
    refine ⟨C.map (Function.Embedding.subtype _), map_mem_ofSub.2 hC, ?_, subtype_map_subtype C⟩
    obtain ⟨x, hx⟩ := hne C hC
    exact ⟨x.1, mem_inter.2 ⟨mem_map_of_mem _ hx, x.2⟩⟩

end OfSub

/-! ### Binary rooted trees on `Z` and on `↥Z` -/

omit [Fintype X] in
/-- A binary cluster tree goes along an embedding of the taxa. -/
theorem IsBinaryClusterTree.map {Y : Type*} [Fintype Y] [DecidableEq Y] (f : X ↪ Y)
    {𝒞 : Finset (Finset X)} {𝒟 : Finset (Finset Y)} (h𝒞 : ∀ A ∈ 𝒞, A.map f ∈ 𝒟) {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) :
    IsBinaryClusterTree 𝒟 (C.map f) (R.image fun A => A.map f) := by
  induction h with
  | leaf x =>
    rw [map_singleton, image_singleton, map_singleton]
    exact .leaf (f x)
  | node hA hB hAB _ _ ihA ihB =>
    rw [image_insert, image_union, map_union]
    exact .node (h𝒞 _ hA) (h𝒞 _ hB) ((disjoint_map f).2 hAB) ihA ihB

omit [Fintype X] in
/-- A binary cluster tree on taxa in `Z` gives, by the traces on `Z` of its clusters, a binary
cluster tree on `↥Z`. -/
theorem IsBinaryClusterTree.subtype {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) {Z : Finset X} (hCZ : C ⊆ Z) :
    IsBinaryClusterTree univ (C.subtype (· ∈ Z)) (R.image fun A => A.subtype (· ∈ Z)) := by
  induction h with
  | leaf x =>
    have hx : x ∈ Z := hCZ (mem_singleton_self x)
    have e : ({x} : Finset X).subtype (· ∈ Z) = {⟨x, hx⟩} := by
      ext y
      simp [Subtype.ext_iff]
    rw [image_singleton, e]
    exact .leaf _
  | @node A B RA RB _ _ hAB _ _ ihA ihB =>
    have e : (A ∪ B).subtype (· ∈ Z) = A.subtype (· ∈ Z) ∪ B.subtype (· ∈ Z) := by
      ext y
      simp
    rw [image_insert, image_union, e]
    refine .node (mem_univ _) (mem_univ _) ?_ (ihA (subset_union_left.trans hCZ))
      (ihB (subset_union_right.trans hCZ))
    exact disjoint_left.2 fun y hyA hyB =>
      disjoint_left.1 hAB (mem_subtype.1 hyA) (mem_subtype.1 hyB)

omit [Fintype X] in
/-- **A binary rooted tree on `Z` is a binary rooted tree on all of `↥Z`.** -/
theorem IsBinaryClusterTree.restrict {𝒞 : Finset (Finset X)} {Z : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 Z R) :
    IsBinaryClusterTree univ univ (restrictClusters Z R) := by
  have h' := IsBinaryClusterTree.subtype h (Subset.refl Z)
  have e1 : Z.subtype (· ∈ Z) = univ := subtype_eq_univ.2 fun _ ha => ha
  have e2 : restrictClusters Z R = R.image fun A => A.subtype (· ∈ Z) := by
    unfold restrictClusters
    rw [filter_true_of_mem fun A hA => by
      rw [inter_eq_left.2 (h.subset A hA)]
      exact h.nonempty A hA]
  rwa [e1, ← e2] at h'

omit [Fintype X] in
/-- A binary rooted tree on `Z`, carried to `↥Z`, is a binary hierarchy. -/
theorem IsBinaryClusterTree.isBinaryHierarchy_restrictClusters {𝒞 : Finset (Finset X)}
    {Z : Finset X} {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 Z R) :
    IsBinaryHierarchy (restrictClusters Z R) :=
  isBinaryHierarchy_iff_card_childClusters.2
    ⟨(IsBinaryClusterTree.restrict h).isHierarchy,
      (IsBinaryClusterTree.restrict h).binary⟩

omit [Fintype X] in
/-- A binary rooted tree on `Z`, carried to `↥Z` and unrooted, is a binary tree. -/
theorem IsBinaryClusterTree.isBinaryTree_unroot_restrictClusters {𝒞 : Finset (Finset X)}
    {Z : Finset X} {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 Z R) :
    IsBinaryTree (unroot (restrictClusters Z R)) :=
  (IsBinaryClusterTree.restrict h).isBinaryTree_unroot

omit [Fintype X] in
/-- The clusters of a binary rooted tree on `Z`, carried to `↥Z` and back, are unchanged. -/
theorem IsBinaryClusterTree.ofSub_restrictClusters {𝒞 : Finset (Finset X)} {Z : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 Z R) :
    ofSub (restrictClusters Z R) = R :=
  AstralPro2.ofSub_restrictClusters h.subset h.nonempty

omit [Fintype X] [DecidableEq X] in
/-- All of `↥Z`, read in `X`, is `Z`. -/
theorem univ_map_subtype_eq (Z : Finset X) :
    (univ : Finset ↥Z).map (Function.Embedding.subtype _) = Z := by
  ext x
  simp

/-- **A binary rooted tree on all of `↥Z` is a binary rooted tree on `Z`.** -/
theorem IsBinaryClusterTree.lift {Z : Finset X} {𝒞 H : Finset (Finset ↥Z)}
    (h : IsBinaryClusterTree 𝒞 univ H) : IsBinaryClusterTree univ Z (ofSub H) := by
  have h' := IsBinaryClusterTree.map (Function.Embedding.subtype (· ∈ Z)) (𝒟 := univ)
    (fun _ _ => mem_univ _) h
  rwa [univ_map_subtype_eq] at h'

/-- A binary hierarchy on `↥Z`, read in `X`, is a binary rooted tree on `Z`. -/
theorem isBinaryClusterTree_ofSub_of_isBinaryHierarchy {Z : Finset X} {H : Finset (Finset ↥Z)}
    (hH : IsBinaryHierarchy H) : IsBinaryClusterTree univ Z (ofSub H) := by
  obtain ⟨hH, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hH
  exact IsBinaryClusterTree.lift
    (IsBinaryClusterTree.of_isHierarchy (𝒞 := univ) hH hbin fun U _ _ => mem_univ U)

/-! ### Quartet trees on the subtype -/

omit [Fintype X] in
/-- A quartet tree on `↥Z`, read in `X`, has its taxa in `Z`. -/
theorem QuartetTree.taxa_map_val_subset {Z : Finset X} (s : QuartetTree ↥Z) :
    (s.map Subtype.val_injective).taxa ⊆ Z := by
  rw [QuartetTree.map_taxa]
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_image.1 hx
  exact y.2

omit [Fintype X] in
/-- **The quartet trees of `X` with taxa in `Z` are those of `↥Z`**: each is the image of exactly
one quartet tree on `↥Z`. -/
theorem QuartetTree.existsUnique_map_val {Z : Finset X} (s : QuartetTree X) (hs : s.taxa ⊆ Z) :
    ∃! t : QuartetTree ↥Z, t.map Subtype.val_injective = s := by
  obtain ⟨t, ht⟩ := QuartetTree.exists_map_eq Subtype.val_injective s fun x hx =>
    mem_image.2 ⟨⟨x, hs hx⟩, mem_univ _, rfl⟩
  exact ⟨t, ht, fun t' ht' => QuartetTree.map_injective Subtype.val_injective (ht'.trans ht.symm)⟩

omit [Fintype X] in
/-- A quartet tree of `X` comes from `↥Z` exactly when its taxa lie in `Z`. -/
theorem QuartetTree.exists_map_val_eq_iff {Z : Finset X} (s : QuartetTree X) :
    (∃ t : QuartetTree ↥Z, t.map Subtype.val_injective = s) ↔ s.taxa ⊆ Z := by
  constructor
  · rintro ⟨t, rfl⟩
    exact QuartetTree.taxa_map_val_subset t
  · intro hs
    obtain ⟨t, ht, -⟩ := QuartetTree.existsUnique_map_val s hs
    exact ⟨t, ht⟩

/-- The weights `w` of the quartet trees of `X`, read on the quartet trees of `↥Z`. -/
def subWeight (Z : Finset X) (w : QuartetTree X → ℝ) (s : QuartetTree ↥Z) : ℝ :=
  w (s.map Subtype.val_injective)

/-! ### Scores -/

omit [Fintype X] in
/-- A family on `↥Z`, read in `X`, displays the image of a quartet tree on `↥Z` exactly when the
family displays the quartet tree. -/
theorem displays_ofSub_iff {Z : Finset X} (H : Finset (Finset ↥Z)) (s : QuartetTree ↥Z) :
    Displays (ofSub H) (s.map Subtype.val_injective) ↔ Displays H s := by
  have key : ∀ B : Finset ↥Z, B.map (Function.Embedding.subtype _) ∩
      (s.map Subtype.val_injective).taxa = (B ∩ s.taxa).image Subtype.val := by
    intro B
    rw [QuartetTree.map_taxa, image_inter _ _ Subtype.val_injective, map_eq_image]
    rfl
  constructor
  · rintro ⟨A, hA, hAs⟩
    obtain ⟨B, hB, rfl⟩ := mem_ofSub.1 hA
    rw [key, QuartetTree.map_val] at hAs
    exact ⟨B, hB, (image_injective Subtype.val_injective).mem_finset_image.1 hAs⟩
  · rintro ⟨B, hB, hBs⟩
    refine ⟨_, map_mem_ofSub.2 hB, ?_⟩
    rw [key, QuartetTree.map_val]
    exact mem_image_of_mem _ hBs

/-- **A family on `↥Z` and its image in `X` have the same score**, for the weights read on `↥Z`
and the weights restricted to `Z`. -/
theorem quartetSupport_subWeight {Z : Finset X} (w : QuartetTree X → ℝ)
    (H : Finset (Finset ↥Z)) :
    quartetSupport (subWeight Z w) H = quartetSupport (restrictWeight Z w) (ofSub H) := by
  unfold quartetSupport
  refine Fintype.sum_of_injective (QuartetTree.map Subtype.val_injective)
    (QuartetTree.map_injective Subtype.val_injective) _ _ ?_ ?_
  · intro s hs
    have : ¬ s.taxa ⊆ Z := fun h => hs ((QuartetTree.exists_map_val_eq_iff s).2 h)
    simp [restrictWeight, this]
  · intro t
    simp only [displays_ofSub_iff, restrictWeight, QuartetTree.taxa_map_val_subset t,
      ↓reduceIte, subWeight]

/-- The rest of the taxa of a quartet tree outside a set that cuts out one cherry is the other
cherry. -/
private theorem compl_inter_taxa_mem (s : QuartetTree X) {A : Finset X}
    (hA : A ∩ s.taxa ∈ s.val) : Aᶜ ∩ s.taxa ∈ s.val := by
  have e : Aᶜ ∩ s.taxa = s.taxa \ (A ∩ s.taxa) := by
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  rw [e]
  exact s.sdiff_mem hA

omit [Fintype X] in
/-- A set with at most one of the taxa of a quartet tree cuts out no cherry. -/
private theorem inter_taxa_notMem_of_card_le_one (s : QuartetTree X) {A : Finset X}
    (hA : A.card ≤ 1) : A ∩ s.taxa ∉ s.val := fun h => by
  have h2 := s.card_of_mem h
  have := card_le_card (inter_subset_left (s₁ := A) (s₂ := s.taxa))
  omega

omit [Fintype X] in
/-- A set containing all the taxa of a quartet tree cuts out no cherry. -/
private theorem inter_taxa_notMem_of_subset (s : QuartetTree X) {A : Finset X}
    (hA : s.taxa ⊆ A) : A ∩ s.taxa ∉ s.val := fun h => by
  have h2 := s.card_of_mem h
  rw [inter_eq_right.2 hA, s.card_taxa] at h2
  omega

/-- The sides of the splits of a family display the quartet trees that the family displays. -/
theorem displays_unroot_iff (H : Finset (Finset X)) (s : QuartetTree X) :
    Displays (unroot H) s ↔ Displays H s := by
  constructor
  · rintro ⟨A, hA, hAs⟩
    rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩
    · exact ⟨A, hA', hAs⟩
    · exact ⟨Aᶜ, hA', compl_inter_taxa_mem s hAs⟩
  · rintro ⟨A, hA, hAs⟩
    refine ⟨A, mem_unroot.2 (Or.inl ⟨hA, ?_⟩), hAs⟩
    rintro rfl
    exact inter_taxa_notMem_of_subset s (subset_univ _) hAs

/-- **Unrooting keeps the score**: a family and the sides of its splits have the same quartet
score, for any weights. -/
theorem quartetSupport_unroot (w : QuartetTree X → ℝ) (H : Finset (Finset X)) :
    quartetSupport w (unroot H) = quartetSupport w H := by
  unfold quartetSupport
  simp only [displays_unroot_iff]

/-- The rooting at `r` of a family closed under complements displays the quartet trees that the
family displays. -/
theorem displays_rootedAt_iff {T : Finset (Finset X)} (hT : ∀ A ∈ T, Aᶜ ∈ T) (r : X)
    (s : QuartetTree X) : Displays (rootedAt T r) s ↔ Displays T s := by
  constructor
  · rintro ⟨A, hA, hAs⟩
    rcases mem_rootedAt.1 hA with rfl | rfl | ⟨hA', -⟩
    · exact absurd hAs (inter_taxa_notMem_of_subset s (subset_univ _))
    · exact absurd hAs (inter_taxa_notMem_of_card_le_one s (card_singleton r).le)
    · exact ⟨A, hA', hAs⟩
  · rintro ⟨A, hA, hAs⟩
    by_cases hr : r ∈ A
    · exact ⟨Aᶜ, mem_rootedAt.2 (Or.inr (Or.inr ⟨hT A hA, by simpa using hr⟩)),
        compl_inter_taxa_mem s hAs⟩
    · exact ⟨A, mem_rootedAt.2 (Or.inr (Or.inr ⟨hA, hr⟩)), hAs⟩

/-- **Rooting keeps the score**: the rooting at any taxon of a family closed under complements,
such as an unrooted tree (`IsUnrootedTree.compl_mem`), has its quartet score, for any weights.
Closure under complements is needed: the rooting at `r` keeps only the sides avoiding `r`. -/
theorem quartetSupport_rootedAt (w : QuartetTree X → ℝ) {T : Finset (Finset X)}
    (hT : ∀ A ∈ T, Aᶜ ∈ T) (r : X) : quartetSupport w (rootedAt T r) = quartetSupport w T := by
  unfold quartetSupport
  simp only [displays_rootedAt_iff hT r]

/-- **An unrooted tree on `↥Z` has the score of its rooting at a taxon, read in `X`**, for the
weights read on `↥Z` and the weights restricted to `Z`. The hypothesis holds for every unrooted
tree (`IsUnrootedTree.compl_mem`). -/
theorem quartetSupport_subWeight_rootedAt {Z : Finset X} (w : QuartetTree X → ℝ)
    {T : Finset (Finset ↥Z)} (hT : ∀ A ∈ T, Aᶜ ∈ T) (z₀ : ↥Z) :
    quartetSupport (subWeight Z w) T =
      quartetSupport (restrictWeight Z w) (ofSub (rootedAt T z₀)) := by
  rw [← quartetSupport_subWeight, quartetSupport_rootedAt _ hT]

/-- The score for the weights restricted to `Z` depends only on the quartet trees on `Z` that are
displayed. -/
theorem quartetSupport_restrictWeight_congr {Z : Finset X} (w : QuartetTree X → ℝ)
    {T T' : Finset (Finset X)}
    (h : ∀ s : QuartetTree X, s.taxa ⊆ Z → (Displays T s ↔ Displays T' s)) :
    quartetSupport (restrictWeight Z w) T = quartetSupport (restrictWeight Z w) T' := by
  unfold quartetSupport restrictWeight
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.taxa ⊆ Z
  · simp only [h s hs]
  · simp [hs]

omit [Fintype X] in
/-- The traces on `Z` of a family, read in `X`, display the quartet trees on `Z` that the family
displays. -/
theorem displays_ofSub_restrictClusters_iff {Z : Finset X} (R : Finset (Finset X))
    {s : QuartetTree X} (hs : s.taxa ⊆ Z) :
    Displays (ofSub (restrictClusters Z R)) s ↔ Displays R s := by
  have e : ∀ A : Finset X, A ∩ Z ∩ s.taxa = A ∩ s.taxa := fun A => by
    rw [inter_assoc, inter_eq_right.2 hs]
  rw [ofSub_restrictClusters_eq]
  constructor
  · rintro ⟨A', hA', hAs⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    exact ⟨A, (mem_filter.1 hA).1, by rwa [e] at hAs⟩
  · rintro ⟨A, hA, hAs⟩
    refine ⟨A ∩ Z, mem_image_of_mem _ (mem_filter.2 ⟨hA, ?_⟩), by rwa [e]⟩
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (A ∩ s.taxa).card by rw [s.card_of_mem hAs]; omega)
    exact ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, hs (mem_inter.1 hx).2⟩⟩

/-- A family on `X`, carried to `↥Z`, has the score of the family for the weights restricted to
`Z`. -/
theorem quartetSupport_subWeight_restrictClusters {Z : Finset X} (w : QuartetTree X → ℝ)
    (R : Finset (Finset X)) :
    quartetSupport (subWeight Z w) (restrictClusters Z R) =
      quartetSupport (restrictWeight Z w) R := by
  rw [quartetSupport_subWeight]
  exact quartetSupport_restrictWeight_congr w fun s hs => displays_ofSub_restrictClusters_iff R hs

/-- **A rooted tree on `Z`, carried to `↥Z` and unrooted, keeps its score**, for the weights read
on `↥Z` and the weights restricted to `Z`. It holds for every family `R`. -/
theorem quartetSupport_subWeight_unroot_restrictClusters {Z : Finset X} (w : QuartetTree X → ℝ)
    (R : Finset (Finset X)) :
    quartetSupport (subWeight Z w) (unroot (restrictClusters Z R)) =
      quartetSupport (restrictWeight Z w) R := by
  rw [quartetSupport_unroot, quartetSupport_subWeight_restrictClusters]

end AstralPro2
