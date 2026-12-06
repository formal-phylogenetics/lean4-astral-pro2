module

public import AstralPro2.Search.Algorithm

/-!
# The work of ASTRAL-Pro 2 grows linearly with the number of genes

Zhang, Mirarab 2022, Section 1: the algorithm of ASTRAL-Pro 2 "reduces the asymptotic running time
growth from quadratic to linear with respect to the number of genes".

The algorithm reads the gene trees only through the weights of tripartitions,
`W(A|B|D) = Phylogenetics.tripartitionWeight w A B D`, and for the per-locus score each is a sum
over the gene trees of the weight for one gene tree (`AstralPro2.tripartitionWeight_plWeight`). A
run of the
algorithm asks for the weights of a set of tripartitions (`runQueries`):

* each placement, of `i` on a tree on `C`, those of the nodes of all placements, a node `(U, A)`
  standing for `A | U \ A | insert i C \ U` (`greedyQueries`);
* each step of the nearest-neighbor interchanges, those of the nodes of the current tree and of its
  neighbors, rooted at `x₀`, a node `(U, A)` standing for `A | U \ A | Uᶜ` (`nniQueries`);
* the final dynamic program, those of the nodes of the greedy trees (`finalQueries`).

Its output depends on the weights only through these (`astralPro2_congr`), and there are at most
`F(n, r, b) = 1000 r (b + 2) n⁴` of them for `n` species, `r` rounds and a budget of `b`
interchanges (`card_runQueries_le`), however many gene trees there are. So the work of a run is
at most `k F(n, r, b)` evaluations of the weight of a tripartition for one gene tree: linear in the
number `k` of gene trees. The cost of one such evaluation, which ASTRAL-Pro 2 computes with counters
on the gene tree, is not modelled.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A tripartition `A | B | D`, as a triple. -/
abbrev Tripartition (X : Type*) := Finset X × Finset X × Finset X

/-- The weight of a tripartition. -/
def tripWeight (w : QuartetTree X → ℝ) (q : Tripartition X) : ℝ :=
  tripartitionWeight w q.1 q.2.1 q.2.2

/-- The tripartitions that a round of placements asks for: at each placement of `i` on the tree on
`C`, the nodes of all placements, a node `(U, A)` standing for `A | U \ A | insert i C \ U`. -/
def greedyQueries (w : QuartetTree X → ℝ) : Finset X × Finset (Finset X) → List X →
    Finset (Tripartition X)
  | _, [] => ∅
  | (C, R), i :: rest =>
    (placementNodes R i).image (fun p => (p.2, p.1 \ p.2, insert i C \ p.1)) ∪
      greedyQueries w (insert i C, placeBest w R C i) rest

/-- The tripartitions of the nodes of a tree rooted at `x₀`: a node `(U, A)` stands for
`A | U \ A | Uᶜ`. -/
def treeQueries (x₀ : X) (T : Finset (Finset X)) : Finset (Tripartition X) :=
  (rootedNodes (rootedAt T x₀)).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that the nearest-neighbor interchanges ask for: at each step, those of the
current tree and of its neighbors. -/
def nniQueries (w : QuartetTree X → ℝ) (x₀ : X) : ℕ → Finset (Finset X) → Finset (Tripartition X)
  | 0, _ => ∅
  | b + 1, T =>
    treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀) ∪
      if ∃ T' ∈ nniNeighbors T, quartetSupport w T < quartetSupport w T' then
        nniQueries w x₀ b (bestNeighbor (quartetSupport w) T)
      else ∅

/-- The tripartitions that a round asks for: its placements, then its interchanges. -/
def roundQueries (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) : List X → Finset (Tripartition X)
  | [] => ∅
  | x :: rest =>
    greedyQueries w ({x}, {{x}}) rest ∪ nniQueries w x₀ b (unroot (greedyTree w (x :: rest)))

/-- The tripartitions that the final dynamic program asks for: those of the nodes of the greedy
trees. -/
def finalQueries (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Tripartition X) :=
  (finalNodes x₀ T).image fun p => (p.2, p.1 \ p.2, p.1ᶜ)

/-- The tripartitions that a run of ASTRAL-Pro 2 with `r` rounds asks for. -/
def runQueries (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ} (orders : Fin r → List X) :
    Finset (Tripartition X) :=
  (univ.biUnion fun j => roundQueries w x₀ b (orders j)) ∪
    finalQueries x₀ fun j => greedyRound w b (orders j)

/-! ### Weights restricted to a set of species -/

omit [Fintype X] in
/-- Splitting by a tripartition is monotone in each part. -/
theorem isSplitBy_of_subset {A B D A' B' D' : Finset X} {s : QuartetTree X} (h : IsSplitBy A B D s)
    (hA : A ⊆ A') (hB : B ⊆ B') (hD : D ⊆ D') : IsSplitBy A' B' D' s := by
  obtain ⟨a, ha, b, hb, hm, hsub⟩ := h
  exact ⟨a, hA ha, b, hB hb, hm, hsub.trans hD⟩

omit [Fintype X] in
/-- A quartet tree split by `A | B | D` has its taxa in `A ∪ B ∪ D`. -/
theorem taxa_subset_of_isSplitBy {A B D : Finset X} {s : QuartetTree X} (h : IsSplitBy A B D s) :
    s.taxa ⊆ A ∪ B ∪ D := by
  obtain ⟨a, ha, b, hb, -, hsub⟩ := h
  intro x hx
  by_cases hab : x ∈ ({a, b} : Finset X)
  · rcases mem_insert.1 hab with rfl | hb'
    · exact mem_union_left _ (mem_union_left _ ha)
    · rw [mem_singleton] at hb'
      subst hb'
      exact mem_union_left _ (mem_union_right _ hb)
  · exact mem_union_right _ (hsub (mem_sdiff.2 ⟨hx, hab⟩))

omit [Fintype X] in
/-- A quartet tree with its taxa in `C` split by `A | B | D` is split by the traces of the parts
on `C`. -/
theorem isSplitBy_inter {A B D C : Finset X} {s : QuartetTree X} (h : IsSplitBy A B D s)
    (hC : s.taxa ⊆ C) : IsSplitBy (A ∩ C) (B ∩ C) (D ∩ C) s := by
  obtain ⟨a, ha, b, hb, hm, hsub⟩ := h
  have hab := s.subset_taxa hm
  refine ⟨a, mem_inter.2 ⟨ha, hC (hab (by simp))⟩, b, mem_inter.2 ⟨hb, hC (hab (by simp))⟩, hm,
    subset_inter hsub (sdiff_subset.trans hC)⟩

omit [Fintype X] in
/-- For parts `A`, `B` inside `C`, a quartet tree is anchored at `A | B | D` and has its taxa in
`C` exactly when it is anchored at `A | B | D ∩ C`. -/
theorem isAnchoredAt_and_taxa_subset_iff {A B C D : Finset X} (hA : A ⊆ C) (hB : B ⊆ C)
    (s : QuartetTree X) : (IsAnchoredAt A B D s ∧ s.taxa ⊆ C) ↔ IsAnchoredAt A B (D ∩ C) s := by
  have hAC : A ∩ C = A := inter_eq_left.2 hA
  have hBC : B ∩ C = B := inter_eq_left.2 hB
  constructor
  · rintro ⟨h | h | h, hC⟩
    · have := isSplitBy_inter h hC
      rw [hAC, hBC] at this
      exact Or.inl this
    · have := isSplitBy_inter h hC
      rw [hAC, hBC] at this
      exact Or.inr (Or.inl this)
    · have := isSplitBy_inter h hC
      rw [hAC, hBC] at this
      exact Or.inr (Or.inr this)
  · intro h
    have hDC : D ∩ C ⊆ C := inter_subset_right
    rcases h with h | h | h
    · exact ⟨Or.inl (isSplitBy_of_subset h subset_rfl subset_rfl inter_subset_left),
        (taxa_subset_of_isSplitBy h).trans (union_subset (union_subset hA hB) hDC)⟩
    · exact ⟨Or.inr (Or.inl (isSplitBy_of_subset h subset_rfl inter_subset_left subset_rfl)),
        (taxa_subset_of_isSplitBy h).trans (union_subset (union_subset hB hDC) hA)⟩
    · exact ⟨Or.inr (Or.inr (isSplitBy_of_subset h inter_subset_left subset_rfl subset_rfl)),
        (taxa_subset_of_isSplitBy h).trans (union_subset (union_subset hDC hA) hB)⟩

/-- For parts `A`, `B` inside `C`, the weight of `A | B | D` for the weights restricted to `C` is
the weight of `A | B | D ∩ C`. -/
theorem tripartitionWeight_restrictWeight {A B C D : Finset X} (hA : A ⊆ C) (hB : B ⊆ C)
    (w : QuartetTree X → ℝ) :
    tripartitionWeight (restrictWeight C w) A B D = tripartitionWeight w A B (D ∩ C) := by
  unfold tripartitionWeight restrictWeight
  refine sum_congr rfl fun s _ => ?_
  have key := isAnchoredAt_and_taxa_subset_iff (D := D) hA hB s
  by_cases h3 : IsAnchoredAt A B (D ∩ C) s
  · obtain ⟨h1, h2⟩ := key.2 h3
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
  · rw [ite_eq_right h3]
    split_ifs with h1 h2
    · exact absurd (key.1 ⟨h1, h2⟩) h3
    · rfl
    · rfl

/-! ### The recursion over allowed nodes depends only on the weights of its nodes -/

section NodeCongr

variable {w w' : QuartetTree X → ℝ} {𝒩 : Finset (Finset X × Finset X)}

/-- If two weights agree on the tripartitions of the nodes of `𝒩`, they give the same values. -/
theorem nodeValue_congr_of
    (h : ∀ p ∈ 𝒩, tripartitionWeight w' p.2 (p.1 \ p.2) p.1ᶜ =
      tripartitionWeight w p.2 (p.1 \ p.2) p.1ᶜ) (C : Finset X) :
    nodeValue w' 𝒩 C = nodeValue w 𝒩 C := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeValue.eq_def w' 𝒩 C, nodeValue.eq_def w 𝒩 C]
    split_ifs with h1
    · rfl
    · refine Finset.sup_congr rfl fun A _ => ?_
      have hA := A.2
      rw [ih _ (hn ▸ card_lt_of_mem_nodeSplits hA) _ rfl,
        ih _ (hn ▸ card_sdiff_lt_of_mem_nodeSplits hA) _ rfl,
        h (C, A.1) (mem_filter.1 hA).2.2.2.1]

/-- If two weights agree on the tripartitions of the nodes of `𝒩`, they give the same optimal
splits. -/
theorem nodeOptimalSplits_congr_of
    (h : ∀ p ∈ 𝒩, tripartitionWeight w' p.2 (p.1 \ p.2) p.1ᶜ =
      tripartitionWeight w p.2 (p.1 \ p.2) p.1ᶜ) (C : Finset X) :
    nodeOptimalSplits w' 𝒩 C = nodeOptimalSplits w 𝒩 C := by
  unfold nodeOptimalSplits
  refine filter_congr fun A hA => ?_
  rw [nodeValue_congr_of h, nodeValue_congr_of h, nodeValue_congr_of h,
    h (C, A) (mem_filter.1 hA).2.2.2.1]

omit [Fintype X] [DecidableEq X] in
/-- The element chosen in a nonempty finset depends only on the finset. -/
theorem nonempty_choose_congr {α : Type*} {s t : Finset α} (hst : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) : hs.choose = ht.choose := by
  subst hst
  rfl

/-- If two weights agree on the tripartitions of the nodes of `𝒩`, the backtracking returns the
same tree. -/
theorem nodeTrace_congr_of
    (h : ∀ p ∈ 𝒩, tripartitionWeight w' p.2 (p.1 \ p.2) p.1ᶜ =
      tripartitionWeight w p.2 (p.1 \ p.2) p.1ᶜ) (C : Finset X) :
    nodeTrace w' 𝒩 C = nodeTrace w 𝒩 C := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeTrace.eq_def w' 𝒩 C, nodeTrace.eq_def w 𝒩 C]
    have hopt := nodeOptimalSplits_congr_of h C
    by_cases hne : (nodeOptimalSplits w 𝒩 C).Nonempty
    · have hne' : (nodeOptimalSplits w' 𝒩 C).Nonempty := hopt ▸ hne
      rw [dite_eq_left hne, dite_eq_left hne']
      have hch : hne'.choose = hne.choose := nonempty_choose_congr hopt hne' hne
      have hmem := (mem_filter.1 hne.choose_spec).1
      rw [hch, ih _ (hn ▸ card_lt_of_mem_nodeSplits hmem) _ rfl,
        ih _ (hn ▸ card_sdiff_lt_of_mem_nodeSplits hmem) _ rfl]
    · have hne' : ¬ (nodeOptimalSplits w' 𝒩 C).Nonempty := hopt ▸ hne
      rw [dite_eq_right hne, dite_eq_right hne']

end NodeCongr

/-! ### The placements -/

/-- The nodes of `R` are the pairs of a cluster of `R` and one of its children. -/
theorem mem_rootedNodes_iff {R : Finset (Finset X)} {p : Finset X × Finset X} :
    p ∈ rootedNodes R ↔ p.1 ∈ R ∧ p.2 ∈ childClusters R p.1 := by
  constructor
  · intro hp
    obtain ⟨U, hU, hp⟩ := mem_biUnion.1 hp
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hp
    exact ⟨hU, hA⟩
  · rintro ⟨hU, hA⟩
    exact mem_biUnion.2 ⟨p.1, hU, mem_image.2 ⟨p.2, hA, rfl⟩⟩

/-- `Place` reads the weights only through the tripartitions of the nodes of the placements, a
node `(U, A)` standing for `A | U \ A | insert i C \ U`. -/
theorem placeBest_congr {w w' : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C)
    (h : ∀ p ∈ placementNodes R i, tripartitionWeight w' p.2 (p.1 \ p.2) (insert i C \ p.1) =
      tripartitionWeight w p.2 (p.1 \ p.2) (insert i C \ p.1)) :
    placeBest w' R C i = placeBest w R C i := by
  unfold placeBest
  refine nodeTrace_congr_of (fun p hp => ?_) _
  obtain ⟨P, hP, hp'⟩ := mem_biUnion.1 hp
  have hPb := IsBinaryClusterTree.of_mem_placements hR hi hP
  obtain ⟨hU, hA⟩ := mem_rootedNodes_iff.1 hp'
  have hUC : p.1 ⊆ insert i C := hPb.subset _ hU
  have hAU : p.2 ⊆ p.1 := (mem_childClusters.1 hA).2.1.subset
  have hc : p.1ᶜ ∩ insert i C = insert i C \ p.1 := by
    rw [sdiff_eq_inter_compl, inter_comm]
  rw [tripartitionWeight_restrictWeight (hAU.trans hUC) (sdiff_subset.trans hUC),
    tripartitionWeight_restrictWeight (hAU.trans hUC) (sdiff_subset.trans hUC), hc]
  exact h p hp

/-- A round of placements reads the weights only through the tripartitions it asks for. -/
theorem greedyFrom_congr (hT3 : Theorem3 X) {w w' : QuartetTree X → ℝ} :
    ∀ (l : List X) {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)},
      IsBinaryClusterTree 𝒞 C R → l.Nodup → (∀ i ∈ l, i ∉ C) →
      (∀ q ∈ greedyQueries w (C, R) l, tripWeight w' q = tripWeight w q) →
      greedyFrom w' (C, R) l = greedyFrom w (C, R) l
  | [], _, _, _, _, _, _, _ => rfl
  | i :: rest, 𝒞, C, R, hR, hnd, hdisj, h => by
    have hi : i ∉ C := hdisj i List.mem_cons_self
    have hpl : placeBest w' R C i = placeBest w R C i := placeBest_congr hR hi fun p hp =>
      h _ (mem_union_left _ (mem_image_of_mem _ hp))
    obtain ⟨hmem, -⟩ := hT3 w 𝒞 C R i hR hi
    have hR' := IsBinaryClusterTree.of_mem_placements hR hi hmem
    obtain ⟨hirest, hnd'⟩ := List.nodup_cons.1 hnd
    have hdisj' : ∀ j ∈ rest, j ∉ insert i C := fun j hj hjC => by
      rcases mem_insert.1 hjC with rfl | hjC
      · exact hirest hj
      · exact hdisj j (List.mem_cons_of_mem _ hj) hjC
    show greedyFrom w' (insert i C, placeBest w' R C i) rest =
      greedyFrom w (insert i C, placeBest w R C i) rest
    rw [hpl]
    exact greedyFrom_congr hT3 rest hR' hnd' hdisj' fun q hq => h q (mem_union_right _ hq)

/-! ### The rooting of a binary tree at a taxon -/

/-- The rooting of a binary tree on at least two taxa at the pendant edge of a taxon is a binary
hierarchy. -/
theorem isBinaryHierarchy_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (r : X) : IsBinaryHierarchy (rootedAt T r) := by
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  have hSF := isSplitFamily_unroot hH hX
  have hHb : IsBinaryHierarchy H := isBinaryHierarchy_iff_card_childClusters.2 ⟨hH, hbin⟩
  refine ⟨rootedAt_isHierarchy hSF r, fun A hA h2 => ?_⟩
  have hcase : ∀ A, A ∈ H → A ≠ univ → r ∉ A → 2 ≤ A.card →
      ∃ B ∈ rootedAt (unroot H) r, ∃ C ∈ rootedAt (unroot H) r, Disjoint B C ∧ B ∪ C = A := by
    intro A hA hAu hrA h2
    obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := hHb.2 A hA h2
    have hBA : B ⊆ A := hBCA ▸ subset_union_left
    have hCA : C ⊆ A := hBCA ▸ subset_union_right
    refine ⟨B, mem_rootedAt.2 (Or.inr (Or.inr ⟨mem_unroot.2 (Or.inl ⟨hB, ?_⟩),
      fun h => hrA (hBA h)⟩)), C, mem_rootedAt.2 (Or.inr (Or.inr
        ⟨mem_unroot.2 (Or.inl ⟨hC, ?_⟩), fun h => hrA (hCA h)⟩)), hBC, hBCA⟩
    · rintro rfl
      exact hAu (univ_subset_iff.1 hBA)
    · rintro rfl
      exact hAu (univ_subset_iff.1 hCA)
  rcases mem_rootedAt.1 hA with rfl | rfl | ⟨hAT, hrA⟩
  · refine ⟨{r}, mem_rootedAt.2 (Or.inr (Or.inl rfl)), {r}ᶜ, mem_rootedAt.2 (Or.inr (Or.inr
      ⟨hSF.compl_mem _ (hSF.singleton_mem r), by simp⟩)), disjoint_compl_right, union_compl _⟩
  · simp at h2
  · rcases mem_unroot.1 hAT with ⟨hAH, hAu⟩ | ⟨hAH, hAu⟩
    · exact hcase A hAH hAu hrA h2
    · have hrD : r ∈ Aᶜ := mem_compl.2 hrA
      have hPm := hH.parentCluster_mem hAH hAu
      have hDP := hH.mem_childClusters_parentCluster hAH hAu
      have hDPs := hH.ssubset_parentCluster hAH hAu
      have hP2 : 2 ≤ (parentCluster H Aᶜ).card := by
        have h1 := card_lt_card hDPs
        have h2 := card_pos.2 (hH.2.2.1 _ hAH)
        omega
      obtain ⟨B, hB, C, hC, hBC, hBCP⟩ := hHb.2 _ hPm hP2
      rw [hH.childClusters_eq_pair hB hC hBC hBCP] at hDP
      obtain ⟨E, hE, hDE, hDEP⟩ : ∃ E ∈ H, Disjoint Aᶜ E ∧ Aᶜ ∪ E = parentCluster H Aᶜ := by
        rcases mem_insert.1 hDP with h | h
        · subst h
          exact ⟨C, hC, hBC, hBCP⟩
        · rw [mem_singleton] at h
          subst h
          exact ⟨B, hB, hBC.symm, (union_comm _ _).trans hBCP⟩
      have hEu : E ≠ univ := by
        rintro rfl
        exact disjoint_left.1 hDE hrD (mem_univ r)
      by_cases hPu : parentCluster H Aᶜ = univ
      · have hAE : E = A := by
          ext x
          constructor
          · intro hx
            by_contra hxA
            exact disjoint_left.1 hDE (mem_compl.2 hxA) hx
          · intro hx
            have : x ∈ Aᶜ ∪ E := hDEP ▸ hPu ▸ mem_univ x
            rcases mem_union.1 this with h | h
            · exact absurd hx (mem_compl.1 h)
            · exact h
        subst hAE
        exact hcase E hE hEu hrA h2
      · have hEP : E ⊆ parentCluster H Aᶜ := hDEP ▸ subset_union_right
        refine ⟨E, mem_rootedAt.2 (Or.inr (Or.inr ⟨mem_unroot.2 (Or.inl ⟨hE, hEu⟩),
          fun h => disjoint_left.1 hDE hrD h⟩)), (parentCluster H Aᶜ)ᶜ,
          mem_rootedAt.2 (Or.inr (Or.inr ⟨compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hPm, hPu⟩)),
            fun h => mem_compl.1 h (hDEP ▸ mem_union_left _ hrD)⟩)),
          Disjoint.mono_left hEP disjoint_compl_right, ?_⟩
        rw [← hDEP]
        ext x
        have := fun hx : x ∈ Aᶜ => disjoint_left.1 hDE hx
        simp only [mem_union, mem_compl] at this ⊢
        tauto

/-- The quartet score of a binary tree depends only on the weights of the tripartitions of the
nodes of its rooting at `x₀`. -/
theorem quartetSupport_congr_of {w w' : QuartetTree X → ℝ} {T : Finset (Finset X)}
    (hT : IsBinaryTree T) (x₀ : X)
    (h : ∀ q ∈ treeQueries x₀ T, tripWeight w' q = tripWeight w q) :
    quartetSupport w' T = quartetSupport w T := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨hGH, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1
      (isBinaryHierarchy_rootedAt hT hX x₀)
    have hun : unroot (rootedAt T x₀) = T := by
      obtain ⟨H, hH, rfl, -⟩ := hT
      exact unroot_rootedAt (isSplitFamily_unroot hH hX) x₀
    have key : ∀ v, 2 * quartetSupport v T =
        ∑ U ∈ rootedAt T x₀, nodeWeight v (rootedAt T x₀) U := by
      intro v
      rw [← two_mul_quartetSupport_unroot hGH hbin v, hun]
    have : 2 * quartetSupport w' T = 2 * quartetSupport w T := by
      rw [key, key]
      refine sum_congr rfl fun U hU => ?_
      by_cases h2 : 2 ≤ U.card
      · obtain ⟨A, B, hAB, hch⟩ := card_eq_two.1 (hbin U hU h2)
        rw [nodeWeight_eq_tripartitionWeight w' hAB hch,
          nodeWeight_eq_tripartitionWeight w hAB hch]
        have hA : A ∈ childClusters (rootedAt T x₀) U := hch ▸ mem_insert_self _ _
        have hB : B ∈ childClusters (rootedAt T x₀) U :=
          hch ▸ mem_insert_of_mem (mem_singleton_self _)
        have hdisj := hGH.disjoint_of_mem_childClusters hA hB hAB
        have hU' : A ∪ B = U := by
          have := hGH.sup_childClusters h2
          rwa [hch, sup_insert, sup_singleton] at this
        have hBU : B = U \ A := by
          rw [← hU', union_sdiff_cancel_left hdisj]
        rw [hBU]
        exact h (A, U \ A, Uᶜ) (mem_image.2 ⟨(U, A), mem_rootedNodes_iff.2 ⟨hU, hA⟩, rfl⟩)
      · have hc1 : U.card = 1 := by
          have := card_pos.2 (hGH.2.2.1 U hU)
          omega
        obtain ⟨x, rfl⟩ := card_eq_one.1 hc1
        rw [nodeWeight_eq_zero w' (hGH.childClusters_singleton x),
          nodeWeight_eq_zero w (hGH.childClusters_singleton x)]
    linarith
  · have hempty : ∀ s : QuartetTree X, False := fun s => by
      have := card_le_univ s.taxa
      rw [s.card_taxa] at this
      omega
    unfold quartetSupport
    rw [sum_eq_zero fun s _ => (hempty s).elim, sum_eq_zero fun s _ => (hempty s).elim]

/-! ### The nearest-neighbor interchanges -/

omit [Fintype X] [DecidableEq X] in
/-- The witness chosen for an existential depends only on the predicate. -/
theorem exists_choose_congr {α : Sort*} {p q : α → Prop} (hpq : ∀ a, p a ↔ q a)
    (hp : ∃ a, p a) (hq : ∃ a, q a) : hp.choose = hq.choose := by
  have : p = q := funext fun a => propext (hpq a)
  subst this
  rfl

/-- A best-scoring neighbor depends only on the scores of the neighbors. -/
theorem bestNeighbor_congr {f f' : Finset (Finset X) → ℝ} {T : Finset (Finset X)}
    (h : ∀ T' ∈ nniNeighbors T, f' T' = f T') : bestNeighbor f' T = bestNeighbor f T := by
  unfold bestNeighbor
  split_ifs with hne
  · refine exists_choose_congr (fun x => ?_) _ _
    constructor
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, fun x' hx' => by rw [← h x' hx', ← h x hx]; exact hmax x' hx'⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, fun x' hx' => by rw [h x' hx', h x hx]; exact hmax x' hx'⟩
  · rfl

/-- A best-scoring neighbor of a tree with neighbors is one of them. -/
theorem bestNeighbor_mem {f : Finset (Finset X) → ℝ} {T : Finset (Finset X)}
    (h : (nniNeighbors T).Nonempty) : bestNeighbor f T ∈ nniNeighbors T := by
  unfold bestNeighbor
  rw [dite_eq_left h]
  exact (exists_max_image _ f h).choose_spec.1

/-- The interchanges read the weights only through the tripartitions they ask for. -/
theorem nniPhase_congr {w w' : QuartetTree X → ℝ} (x₀ : X) :
    ∀ (b : ℕ) {T : Finset (Finset X)}, IsBinaryTree T →
      (∀ q ∈ nniQueries w x₀ b T, tripWeight w' q = tripWeight w q) →
      nniPhase (quartetSupport w') b T = nniPhase (quartetSupport w) b T
  | 0, _, _, _ => rfl
  | b + 1, T, hT, h => by
    have hq : ∀ q ∈ treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀),
        tripWeight w' q = tripWeight w q := fun q hq => h q (by
          rw [nniQueries]
          exact mem_union_left _ hq)
    have hself := quartetSupport_congr_of hT x₀ fun q hq' => hq q (mem_union_left _ hq')
    have hnb : ∀ T' ∈ nniNeighbors T, quartetSupport w' T' = quartetSupport w T' :=
      fun T' hT' => quartetSupport_congr_of (IsBinaryTree.of_mem_nniNeighbors hT hT') x₀
        fun q hq' => hq q (mem_union_right _ (mem_biUnion.2 ⟨T', hT', hq'⟩))
    have hiff : (∃ T' ∈ nniNeighbors T, quartetSupport w' T < quartetSupport w' T') ↔
        (∃ T' ∈ nniNeighbors T, quartetSupport w T < quartetSupport w T') := by
      rw [hself]
      exact exists_congr fun T' => and_congr_right fun hT' => by rw [hnb T' hT']
    rw [nniPhase, nniPhase]
    by_cases hc : ∃ T' ∈ nniNeighbors T, quartetSupport w T < quartetSupport w T'
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc, bestNeighbor_congr hnb]
      have hne : (nniNeighbors T).Nonempty := by
        obtain ⟨T', hT', -⟩ := hc
        exact ⟨T', hT'⟩
      refine nniPhase_congr x₀ b (IsBinaryTree.of_mem_nniNeighbors hT (bestNeighbor_mem hne))
        fun q hq' => h q ?_
      rw [nniQueries, ite_eq_left hc]
      exact mem_union_right _ hq'
    · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc]

/-- **The output depends on the weights only through the tripartitions asked for**: if two weights
give the same weight to every tripartition that the run with `w` asks for, the runs return the same
tree. -/
theorem astralPro2_congr (hT3 : Theorem3 X) {w w' : QuartetTree X → ℝ} (x₀ : X) (b : ℕ) {r : ℕ}
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j)
    (h : ∀ q ∈ runQueries w x₀ b orders, tripWeight w' q = tripWeight w q) :
    astralPro2 w' x₀ b orders = astralPro2 w x₀ b orders := by
  have : Nonempty X := ⟨x₀⟩
  have hround : ∀ j, greedyRound w' b (orders j) = greedyRound w b (orders j) := by
    intro j
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, orders j = x :: rest := by
      cases hj : orders j with
      | nil =>
        have := hall j x₀
        rw [hj] at this
        exact absurd this List.not_mem_nil
      | cons x rest => exact ⟨x, rest, rfl⟩
    have hrq : ∀ q ∈ roundQueries w x₀ b (x :: rest), tripWeight w' q = tripWeight w q :=
      fun q hq => h q (mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, hxr ▸ hq⟩))
    obtain ⟨hxrest, hnd'⟩ := List.nodup_cons.1 (hxr ▸ hnd j)
    have hgreedy : greedyTree w' (x :: rest) = greedyTree w (x :: rest) := by
      show (greedyFrom w' ({x}, {{x}}) rest).2 = (greedyFrom w ({x}, {{x}}) rest).2
      rw [greedyFrom_congr hT3 rest (IsBinaryClusterTree.leaf (𝒞 := univ) x) hnd'
        (fun i hi hix => hxrest (mem_singleton.1 hix ▸ hi))
        fun q hq => hrq q (mem_union_left _ hq)]
    have hTb : IsBinaryTree (unroot (greedyTree w (x :: rest))) :=
      (isBinaryClusterTree_greedyTree hT3 w (hxr ▸ hnd j)
        fun y => hxr ▸ hall j y).isBinaryTree_unroot
    unfold greedyRound
    rw [hxr, hgreedy]
    exact nniPhase_congr x₀ b hTb fun q hq => hrq q (mem_union_right _ hq)
  unfold astralPro2 finalTree
  have hfun : (fun j => greedyRound w' b (orders j)) = fun j => greedyRound w b (orders j) :=
    funext hround
  rw [hfun, nodeTrace_congr_of (fun p hp => h _ (mem_union_right _ (mem_image.2 ⟨p, hp, rfl⟩)))]

/-! ### Counting the tripartitions asked for -/

omit [Fintype X] in
/-- A binary tree on `C` has at most `2 |C| - 1` clusters. -/
theorem card_add_one_le_of_isBinaryClusterTree {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) : R.card + 1 ≤ 2 * C.card := by
  induction h with
  | leaf x => simp
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    have h1 := card_insert_le (A ∪ B) (RA ∪ RB)
    have h2 := card_union_le RA RB
    rw [card_union_of_disjoint hAB]
    omega

/-- In a laminar family of nonempty clusters, a cluster is the child of at most one cluster, so
there are at most as many nodes as clusters. -/
theorem card_rootedNodes_le {R : Finset (Finset X)} (hne : ∀ U ∈ R, U.Nonempty)
    (hlam : ∀ U ∈ R, ∀ V ∈ R, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) :
    (rootedNodes R).card ≤ R.card := by
  refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq hpq => ?_)
  · exact (mem_childClusters.1 (mem_rootedNodes_iff.1 hp).2).1
  · obtain ⟨hpU, hpA⟩ := mem_rootedNodes_iff.1 hp
    obtain ⟨hqU, hqA⟩ := mem_rootedNodes_iff.1 hq
    have hpq' : p.2 = q.2 := hpq
    rw [← hpq'] at hqA
    obtain ⟨hA, hAp, hmp⟩ := mem_childClusters.1 hpA
    obtain ⟨-, hAq, hmq⟩ := mem_childClusters.1 hqA
    obtain ⟨a, ha⟩ := hne _ hA
    have hU : p.1 = q.1 := by
      rcases hlam _ hpU _ hqU with h | h | h
      · by_contra hne'
        exact hmq _ hpU hAp (ssubset_of_subset_of_ne h hne')
      · by_contra hne'
        exact hmp _ hqU hAq (ssubset_of_subset_of_ne h (Ne.symm hne'))
      · exact absurd (hAq.subset ha) (disjoint_left.1 h (hAp.subset ha))
    exact Prod.ext hU hpq'

/-- A binary unrooted tree on `n` taxa has at most `4 n` sides of splits. -/
theorem card_le_of_isBinaryTree {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    T.card ≤ 4 * Fintype.card X := by
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  have h1 := card_add_one_le_of_isBinaryClusterTree
    (IsBinaryClusterTree.of_isHierarchy (𝒞 := univ) hH hbin fun U _ _ => mem_univ U)
  rw [card_univ] at h1
  unfold unroot
  have h2 := card_union_le (H.erase univ) ((H.erase univ).image compl)
  have h3 : (H.erase univ).card ≤ H.card := card_erase_le
  have h4 : ((H.erase univ).image compl).card ≤ (H.erase univ).card := card_image_le
  omega

/-- The rooting at `x₀` of a binary tree on `n ≥ 2` taxa has at most `5 n` nodes. -/
theorem card_rootedNodes_rootedAt_le {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (x₀ : X) :
    (rootedNodes (rootedAt T x₀)).card ≤ 5 * Fintype.card X := by
  have hG := (isBinaryHierarchy_rootedAt hT hX x₀).1
  have h1 := card_rootedNodes_le hG.2.2.1 hG.2.2.2
  have h2 : (rootedAt T x₀).card ≤ T.card + 2 := by
    unfold rootedAt
    have := card_insert_le univ (insert {x₀} (T.filter fun A => x₀ ∉ A))
    have := card_insert_le ({x₀} : Finset X) (T.filter fun A => x₀ ∉ A)
    have := card_filter_le T fun A => x₀ ∉ A
    omega
  have h3 := card_le_of_isBinaryTree hT
  omega

/-- A binary tree on `n ≥ 2` taxa asks for at most `5 n` tripartitions. -/
theorem card_treeQueries_le {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (x₀ : X) : (treeQueries x₀ T).card ≤ 5 * Fintype.card X :=
  card_image_le.trans (card_rootedNodes_rootedAt_le hT hX x₀)

/-- A tree with `m` sides of splits has at most `m³` neighbors. -/
theorem card_nniNeighbors_le (T : Finset (Finset X)) : (nniNeighbors T).card ≤ T.card ^ 3 := by
  unfold nniNeighbors
  calc _ ≤ ((T ×ˢ T ×ˢ T).filter fun t => IsNNI T t.1 t.2.1 t.2.2).card := card_image_le
    _ ≤ (T ×ˢ T ×ˢ T).card := card_filter_le _ _
    _ = T.card ^ 3 := by rw [card_product, card_product]; ring

/-- On `n ≥ 2` taxa, the interchanges with a budget of `b` moves from a binary tree ask for at
most `325 b n⁴` tripartitions. -/
theorem card_nniQueries_le (w : QuartetTree X → ℝ) (x₀ : X) (hX : 2 ≤ Fintype.card X) :
    ∀ (b : ℕ) {T : Finset (Finset X)}, IsBinaryTree T →
      (nniQueries w x₀ b T).card ≤ b * (325 * Fintype.card X ^ 4)
  | 0, _, _ => by simp [nniQueries]
  | b + 1, T, hT => by
    rw [nniQueries]
    have h1 := card_treeQueries_le hT hX x₀
    have h2 : ((nniNeighbors T).biUnion (treeQueries x₀)).card ≤
        (nniNeighbors T).card * (5 * Fintype.card X) :=
      card_biUnion_le_card_mul _ _ _ fun T' hT' =>
        card_treeQueries_le (IsBinaryTree.of_mem_nniNeighbors hT hT') hX x₀
    have h3 : (nniNeighbors T).card * (5 * Fintype.card X) ≤ 320 * Fintype.card X ^ 4 :=
      calc (nniNeighbors T).card * (5 * Fintype.card X)
          ≤ (4 * Fintype.card X) ^ 3 * (5 * Fintype.card X) :=
            Nat.mul_le_mul_right _ ((card_nniNeighbors_le T).trans
              (Nat.pow_le_pow_left (card_le_of_isBinaryTree hT) 3))
        _ = 320 * Fintype.card X ^ 4 := by ring
    have h4 : Fintype.card X ≤ Fintype.card X ^ 4 := Nat.le_self_pow (by norm_num) _
    have h5 := card_union_le (treeQueries x₀ T) ((nniNeighbors T).biUnion (treeQueries x₀))
    rw [add_mul, one_mul]
    split_ifs with hc
    · obtain ⟨T', hT', -⟩ := hc
      have h6 := card_nniQueries_le w x₀ hX b
        (IsBinaryTree.of_mem_nniNeighbors hT (bestNeighbor_mem (f := quartetSupport w) ⟨T', hT'⟩))
      have h7 := card_union_le (treeQueries x₀ T ∪ (nniNeighbors T).biUnion (treeQueries x₀))
        (nniQueries w x₀ b (bestNeighbor (quartetSupport w) T))
      omega
    · rw [union_empty]
      omega

/-- Placing the species of a list of length `m` on a binary tree, one by one, asks for at most
`4 m n²` tripartitions, given Theorem 3 of wASTRAL. -/
theorem card_greedyQueries_le (hT3 : Theorem3 X) (w : QuartetTree X → ℝ) :
    ∀ (l : List X) {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)},
      IsBinaryClusterTree 𝒞 C R → l.Nodup → (∀ i ∈ l, i ∉ C) →
      (greedyQueries w (C, R) l).card ≤ l.length * (4 * Fintype.card X ^ 2)
  | [], _, _, _, _, _, _ => by simp [greedyQueries]
  | i :: rest, 𝒞, C, R, hR, hnd, hdisj => by
    have hi : i ∉ C := hdisj i List.mem_cons_self
    obtain ⟨hmem, -⟩ := hT3 w 𝒞 C R i hR hi
    have hR' := IsBinaryClusterTree.of_mem_placements hR hi hmem
    obtain ⟨hirest, hnd'⟩ := List.nodup_cons.1 hnd
    have hdisj' : ∀ j ∈ rest, j ∉ insert i C := fun j hj hjC => by
      rcases mem_insert.1 hjC with rfl | hjC
      · exact hirest hj
      · exact hdisj j (List.mem_cons_of_mem _ hj) hjC
    have ih := card_greedyQueries_le hT3 w rest hR' hnd' hdisj'
    have hP : ∀ P ∈ placements R i, (rootedNodes P).card ≤ 2 * Fintype.card X := fun P hP => by
      have hPb := IsBinaryClusterTree.of_mem_placements hR hi hP
      have h1 := card_add_one_le_of_isBinaryClusterTree hPb
      have h2 := card_le_univ (insert i C)
      have h3 := card_rootedNodes_le hPb.nonempty hPb.laminar
      omega
    have hR1 := card_add_one_le_of_isBinaryClusterTree hR
    have hC := card_le_univ C
    have hpl : (placements R i).card ≤ R.card := card_image_le
    have hnodes : (placementNodes R i).card ≤ (placements R i).card * (2 * Fintype.card X) :=
      card_biUnion_le_card_mul _ _ _ hP
    have h4 : (placements R i).card * (2 * Fintype.card X) ≤ 4 * Fintype.card X ^ 2 :=
      calc (placements R i).card * (2 * Fintype.card X)
          ≤ (2 * Fintype.card X) * (2 * Fintype.card X) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * Fintype.card X ^ 2 := by ring
    show ((placementNodes R i).image (fun p => (p.2, p.1 \ p.2, insert i C \ p.1)) ∪
      greedyQueries w (insert i C, placeBest w R C i) rest).card ≤ _
    have h5 := card_union_le
      ((placementNodes R i).image (fun p => (p.2, p.1 \ p.2, insert i C \ p.1)))
      (greedyQueries w (insert i C, placeBest w R C i) rest)
    have h6 : ((placementNodes R i).image
        (fun p => (p.2, p.1 \ p.2, insert i C \ p.1))).card ≤ (placementNodes R i).card :=
      card_image_le
    rw [List.length_cons, add_mul, one_mul]
    omega

/-- **The number of tripartitions asked for does not depend on the gene trees**: a run with `r`
rounds on orders of all the `n` species and a budget of `b` interchanges asks for at most
`1000 r (b + 2) n⁴` of them, for any weights. -/
theorem card_runQueries_le (hT3 : Theorem3 X) (w : QuartetTree X → ℝ) (x₀ : X) (b : ℕ) {r : ℕ}
    {orders : Fin r → List X} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    (runQueries w x₀ b orders).card ≤ 1000 * r * (b + 2) * Fintype.card X ^ 4 := by
  have : Nonempty X := ⟨x₀⟩
  have hn1 : 1 ≤ Fintype.card X := Fintype.card_pos
  have hround : ∀ j, (roundQueries w x₀ b (orders j)).card ≤
      990 * (b + 2) * Fintype.card X ^ 4 := by
    intro j
    rcases Nat.lt_or_ge (Fintype.card X) 2 with hX | hX
    · have h1 : Fintype.card X = 1 := by omega
      have h2 := card_le_univ (roundQueries w x₀ b (orders j))
      have h8 : Fintype.card (Tripartition X) = 8 := by
        simp [Tripartition, Fintype.card_prod, Fintype.card_finset, h1]
      rw [h8] at h2
      rw [h1]
      omega
    · obtain ⟨x, rest, hxr⟩ : ∃ x rest, orders j = x :: rest := by
        cases hj : orders j with
        | nil =>
          have := hall j x₀
          rw [hj] at this
          exact absurd this List.not_mem_nil
        | cons x rest => exact ⟨x, rest, rfl⟩
      have hndj := hxr ▸ hnd j
      obtain ⟨hxrest, hnd'⟩ := List.nodup_cons.1 hndj
      have hg := card_greedyQueries_le hT3 w rest (IsBinaryClusterTree.leaf (𝒞 := univ) x) hnd'
        (fun i hi hix => hxrest (mem_singleton.1 hix ▸ hi))
      have hTb : IsBinaryTree (unroot (greedyTree w (x :: rest))) :=
        (isBinaryClusterTree_greedyTree hT3 w hndj fun y => hxr ▸ hall j y).isBinaryTree_unroot
      have hN := card_nniQueries_le w x₀ hX b hTb
      have hlen : rest.length ≤ Fintype.card X := by
        have := hndj.length_le_card
        rw [List.length_cons] at this
        omega
      have h1 : rest.length * (4 * Fintype.card X ^ 2) ≤ 4 * Fintype.card X ^ 4 :=
        calc rest.length * (4 * Fintype.card X ^ 2)
            ≤ Fintype.card X * (4 * Fintype.card X ^ 2) := Nat.mul_le_mul_right _ hlen
          _ = 4 * Fintype.card X ^ 3 := by ring
          _ ≤ 4 * Fintype.card X ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by norm_num))
      have h2 : b * (325 * Fintype.card X ^ 4) + 4 * Fintype.card X ^ 4 ≤
          990 * (b + 2) * Fintype.card X ^ 4 := by
        nlinarith [Nat.zero_le (b * Fintype.card X ^ 4), Nat.zero_le (Fintype.card X ^ 4)]
      rw [hxr]
      show (greedyQueries w ({x}, {{x}}) rest ∪
        nniQueries w x₀ b (unroot (greedyTree w (x :: rest)))).card ≤ _
      have hu := card_union_le (greedyQueries w ({x}, {{x}}) rest)
        (nniQueries w x₀ b (unroot (greedyTree w (x :: rest))))
      omega
  have hfinal : ∀ j, (rootedNodes (rootedAt (greedyRound w b (orders j)) x₀)).card ≤
      10 * Fintype.card X ^ 4 := by
    intro j
    rcases Nat.lt_or_ge (Fintype.card X) 2 with hX | hX
    · have h1 : Fintype.card X = 1 := by omega
      have h2 := card_le_univ (rootedNodes (rootedAt (greedyRound w b (orders j)) x₀))
      have h4 : Fintype.card (Finset X × Finset X) = 4 := by
        simp [Fintype.card_prod, Fintype.card_finset, h1]
      rw [h4] at h2
      rw [h1]
      omega
    · have h1 := card_rootedNodes_rootedAt_le
        (isBinaryTree_greedyRound hT3 w b (hnd j) (hall j)) hX x₀
      have h4 : Fintype.card X ≤ Fintype.card X ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
  unfold runQueries finalQueries finalNodes
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_biUnion_le_card_mul _ _ _ fun j _ => hround j)
    (card_image_le.trans (card_biUnion_le_card_mul _ _ _ fun j _ => hfinal j))).trans ?_
  rw [card_univ, Fintype.card_fin]
  nlinarith [Nat.zero_le (r * b * Fintype.card X ^ 4), Nat.zero_le (r * Fintype.card X ^ 4)]

end AstralPro2
