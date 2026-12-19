module

public import Phylogenetics.Coalescent.Trace
public import PhyloAstral.NodeDP

/-!
# The greedy rounds of placements

Step (i) of ASTRAL-Pro 2 (Zhang, Mirarab 2022, Section 2): "starting from an empty tree, add
species one-by-one with a random order at a place maximizing the per-locus quartet score". Each
placement is wASTRAL's `Place` (`PhyloAstral.placeBest`), whose optimality is Theorem 3 of Zhang,
Mirarab 2022 (wASTRAL), `PhyloAstral.theorem3`.

A tree on the species placed so far is a rooted binary tree `R` on a set `C` of species, given by
its clusters. Placing `i ∉ C` above a node `U` of `R` (`PhyloAstral.place`) gives a binary tree on
`insert i C` (`Phylogenetics.IsBinaryClusterTree.place`).

* `greedyFrom`, `greedyTree`: a round of placements, from a backbone tree or from one species.
* `IsBinaryClusterTree.greedyFrom`, `isBinaryClusterTree_greedyTree`: a round gives a binary tree
  on all its species.
* `restrictTo`, `restrict_greedyFrom`: placing species onto a backbone tree keeps the backbone,
  restricted to its species (ASTRAL-Pro 2, Section 2, feature (iii)). `restrictTo_eq_traceForest`:
  the restriction is the root's `Phylogenetics.traceForest`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics PhyloAstral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A binary tree with clusters in `𝒞` is a binary tree with clusters in `univ`. -/
@[deprecated "use `Phylogenetics.IsBinaryClusterTree.mono`" (since := "2026-12-14")]
theorem isBinaryClusterTree_univ {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) : IsBinaryClusterTree univ C R :=
  h.mono (subset_univ 𝒞)

@[deprecated (since := "2026-12-14")] protected alias image_place_of_forall_not_subset :=
  PhyloAstral.image_place_of_forall_not_subset

@[deprecated (since := "2026-12-14")] protected alias place_root := PhyloAstral.place_root

@[deprecated (since := "2026-12-14")] alias isBinaryClusterTree_place_root :=
  Phylogenetics.IsBinaryClusterTree.place_self

@[deprecated (since := "2026-12-14")] protected alias place_node_left :=
  PhyloAstral.place_node_left

@[deprecated (since := "2026-12-14")] protected alias place_node_right :=
  PhyloAstral.place_node_right

@[deprecated (since := "2026-12-14")] protected alias IsBinaryClusterTree.place :=
  Phylogenetics.IsBinaryClusterTree.place

@[deprecated (since := "2026-12-14")] protected alias IsBinaryClusterTree.of_mem_placements :=
  Phylogenetics.IsBinaryClusterTree.of_mem_placements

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
tree on them and the species of the starting tree. -/
theorem IsBinaryClusterTree.greedyFrom (w : QuartetTree X → ℝ)
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {l : List X} (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C) :
    (AstralPro2.greedyFrom w (C, R) l).1 = C ∪ l.toFinset ∧
      IsBinaryClusterTree univ (C ∪ l.toFinset) (AstralPro2.greedyFrom w (C, R) l).2 := by
  induction l generalizing 𝒞 C R with
  | nil =>
    rw [List.toFinset_nil, union_empty]
    exact ⟨rfl, hR.mono (subset_univ 𝒞)⟩
  | cons i rest ih =>
    have hi : i ∉ C := hdisj i List.mem_cons_self
    have hP := hR.of_mem_placements hi (theorem3 w 𝒞 C R i hR hi).1
    rw [List.toFinset_cons, union_insert, ← insert_union]
    exact ih hP (List.nodup_cons.1 hl).2 (forall_notMem_insert_of_nodup hl hdisj)

/-- A round of the greedy search on an order of all the species gives a binary tree on all of
them. -/
theorem isBinaryClusterTree_greedyTree [Nonempty X] (w : QuartetTree X → ℝ)
    {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    IsBinaryClusterTree univ univ (greedyTree w l) := by
  cases l with
  | nil => exact absurd (hall (Classical.arbitrary X)) List.not_mem_nil
  | cons x rest =>
    have hdisj : ∀ j ∈ rest, j ∉ ({x} : Finset X) := fun j hj hjx =>
      (List.nodup_cons.1 hl).1 (mem_singleton.1 hjx ▸ hj)
    have h := (IsBinaryClusterTree.greedyFrom w (IsBinaryClusterTree.leaf (𝒞 := univ) x)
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
/-- The restriction of a tree to `C` is its trace forest on `C`, `Phylogenetics.traceForest`. -/
theorem restrictTo_eq_traceForest (C : Finset X) (R : Finset (Finset X)) :
    restrictTo C R = traceForest C R :=
  filter_image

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

/-- Placing species outside `C₀ ⊆ C` onto a tree on `C` does not change the restriction of the
tree to `C₀`. -/
theorem restrictTo_greedyFrom_of_subset (w : QuartetTree X → ℝ)
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {C₀ : Finset X} (hC₀ : C₀ ⊆ C) {l : List X} (hl : l.Nodup)
    (hdisj : ∀ i ∈ l, i ∉ C) :
    restrictTo C₀ (greedyFrom w (C, R) l).2 = restrictTo C₀ R := by
  induction l generalizing 𝒞 C R with
  | nil => rfl
  | cons i rest ih =>
    have hi : i ∉ C := hdisj i List.mem_cons_self
    have hmem := (theorem3 w 𝒞 C R i hR hi).1
    have hP := hR.of_mem_placements hi hmem
    obtain ⟨U, hU, hUe⟩ := mem_image.1 hmem
    change restrictTo C₀ (greedyFrom w (insert i C, placeBest w R C i) rest).2 = _
    rw [ih hP (hC₀.trans (subset_insert i C)) (List.nodup_cons.1 hl).2
      (forall_notMem_insert_of_nodup hl hdisj), ← hUe,
      restrictTo_place_of_notMem hU fun h => hi (hC₀ h)]

/-- **Placing species onto a backbone keeps the backbone** (Zhang, Mirarab 2022, Section 2,
feature (iii)): placing the species of a list, none of them on the backbone tree `R₀` on `C₀`,
gives a tree whose restriction to `C₀` is `R₀`. -/
theorem restrict_greedyFrom (w : QuartetTree X → ℝ) {𝒞 : Finset (Finset X)}
    {C₀ : Finset X} {R₀ : Finset (Finset X)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List X}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ := by
  rw [restrictTo_greedyFrom_of_subset w hR₀ Subset.rfl hl hdisj, restrictTo_eq_self hR₀]

end AstralPro2
