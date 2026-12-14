module

public import AstralPro2.Search.Algorithm
public import AstralPro2.Search.Subtype
public import AstralPro2.Search.Supertree

/-!
# The two-step greedy search

ASTRAL-Pro 2 builds its greedy trees by a divide-and-conquer strategy when there are at least `100`
species (Zhang, Mirarab 2022, Section 2, step (i)). The Supplementary Material details it,
"Two-step greedy tree search":

1. "Randomly selecting `m = O(√n)` taxa and build a backbone tree from them using default DP tree
   procedure, setting `r = m`;
2. place the rest of taxa on the backbone tree maximizing the A-Pro objective function;
3. use the placements to partition the taxa by the branch of the backbone tree they are placed on;
4. for each partition, successively place each taxon from the partition onto a copy of the backbone
   tree in a random order to get a fully resolved partition tree and remove taxa that are placed on
   the wrong branches (inconsistent with step 2) from the partition tree;
5. compute the super-tree of all partition trees from step 4, as the partition trees are compatible
   with each others and trivially define a unique super-tree;
6. perform at most `m` NNI moves on the super-tree;
7. add all the unplaced taxon onto the super-tree using the placement algorithm;
8. perform at most `m` NNI moves again."

A tree on some of the species is a rooted binary tree on them, given by its clusters, and a branch
of it is the edge above one of its nodes (the root included), as for the placements
(`External.ZhangMirarab2022.place`). The three placements around the root of a rooted tree give the
same unrooted tree, so the taxa placed on that edge of the unrooted backbone may fall into up to
three partitions, and a taxon placed in its partition tree on that edge, but around the root at
another of the three places, counts as wrongly placed. A taxon is placed on the wrong branch when
its place relative to the backbone in its partition tree, that is, the restriction of the partition
tree to it and the backbone, is not the placement of step 2. The wrongly placed taxa are removed
once the partition tree is complete, as "to get a fully resolved partition tree and remove taxa"
says; ASTER's code instead drops each one as soon as it is placed, before placing the next.

The random choices are parameters: the taxa `Y` of the backbone, the orders of the backbone's
rounds, and an order `σ` of all the taxa, whose restrictions give the order of each partition
(step 4) and that of the unplaced taxa (step 7). The number `m` is `Y.card`. The backbone (step 1)
and the interchanges of step 6 are run on trees whose taxa are those of `Y` and of the super-tree,
as trees over the subtypes `↥Y` and `↥Z` (`AstralPro2.Search.Subtype`); the scans of the
interchanges on such trees are given by `scanSub`.

* `branchOf`, `branchPart`: the branch of each taxon and the partitions (steps 2 and 3).
* `partitionTreeFull`, `keptTaxa`, `partitionTree`: the partition trees (step 4).
* `superTaxa`, `superTree`: the super-tree (step 5), and `existsUnique_superTree`, the claim that
  it is well defined.
* `backbone`, `twoStepTree`, `twoStepRound`: the backbone and a two-step greedy tree.
* `isBinaryTree_twoStepRound`: a two-step greedy tree is a binary tree on all the taxa.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.ZhangMirarab2022

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Steps 2 and 3: the branches and the partitions -/

/-- The branch of the backbone `B` on the taxa `Y` on which the taxon `x` is placed (step 2): the
node `U` of `B` such that `Place` puts `x` above `U`. -/
def branchOf (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (x : X) :
    Finset X :=
  if h : ∃ U ∈ B, placeBest w B Y x = place B U x then h.choose else ∅

/-- The partition of the branch above `U` (step 3): the taxa outside `Y` placed above `U`. -/
def branchPart (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y U : Finset X) : Finset X :=
  (univ \ Y).filter fun x => branchOf w B Y x = U

/-! ### Step 4: the partition trees -/

/-- The partition tree of the branch above `U` before the removal (step 4): the taxa of the
partition placed one by one onto a copy of the backbone, in the order of `σ`. -/
def partitionTreeFull (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset (Finset X) :=
  (greedyFrom w (Y, B) (σ.filter (· ∈ branchPart w B Y U))).2

/-- The taxa of the partition of `U` that are kept (step 4): those whose place relative to the
backbone, in the partition tree, is the branch above `U`. -/
def keptTaxa (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset X :=
  (branchPart w B Y U).filter fun x =>
    restrictTo (insert x Y) (partitionTreeFull w B Y σ U) = place B U x

/-- The partition tree of the branch above `U` (step 4): the taxa placed on the wrong branches
removed. -/
def partitionTree (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X)
    (U : Finset X) : Finset (Finset X) :=
  restrictTo (Y ∪ keptTaxa w B Y σ U) (partitionTreeFull w B Y σ U)

/-! ### Step 5: the super-tree -/

/-- The taxa of the super-tree: those of the backbone and those kept in the partition trees. -/
def superTaxa (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    Finset X :=
  Y ∪ B.biUnion (keptTaxa w B Y σ)

/-- The super-tree of the partition trees (step 5): the binary tree on `superTaxa` whose
restriction to the taxa of each partition tree is that tree (`existsUnique_superTree`). -/
def superTree (w : QuartetTree X → ℝ) (B : Finset (Finset X)) (Y : Finset X) (σ : List X) :
    Finset (Finset X) :=
  if h : ∃ S, IsBinaryClusterTree univ (superTaxa w B Y σ) S ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) S = partitionTree w B Y σ U then h.choose
  else ∅

/-! ### Steps 1 and 6 to 8 -/

/-- The backbone (step 1): the default DP tree procedure, `astralPro2` with `Y.card` rounds, on the
taxa `Y`, as trees over the subtype `↥Y` with the weights of the quartets on `Y`, rooted at a taxon
of `Y`, as a tree on `Y`. The rounds have the orders `ordersY` and the budget `bY` of
interchanges. -/
def backbone (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) : Finset (Finset X) :=
  if h : Y.Nonempty then
    ofSub (rootedAt (astralPro2 (subWeight Y w) ⟨h.choose, h.choose_spec⟩ (scanSub Y) bY ordersY)
      ⟨h.choose, h.choose_spec⟩)
  else ∅

/-- At most `m` interchanges on a tree `S` on the taxa `Z` (step 6), as a tree over the subtype
`↥Z`, scored by the quartets on `Z`; the result rooted at a taxon of `Z`, as a tree on `Z`. -/
def interchangesOn (w : QuartetTree X → ℝ)
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (m : ℕ)
    (Z : Finset X) (S : Finset (Finset X)) : Finset (Finset X) :=
  if h : Z.Nonempty then
    ofSub (rootedAt
      (nniPhase (quartetSupport (subWeight Z w)) (scanSub Z) m (unroot (restrictClusters Z S)))
      ⟨h.choose, h.choose_spec⟩)
  else S

/-- A two-step greedy tree from the backbone `B` on the taxa `Y` (steps 2 to 8), with the order
`σ` of the taxa and `m = Y.card`. -/
def twoStepTree (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (Y : Finset X)
    (B : Finset (Finset X)) (σ : List X) : Finset (Finset X) :=
  let Z := superTaxa w B Y σ
  let R := interchangesOn w scanSub Y.card Z (superTree w B Y σ)
  nniPhase (quartetSupport w) scan Y.card (unroot (greedyFrom w (Z, R) (σ.filter (· ∉ Z))).2)

/-- A round of the two-step greedy search (steps 1 to 8): the backbone on the taxa `Y`, then the
two-step greedy tree from it. -/
def twoStepRound (w : QuartetTree X → ℝ) (scan : Finset (Finset X) → List (Finset (Finset X)))
    (scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))) (bY : ℕ)
    (Y : Finset X) (ordersY : Fin Y.card → List Y) (σ : List X) : Finset (Finset X) :=
  twoStepTree w scan scanSub Y (backbone w scanSub bY Y ordersY) σ

/-! ### Properties -/

section Properties

variable {w : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)} {Y : Finset X} {B : Finset (Finset X)}
  {σ : List X}

/-- The branch of a taxon `x ∉ Y` is a node of the backbone, and `Place` puts `x` above it, given
Theorem 3 of wASTRAL. -/
theorem branchOf_spec (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B) {x : X} (hx : x ∉ Y) :
    branchOf w B Y x ∈ B ∧ placeBest w B Y x = place B (branchOf w B Y x) x := by
  have h : ∃ U ∈ B, placeBest w B Y x = place B U x := by
    obtain ⟨U, hU, hUe⟩ := mem_image.1 (hT3 w 𝒞 Y B x hB hx).1
    exact ⟨U, hU, hUe.symm⟩
  rw [branchOf, dite_eq_left h]
  exact h.choose_spec

/-- The order of the taxa of a partition has no repetition and misses the backbone. -/
private theorem partition_order (hσ : σ.Nodup) (U : Finset X) :
    (σ.filter (· ∈ branchPart w B Y U)).Nodup ∧
      ∀ i ∈ σ.filter (· ∈ branchPart w B Y U), i ∉ Y := by
  refine ⟨hσ.filter _, fun i hi => ?_⟩
  have := of_decide_eq_true (List.mem_filter.1 hi).2
  exact (mem_sdiff.1 (mem_filter.1 this).1).2

/-- The partition tree before the removal is a binary tree on the backbone's taxa and the
partition's, and restricts to the backbone, given Theorem 3 of wASTRAL. -/
private theorem partitionTreeFull_spec (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B)
    {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) (U : Finset X) :
    IsBinaryClusterTree univ (Y ∪ branchPart w B Y U) (partitionTreeFull w B Y σ U) ∧
      restrictTo Y (partitionTreeFull w B Y σ U) = B := by
  obtain ⟨hnd, hdisj⟩ := partition_order (w := w) (B := B) (Y := Y) hσ U
  have hl : (σ.filter (· ∈ branchPart w B Y U)).toFinset = branchPart w B Y U := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hσall x, h⟩⟩
  have h := (AstralPro2.IsBinaryClusterTree.greedyFrom hT3 w hB hnd hdisj).2
  rw [hl] at h
  exact ⟨h, restrict_greedyFrom hT3 w hB hnd hdisj⟩

/-- The partition trees are binary trees on the backbone's taxa and the kept taxa. -/
theorem isBinaryClusterTree_partitionTree (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B)
    (hY : Y.Nonempty) {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) (U : Finset X) :
    IsBinaryClusterTree univ (Y ∪ keptTaxa w B Y σ U) (partitionTree w B Y σ U) :=
  IsBinaryClusterTree.restrictTo (partitionTreeFull_spec hT3 hB hσ hσall U).1
    (union_subset_union Subset.rfl (filter_subset _ _)) (hY.mono subset_union_left)

/-- The partition trees restrict to the backbone. -/
theorem restrictTo_backbone_partitionTree (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B)
    {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) (U : Finset X) :
    restrictTo Y (partitionTree w B Y σ U) = B := by
  rw [partitionTree, restrictTo_restrictTo subset_union_left]
  exact (partitionTreeFull_spec hT3 hB hσ hσall U).2

/-- Each kept taxon is, in its partition tree, on the branch where step 2 placed it. -/
theorem restrictTo_partitionTree {σ : List X} {U : Finset X} {x : X}
    (hx : x ∈ keptTaxa w B Y σ U) :
    restrictTo (insert x Y) (partitionTree w B Y σ U) = place B U x := by
  rw [partitionTree, restrictTo_restrictTo (insert_subset (mem_union_right _ hx) subset_union_left)]
  exact (mem_filter.1 hx).2

/-- **The partition trees define a unique super-tree** (Supplementary Material, two-step greedy
tree search, step 5: "the partition trees are compatible with each others and trivially define a
unique super-tree"), given Theorem 3 of wASTRAL: there is exactly one binary tree on the taxa of the
backbone and the kept taxa whose restriction to the taxa of each partition tree is that partition
tree. -/
theorem existsUnique_superTree (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B)
    (hY : Y.Nonempty) {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    ∃! S, IsBinaryClusterTree univ (superTaxa w B Y σ) S ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) S = partitionTree w B Y σ U := by
  refine existsUnique_supertree hB (keptTaxa w B Y σ) (fun U _ => ?_) (fun U _ U' _ hUU' => ?_)
    (partitionTree w B Y σ) (fun U _ => isBinaryClusterTree_partitionTree hT3 hB hY hσ hσall U)
    (fun U _ => restrictTo_backbone_partitionTree hT3 hB hσ hσall U)
    (fun U _ x hx => restrictTo_partitionTree hx)
  · refine disjoint_left.2 fun x hx hxY => ?_
    exact (mem_sdiff.1 (mem_filter.1 (mem_filter.1 hx).1).1).2 hxY
  · refine disjoint_left.2 fun x hx hx' => hUU' ?_
    rw [← (mem_filter.1 (mem_filter.1 hx).1).2, (mem_filter.1 (mem_filter.1 hx').1).2]

/-- The super-tree is a binary tree on its taxa, with the partition trees as restrictions. -/
theorem superTree_spec (hT3 : Theorem3 X) (hB : IsBinaryClusterTree 𝒞 Y B) (hY : Y.Nonempty)
    {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryClusterTree univ (superTaxa w B Y σ) (superTree w B Y σ) ∧
      ∀ U ∈ B, restrictTo (Y ∪ keptTaxa w B Y σ U) (superTree w B Y σ) =
        partitionTree w B Y σ U := by
  have h := (existsUnique_superTree hT3 hB hY hσ hσall (w := w)).exists
  rw [superTree, dite_eq_left h]
  exact h.choose_spec

/-- Interchanges on a binary tree on at least two taxa `Z` give a binary tree on `Z`. -/
theorem isBinaryClusterTree_interchangesOn
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (m : ℕ) {Z : Finset X} {S : Finset (Finset X)}
    (hS : IsBinaryClusterTree univ Z S) (hZ : 2 ≤ Z.card) :
    IsBinaryClusterTree univ Z (interchangesOn w scanSub m Z S) := by
  have hne : Z.Nonempty := card_pos.1 (by omega)
  rw [interchangesOn, dite_eq_left hne]
  have hT := (nniPath_spec (hscanSub Z) (quartetSupport (subWeight Z w)) m
    (IsBinaryClusterTree.isBinaryTree_unroot_restrictClusters hS)).2.2.2.2.1
  refine isBinaryClusterTree_ofSub_of_isBinaryHierarchy
    (isBinaryHierarchy_rootedAt hT ?_ _)
  rw [Fintype.card_coe]
  exact hZ

/-- From a binary backbone on at least two taxa, a two-step greedy tree (steps 2 to 8) is a binary
tree on all the taxa, given Theorem 3 of wASTRAL and scans of the interchanges. -/
theorem isBinaryTree_twoStepTree (hT3 : Theorem3 X)
    {scan : Finset (Finset X) → List (Finset (Finset X))} (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (hB : IsBinaryClusterTree 𝒞 Y B) (hY : 2 ≤ Y.card)
    {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryTree (twoStepTree w scan scanSub Y B σ) := by
  have hYne : Y.Nonempty := card_pos.1 (by omega)
  set Z := superTaxa w B Y σ with hZdef
  have hZ : 2 ≤ Z.card := hY.trans (card_le_card subset_union_left)
  have hR := isBinaryClusterTree_interchangesOn (w := w) hscanSub Y.card
    (superTree_spec hT3 hB hYne hσ hσall).1 hZ
  have hnd : (σ.filter (· ∉ Z)).Nodup := hσ.filter _
  have hdisj : ∀ i ∈ σ.filter (· ∉ Z), i ∉ Z := fun i hi =>
    of_decide_eq_true (List.mem_filter.1 hi).2
  have h7 := (AstralPro2.IsBinaryClusterTree.greedyFrom hT3 w hR hnd hdisj).2
  have hu : Z ∪ (σ.filter (· ∉ Z)).toFinset = univ := eq_univ_iff_forall.2 fun x => by
    by_cases hx : x ∈ Z
    · exact mem_union_left _ hx
    · exact mem_union_right _ (List.mem_toFinset.2 (List.mem_filter.2
        ⟨hσall x, decide_eq_true hx⟩))
  rw [hu] at h7
  exact (nniPath_spec hscan (quartetSupport w) Y.card h7.isBinaryTree_unroot).2.2.2.2.1

/-- The backbone (step 1) on at least two taxa is a binary tree on them, given Theorem 3 of
wASTRAL and the correctness of its final dynamic program for trees on `↥Y`. -/
theorem isBinaryClusterTree_backbone (hT3Y : Theorem3 Y) (hDPY : DynamicProgram Y)
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (bY : ℕ) (hY : 2 ≤ Y.card)
    {ordersY : Fin Y.card → List Y} (hnd : ∀ j, (ordersY j).Nodup) (hall : ∀ j y, y ∈ ordersY j) :
    IsBinaryClusterTree univ Y (backbone w scanSub bY Y ordersY) := by
  have hne : Y.Nonempty := card_pos.1 (by omega)
  rw [backbone, dite_eq_left hne]
  have hT := (astralPro2_spec hT3Y hDPY (hscanSub Y) (subWeight Y w) ⟨hne.choose, hne.choose_spec⟩
    bY (by omega) hnd hall).1
  refine isBinaryClusterTree_ofSub_of_isBinaryHierarchy (isBinaryHierarchy_rootedAt hT ?_ _)
  rw [Fintype.card_coe]
  exact hY

/-- **A two-step greedy tree is a binary tree on all the taxa** (Supplementary Material, two-step
greedy tree search), given Theorem 3 of wASTRAL for trees on all the taxa and on `↥Y` and the
correctness of wASTRAL's final dynamic program on `↥Y`, for a backbone of at least two taxa, scans
of the interchanges, orders of the backbone's taxa for its rounds and an order of all the taxa. -/
theorem isBinaryTree_twoStepRound (hT3 : Theorem3 X) (hT3Y : Theorem3 Y) (hDPY : DynamicProgram Y)
    {scan : Finset (Finset X) → List (Finset (Finset X))} (hscan : IsNNIScan scan)
    {scanSub : ∀ Z : Finset X, Finset (Finset Z) → List (Finset (Finset Z))}
    (hscanSub : ∀ Z, IsNNIScan (scanSub Z)) (bY : ℕ) (hY : 2 ≤ Y.card)
    {ordersY : Fin Y.card → List Y} (hnd : ∀ j, (ordersY j).Nodup) (hall : ∀ j y, y ∈ ordersY j)
    {σ : List X} (hσ : σ.Nodup) (hσall : ∀ x, x ∈ σ) :
    IsBinaryTree (twoStepRound w scan scanSub bY Y ordersY σ) :=
  isBinaryTree_twoStepTree hT3 hscan hscanSub
    (isBinaryClusterTree_backbone hT3Y hDPY hscanSub bY hY hnd hall) hY hσ hσall

end Properties

end AstralPro2
