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

/-- A placement of `i ∉ C` above a node of a binary tree on `C` is a binary tree on `insert i C`. -/
theorem IsBinaryClusterTree.place {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U : Finset X} (hU : U ∈ R) :
    IsBinaryClusterTree univ (insert i C) (place R U i) := by
  sorry

/-- The placements of `i ∉ C` on a binary tree on `C` are binary trees on `insert i C`. -/
theorem IsBinaryClusterTree.of_mem_placements {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C)
    {P : Finset (Finset X)} (hP : P ∈ placements R i) :
    IsBinaryClusterTree univ (insert i C) P := by
  sorry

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

/-- Placing the species of a list, none of them already on the tree and none twice, gives a binary
tree on them and the species of the starting tree, given Theorem 3 of wASTRAL. -/
theorem IsBinaryClusterTree.greedyFrom (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {l : List X} (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C) :
    (AstralPro2.greedyFrom w (C, R) l).1 = C ∪ l.toFinset ∧
      IsBinaryClusterTree univ (C ∪ l.toFinset) (AstralPro2.greedyFrom w (C, R) l).2 := by
  sorry

/-- A round of the greedy search on an order of all the species gives a binary tree on all of
them, given Theorem 3 of wASTRAL. -/
theorem isBinaryClusterTree_greedyTree [Nonempty X] (hT3 : Theorem3 X) (w : QuartetTree X → ℝ)
    {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    IsBinaryClusterTree univ univ (greedyTree w l) := by
  sorry

/-- The restriction of a tree, given by its clusters, to the species `C`: the nonempty traces of
its clusters on `C`. -/
def restrictTo (C : Finset X) (R : Finset (Finset X)) : Finset (Finset X) :=
  (R.image (· ∩ C)).filter Finset.Nonempty

/-- A placement of `i ∉ C` on a tree on `C`, restricted to `C`, is the tree. -/
theorem restrictTo_place {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 C R) {i : X} (hi : i ∉ C) {U : Finset X} (hU : U ∈ R) :
    restrictTo C (place R U i) = R := by
  sorry

/-- **Placing species onto a backbone keeps the backbone** (Zhang, Mirarab 2022, Section 2,
feature (iii)): given Theorem 3 of wASTRAL, placing the species of a list, none of them on the
backbone tree `R₀` on `C₀`, gives a tree whose restriction to `C₀` is `R₀`. -/
theorem restrict_greedyFrom (hT3 : Theorem3 X) (w : QuartetTree X → ℝ) {𝒞 : Finset (Finset X)}
    {C₀ : Finset X} {R₀ : Finset (Finset X)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List X}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ := by
  sorry

end AstralPro2
