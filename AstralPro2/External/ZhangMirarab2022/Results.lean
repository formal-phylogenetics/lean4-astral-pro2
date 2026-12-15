module

public import AstralPro2.External.ZhangMirarab2022.Defs
public import PhyloAstral.Placement
public import Wastral.Algorithm.AstralPro2Bridge

/-!
# wASTRAL: Theorem 3 and the final dynamic program, proved

The two results of Zhang, Mirarab 2022 (wASTRAL) that ASTRAL-Pro 2's claims use, stated in
`AstralPro2.External.ZhangMirarab2022.Defs` in the source's terms, proved from their formalization,
[lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral): `theorem3` from
`Wastral.AstralPro2.theorem3`, and `dynamicProgram` from `Wastral.AstralPro2.dynamicProgram`. That
repository states them over definitions with the same text as those of `Defs.lean`, in the namespace
`Wastral.AstralPro2`, and with the placements and the restricted weights of the library
[lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral)
(`PhyloAstral.place`, `PhyloAstral.placements`, `PhyloAstral.restrictWeight`); the lemmas below show
that the two sets of definitions agree.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.ZhangMirarab2022

open Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The definitions agree with those of lean4-wastral -/

theorem rootedNodes_eq_wastral (R : Finset (Finset X)) :
    rootedNodes R = Wastral.AstralPro2.rootedNodes R := rfl

theorem nodeSplits_eq_wastral (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    nodeSplits 𝒩 C = Wastral.AstralPro2.nodeSplits 𝒩 C := rfl

/-- The recursion over the allowed nodes is that of lean4-wastral. -/
theorem nodeValue_eq_wastral (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : nodeValue w 𝒩 C = Wastral.AstralPro2.nodeValue w 𝒩 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeValue, Wastral.AstralPro2.nodeValue.eq_1 w]
    split_ifs
    · rfl
    · refine Finset.sup_congr rfl fun A _ => ?_
      rw [ih _ (h ▸ card_lt_of_mem_nodeSplits A.2) A.1 rfl,
        ih _ (h ▸ card_sdiff_lt_of_mem_nodeSplits A.2) _ rfl]

theorem nodeOptimalSplits_eq_wastral (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : nodeOptimalSplits w 𝒩 C = Wastral.AstralPro2.nodeOptimalSplits w 𝒩 C := by
  unfold nodeOptimalSplits Wastral.AstralPro2.nodeOptimalSplits
  refine filter_congr fun A _ => ?_
  rw [nodeValue_eq_wastral, nodeValue_eq_wastral, nodeValue_eq_wastral]

omit [Fintype X] [DecidableEq X] in
/-- The elements chosen from equal nonempty sets are equal. -/
private theorem choose_eq_choose_of_eq {s t : Finset (Finset X)} (e : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) : hs.choose = ht.choose := by
  subst e
  rfl

/-- Backtracking over the allowed nodes is that of lean4-wastral. -/
theorem nodeTrace_eq_wastral (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : nodeTrace w 𝒩 C = Wastral.AstralPro2.nodeTrace w 𝒩 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [nodeTrace, Wastral.AstralPro2.nodeTrace.eq_1 w]
    have hs := nodeOptimalSplits_eq_wastral w 𝒩 C
    by_cases h1 : (nodeOptimalSplits w 𝒩 C).Nonempty
    · have h2 : (Wastral.AstralPro2.nodeOptimalSplits w 𝒩 C).Nonempty := hs ▸ h1
      have hA := (mem_filter.1 h2.choose_spec).1
      rw [dite_eq_left h1, dite_eq_left h2, choose_eq_choose_of_eq hs h1 h2,
        ih _ (h ▸ Wastral.AstralPro2.card_lt_of_mem_nodeSplits hA) _ rfl,
        ih _ (h ▸ Wastral.AstralPro2.card_sdiff_lt_of_mem_nodeSplits hA) _ rfl]
    · have h2 : ¬ (Wastral.AstralPro2.nodeOptimalSplits w 𝒩 C).Nonempty := hs ▸ h1
      rw [dite_eq_right h1, dite_eq_right h2]

omit [Fintype X] in
theorem restrictWeight_eq_phyloAstral (C : Finset X) (w : QuartetTree X → ℝ) :
    restrictWeight C w = PhyloAstral.restrictWeight C w := rfl

omit [Fintype X] in
theorem place_eq_phyloAstral (R : Finset (Finset X)) (U : Finset X) (i : X) :
    place R U i = PhyloAstral.place R U i := rfl

omit [Fintype X] in
theorem placements_eq_phyloAstral (R : Finset (Finset X)) (i : X) :
    placements R i = PhyloAstral.placements R i := rfl

theorem placementNodes_eq_wastral (R : Finset (Finset X)) (i : X) :
    placementNodes R i = Wastral.AstralPro2.placementNodes R i := rfl

theorem placeBest_eq_wastral (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X)
    (i : X) : placeBest w R C i = Wastral.AstralPro2.placeBest w R C i :=
  nodeTrace_eq_wastral _ _ _

theorem theorem3_iff_wastral (X : Type*) [Fintype X] [DecidableEq X] :
    Theorem3 X ↔ Wastral.AstralPro2.Theorem3 X := by
  unfold Theorem3 Wastral.AstralPro2.Theorem3
  simp only [placeBest_eq_wastral]
  exact Iff.rfl

theorem finalNodes_eq_wastral (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    finalNodes x₀ T = Wastral.AstralPro2.finalNodes x₀ T := rfl

theorem finalTree_eq_wastral (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ}
    (T : Fin r → Finset (Finset X)) :
    finalTree w x₀ T = Wastral.AstralPro2.finalTree w x₀ T := by
  unfold finalTree Wastral.AstralPro2.finalTree
  rw [nodeTrace_eq_wastral]
  rfl

theorem nodesIn_iff_wastral {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) :
    NodesIn T T' ↔ Wastral.AstralPro2.NodesIn T T' := Iff.rfl

theorem dynamicProgram_iff_wastral (X : Type*) [Fintype X] [DecidableEq X] :
    DynamicProgram X ↔ Wastral.AstralPro2.DynamicProgram X := by
  unfold DynamicProgram Wastral.AstralPro2.DynamicProgram
  simp only [finalTree_eq_wastral]
  exact Iff.rfl

/-! ### The two results -/

/-- **Theorem 3** (`wastral:thm:3`) of Zhang, Mirarab 2022, for any quartet weights: the output of
`Place` is a placement of largest score. Proved from lean4-wastral (`Wastral.AstralPro2.theorem3`). -/
theorem theorem3 : Theorem3 X :=
  (theorem3_iff_wastral X).2 Wastral.AstralPro2.theorem3

/-- The correctness of the final dynamic program (`wastral:dp`) of Zhang, Mirarab 2022, for any
quartet weights. Proved from lean4-wastral (`Wastral.AstralPro2.dynamicProgram`). -/
theorem dynamicProgram : DynamicProgram X :=
  (dynamicProgram_iff_wastral X).2 Wastral.AstralPro2.dynamicProgram

end External.ZhangMirarab2022
