module

public import AstralPro2.Score.Weights

/-!
# The total per-locus score of a tree on all the species

The per-locus quartet score `q(T, 𝒢)` of Zhang et al. 2020 is the weighted quartet score of `T` for
the weights `plWeight 𝒢` (`perLocusScoreTotal_eq_quartetSupport`), by Proposition 1 of Zhang et
al. 2020: the form in which the claims of ASTRAL-Pro 2 about its search, stated for the weighted
quartet score, become claims about the per-locus score.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020 External.ZhangMirarab2022

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The per-locus quartet score of a tree with respect to tagged gene trees is its weighted quartet
score for the weights `plWeight 𝒢`. -/
theorem perLocusScoreTotal_eq_quartetSupport {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (T : Finset (Finset S)) :
    (perLocusScoreTotal 𝒢 T : ℝ) = quartetSupport (plWeight 𝒢) T := by
  rw [← perLocusScoreTotalOn_univ, perLocusScoreTotalOn_eq h𝒢 univ T, restrictWeight_univ]

/-- Comparing per-locus scores is comparing the weighted quartet scores for the weights
`plWeight 𝒢`. -/
theorem perLocusScoreTotal_le_iff {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (T T' : Finset (Finset S)) :
    perLocusScoreTotal 𝒢 T ≤ perLocusScoreTotal 𝒢 T' ↔
      quartetSupport (plWeight 𝒢) T ≤ quartetSupport (plWeight 𝒢) T' := by
  rw [← perLocusScoreTotal_eq_quartetSupport h𝒢, ← perLocusScoreTotal_eq_quartetSupport h𝒢,
    Nat.cast_le]

/-- A strict comparison of per-locus scores is one of the weighted quartet scores for the weights
`plWeight 𝒢`. -/
theorem perLocusScoreTotal_lt_iff {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (T T' : Finset (Finset S)) :
    perLocusScoreTotal 𝒢 T < perLocusScoreTotal 𝒢 T' ↔
      quartetSupport (plWeight 𝒢) T < quartetSupport (plWeight 𝒢) T' := by
  rw [← perLocusScoreTotal_eq_quartetSupport h𝒢, ← perLocusScoreTotal_eq_quartetSupport h𝒢,
    Nat.cast_lt]

/-- Equal weighted quartet scores for the weights `plWeight 𝒢` are equal per-locus scores. -/
theorem perLocusScoreTotal_eq_iff {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (T T' : Finset (Finset S)) :
    perLocusScoreTotal 𝒢 T = perLocusScoreTotal 𝒢 T' ↔
      quartetSupport (plWeight 𝒢) T = quartetSupport (plWeight 𝒢) T' := by
  rw [← perLocusScoreTotal_eq_quartetSupport h𝒢, ← perLocusScoreTotal_eq_quartetSupport h𝒢,
    Nat.cast_inj]

/-- Comparing per-locus scores on the species `C` is comparing the weighted quartet scores for the
weights `plWeight 𝒢` restricted to `C`. -/
theorem perLocusScoreTotalOn_le_iff {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (C : Finset S)
    (T T' : Finset (Finset S)) :
    perLocusScoreTotalOn C 𝒢 T ≤ perLocusScoreTotalOn C 𝒢 T' ↔
      quartetSupport (restrictWeight C (plWeight 𝒢)) T ≤
        quartetSupport (restrictWeight C (plWeight 𝒢)) T' := by
  rw [← perLocusScoreTotalOn_eq h𝒢, ← perLocusScoreTotalOn_eq h𝒢, Nat.cast_le]

end AstralPro2
