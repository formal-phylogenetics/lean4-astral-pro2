module

public import AstralPro2.External.Zhang2020.Defs
public import AstralPro2.External.ZhangMirarab2022.Defs

/-!
# The per-locus quartet score as a weighted quartet score

ASTRAL-Pro 2 (Zhang, Mirarab 2022, Section 2) adds species one by one "at a place maximizing the
per-locus quartet score", so it scores trees on the species placed so far. The score of a tree `T`
on a set `C` of species (`perLocusScoreOn`) counts the equivalence classes of SQs whose four species
lie in `C`: gene copies of species outside `C` are left out, as ASTRAL-Pro handles missing data
(Zhang et al. 2020, after Definition 5). On all the species it is the per-locus quartet score
(`perLocusScoreOn_univ`).

Each equivalence class of SQs has one topology mapped to species (Proposition 1 of Zhang et al.
2020). Counting the classes by that topology gives quartet weights, `classWeight G s` for one gene
tree and `plWeight 𝒢 s` for all of them, and the per-locus score of any tree is the weighted
quartet score `Phylogenetics.quartetSupport` of the tree for these weights (`perLocusScoreOn_eq`,
`perLocusScoreTotalOn_eq`). This is what lets the dynamic programs of ASTRAL, which maximize a sum
of weights over the nodes of a tree, optimize the per-locus score.

* `perLocusScoreOn`, `perLocusScoreTotalOn`: the score of a tree on the species `C`.
* `HasTopology`, `classWeight`, `plWeight`: the quartet weights, restricted to the species `C`
  by `External.ZhangMirarab2022.restrictWeight`.
* `perLocusScoreOn_eq`, `perLocusScoreTotalOn_eq`: the bridge, from Proposition 1.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020
open External.ZhangMirarab2022 (restrictWeight)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The per-locus quartet score of a tree `T` on the species `C` with respect to the gene tree
`G`: the number of equivalence classes of SQs of `G` whose four species lie in `C` and whose
topology matches `T`. -/
def perLocusScoreOn (C : Finset S) (G : GeneFamilyTree S) (T : Finset (Finset S)) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ G.speciesOf Q ⊆ C ∧ G.Matches T Q).image G.classOf).card

/-- The per-locus quartet score of a tree `T` on the species `C` with respect to a set of gene
trees: the sum over the gene trees. -/
def perLocusScoreTotalOn {k : ℕ} (C : Finset S) (𝒢 : Fin k → GeneFamilyTree S)
    (T : Finset (Finset S)) : ℕ :=
  ∑ g, perLocusScoreOn C (𝒢 g) T

/-- The quartet tree `s` is the topology of the quartet `Q` of `G` mapped to species: `s` is
`α_G(P) | α_G(Q \ P)` for a cherry `P` of `Q`. -/
def HasTopology (G : GeneFamilyTree S) (Q : Finset (Fin G.m)) (s : QuartetTree S) : Prop :=
  ∃ P ∈ G.cherries Q, s.val = {G.speciesOf P, G.speciesOf (Q \ P)}

/-- The weight of the quartet tree `s` for the gene tree `G`: the number of equivalence classes of
SQs of `G` with topology `s`. -/
def classWeight (G : GeneFamilyTree S) (s : QuartetTree S) : ℕ :=
  ((univ.filter fun Q => G.IsSQ Q ∧ HasTopology G Q s).image G.classOf).card

/-- The weight of the quartet tree `s` for a set of gene trees: the sum of the weights. -/
def plWeight {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  ∑ g, (classWeight (𝒢 g) s : ℝ)

/-- On all the species, the per-locus score of a tree on a set of species is the per-locus quartet
score of Zhang et al. 2020. -/
theorem perLocusScoreOn_univ (G : GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreOn univ G T = G.perLocusScore T := by
  sorry

/-- On all the species, the total per-locus score is that of Zhang et al. 2020. -/
theorem perLocusScoreTotalOn_univ {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreTotalOn univ 𝒢 T = perLocusScoreTotal 𝒢 T := by
  sorry

/-- **The per-locus score is a weighted quartet score.** Given Proposition 1 of Zhang et al. 2020,
the per-locus score of any tree `T` on the species `C`, with respect to a tagged gene tree `G`, is
the quartet score of `T` for the weights `classWeight G` restricted to `C`. -/
theorem perLocusScoreOn_eq (hP1 : Proposition1 S) {G : GeneFamilyTree S} (hG : G.IsTagged)
    (C : Finset S) (T : Finset (Finset S)) :
    (perLocusScoreOn C G T : ℝ) =
      quartetSupport (restrictWeight C fun s => (classWeight G s : ℝ)) T := by
  sorry

/-- **The total per-locus score is a weighted quartet score**, for the weights `plWeight 𝒢`, given
Proposition 1 of Zhang et al. 2020. -/
theorem perLocusScoreTotalOn_eq (hP1 : Proposition1 S) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (C : Finset S) (T : Finset (Finset S)) :
    (perLocusScoreTotalOn C 𝒢 T : ℝ) = quartetSupport (restrictWeight C (plWeight 𝒢)) T := by
  sorry

/-- On all the species the restriction changes nothing. -/
theorem restrictWeight_univ (w : QuartetTree S → ℝ) : restrictWeight univ w = w := by
  sorry

end AstralPro2
