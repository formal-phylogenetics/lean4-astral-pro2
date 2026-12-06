module

public import AstralPro2.External.Zhang2020.Defs

/-!
# On single-copy gene trees, the per-locus score is the quartet score

Zhang, Mirarab 2022, Section 1: "The main insight of A-Pro is to extend the notion of the quartet
score, the bedrock of ASTRAL, into multi-copy genes". On a gene tree with one copy per species and
every node tagged as speciation, every quartet is an SQ and is alone in its equivalence class, so
the per-locus quartet score of a species tree is the number of quartets of the gene tree whose
topology the species tree displays: ASTRAL's quartet score.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020

variable {S : Type*} [DecidableEq S]

/-- **The per-locus score extends the quartet score** (`sec1:extends`; Zhang, Mirarab 2022,
Section 1): for a gene tree with one copy per species and every node tagged as speciation, the
per-locus quartet score of a tree `T` is the number of quartets of the gene tree whose topology,
mapped to species, `T` displays. -/
theorem perLocusScore_singleCopy (G : GeneFamilyTree S) (hinj : Function.Injective G.species)
    (hspec : ∀ U, G.isSpeciation U = true) (T : Finset (Finset S)) :
    G.perLocusScore T =
      (univ.filter fun Q : Finset (Fin G.m) => Q.card = 4 ∧ G.Matches T Q).card := by
  have hSQ : ∀ Q : Finset (Fin G.m), G.IsSQ Q ↔ Q.card = 4 := by
    intro Q
    refine ⟨fun h => h.1, fun h => ⟨h, ?_, fun _ _ _ => hspec _⟩⟩
    rw [GeneFamilyTree.speciesOf, card_image_of_injective _ hinj, h]
  rw [GeneFamilyTree.perLocusScore, card_image_of_injOn]
  · simp only [hSQ]
  · intro Q₁ _ Q₂ _ h
    exact image_injective hinj (Prod.ext_iff.1 h).1

end AstralPro2
