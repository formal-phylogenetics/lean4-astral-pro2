module

public import AstralPro2.External.Zhang2020.Defs
public import Phylogenetics.Tree.Splits

/-!
# On single-copy gene trees, the per-locus score is the quartet score

Zhang, Mirarab 2022, Section 1: "The main insight of A-Pro is to extend the notion of the quartet
score, the bedrock of ASTRAL, into multi-copy genes". On a gene tree with one copy per species and
every node tagged as speciation, every quartet is an SQ and is alone in its equivalence class, so
the per-locus quartet score of a species tree is the number of quartets of the gene tree whose
topology the species tree displays (`perLocusScore_singleCopy`). In the terms of ASTRAL (Mirarab et
al. 2014), it is the number of quartet trees on the species of the gene tree that both trees
display, the weighted quartet score `Phylogenetics.quartetSupport` with the weight `1` on each
quartet tree that the gene tree, its clusters mapped to species, displays
(`perLocusScore_singleCopy_eq_quartetSupport`).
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

/-- The weight of ASTRAL's quartet score for one gene tree with one copy per species: `1` on each
quartet tree on the species of the gene tree that the gene tree, its clusters mapped to species,
displays. -/
def geneQuartetWeight [Fintype S] (G : GeneFamilyTree S) (s : QuartetTree S) : ℝ :=
  if s.taxa ⊆ G.speciesOf univ ∧ Displays (G.clusters.image G.speciesOf) s then 1 else 0

/-- Two quartet trees on the same taxa are equal when a cherry of each is cut out by a set of taxa
and the two sets are nested or disjoint, as two clusters of a hierarchy are. -/
theorem quartetTree_eq_of_nested_or_disjoint {s s' : QuartetTree S} (h : s.taxa = s'.taxa)
    {A A' : Finset S} (hAA' : A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A') (hA : A ∩ s.taxa ∈ s.val)
    (hA' : A' ∩ s'.taxa ∈ s'.val) : s = s' := by
  have h2 := s.card_of_mem hA
  have h2' := s'.card_of_mem hA'
  rw [← h] at hA' h2'
  rcases hAA' with h1 | h1 | h1
  · have : A ∩ s.taxa = A' ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right h1) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h hA (by rw [this]; exact hA')
  · have : A' ∩ s.taxa = A ∩ s.taxa :=
      eq_of_subset_of_card_le (inter_subset_inter_right h1) (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h hA (by rw [← this]; exact hA')
  · have hsub : A' ∩ s.taxa ⊆ s.taxa \ (A ∩ s.taxa) := by
      intro x hx
      rw [mem_inter] at hx
      exact mem_sdiff.2 ⟨hx.2, fun hx' => disjoint_left.1 h1 (mem_inter.1 hx').1 hx.1⟩
    have hc : (s.taxa \ (A ∩ s.taxa)).card = 2 := by
      rw [card_sdiff_of_subset inter_subset_right, s.card_taxa, h2]
    have : A' ∩ s.taxa = s.taxa \ (A ∩ s.taxa) := eq_of_subset_of_card_le hsub (by omega)
    exact QuartetTree.eq_of_taxa_eq_of_mem h (by rw [this]; exact s.sdiff_mem hA) hA'

/-- **The per-locus score extends ASTRAL's quartet score** (Zhang, Mirarab 2022, Section 1): for a
gene tree with one copy per species, given by a hierarchy, and every node tagged as speciation, the
per-locus quartet score of a tree `T` is ASTRAL's quartet score of `T` with respect to the gene
tree: the number of quartet trees on the species of the gene tree that both display. -/
theorem perLocusScore_singleCopy_eq_quartetSupport [Fintype S]
    (G : GeneFamilyTree S) (hG : IsHierarchy G.clusters) (hinj : Function.Injective G.species)
    (hspec : ∀ U, G.isSpeciation U = true) (T : Finset (Finset S)) :
    (G.perLocusScore T : ℝ) = quartetSupport (geneQuartetWeight G) T := by
  have hinter : ∀ U V, G.speciesOf (U ∩ V) = G.speciesOf U ∩ G.speciesOf V :=
    fun U V => image_inter U V hinj
  have hsdiff : ∀ U V, G.speciesOf (U \ V) = G.speciesOf U \ G.speciesOf V :=
    fun U V => image_sdiff U V hinj
  have hcard : ∀ U, (G.speciesOf U).card = U.card := fun U => card_image_of_injective U hinj
  have hpre : ∀ q, q ⊆ G.speciesOf univ →
      G.speciesOf (univ.filter fun x => G.species x ∈ q) = q := by
    intro q hq
    ext y
    simp only [GeneFamilyTree.speciesOf, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, -, rfl⟩ := mem_image.1 (hq hy)
      exact ⟨x, hy, rfl⟩
  have hsupp : quartetSupport (geneQuartetWeight G) T =
      ((univ.filter fun s : QuartetTree S => Displays T s ∧ s.taxa ⊆ G.speciesOf univ ∧
        Displays (G.clusters.image G.speciesOf) s).card : ℝ) := by
    rw [natCast_card_filter, quartetSupport]
    refine sum_congr rfl fun s _ => ?_
    unfold geneQuartetWeight
    split_ifs <;> simp_all
  rw [hsupp, perLocusScore_singleCopy G hinj hspec T, Nat.cast_inj]
  symm
  refine card_bij (fun s _ => univ.filter fun x => G.species x ∈ s.taxa) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    obtain ⟨⟨A, hAT, hA⟩, hsub, U', hU', hUs⟩ := hs
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hU'
    have hQs := hpre _ hsub
    set Q := univ.filter fun x => G.species x ∈ s.taxa
    refine ⟨by rw [← hcard, hQs, s.card_taxa], U ∩ Q, ?_, A, hAT, ?_⟩
    · have hP : G.speciesOf (U ∩ Q) = G.speciesOf U ∩ s.taxa := by rw [hinter, hQs]
      simp only [GeneFamilyTree.cherries, mem_filter, mem_image]
      refine ⟨⟨U, hU, rfl⟩, ?_⟩
      rw [← hcard, hP]
      exact s.card_of_mem hUs
    · rw [hsdiff, hinter, hQs]
      rw [s.eq_pair_of_mem hUs] at hA
      simpa only [mem_insert, mem_singleton] using hA
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
    obtain ⟨-, hsub₁, U₁', hU₁', hU₁s⟩ := hs₁
    obtain ⟨-, hsub₂, U₂', hU₂', hU₂s⟩ := hs₂
    obtain ⟨U₁, hU₁, rfl⟩ := mem_image.1 hU₁'
    obtain ⟨U₂, hU₂, rfl⟩ := mem_image.1 hU₂'
    have ht : s₁.taxa = s₂.taxa :=
      (hpre _ hsub₁).symm.trans ((congrArg G.speciesOf heq).trans (hpre _ hsub₂))
    refine quartetTree_eq_of_nested_or_disjoint ht ?_ hU₁s hU₂s
    rcases hG.2.2.2 U₁ hU₁ U₂ hU₂ with h | h | h
    · exact Or.inl (image_subset_image h)
    · exact Or.inr (Or.inl (image_subset_image h))
    · exact Or.inr (Or.inr ((disjoint_image hinj).2 h))
  · intro Q hQ
    simp only [mem_filter, mem_univ, true_and] at hQ
    obtain ⟨hQ4, P, hP, A, hAT, hA⟩ := hQ
    simp only [GeneFamilyTree.cherries, mem_filter, mem_image] at hP
    obtain ⟨⟨U, hU, rfl⟩, hP2⟩ := hP
    have hq : (G.speciesOf Q).card = 4 := by rw [hcard, hQ4]
    have hB2 : (G.speciesOf (U ∩ Q)).card = 2 := by rw [hcard, hP2]
    have hBq : G.speciesOf (U ∩ Q) ⊆ G.speciesOf Q := image_subset_image inter_subset_right
    refine ⟨quartetOfCherry _ _ hq hBq hB2, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨A, hAT, ?_⟩, ?_, G.speciesOf U, mem_image_of_mem _ hU, ?_⟩
      · rw [quartetOfCherry_taxa, quartetOfCherry_val, mem_insert, mem_singleton]
        rwa [hsdiff] at hA
      · rw [quartetOfCherry_taxa]
        exact image_subset_image (subset_univ Q)
      · rw [quartetOfCherry_taxa, quartetOfCherry_val, ← hinter]
        exact mem_insert_self _ _
    · ext x
      simp [quartetOfCherry_taxa, GeneFamilyTree.speciesOf, hinj.eq_iff]

end AstralPro2
