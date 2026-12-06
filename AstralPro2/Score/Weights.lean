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
topology matches `T`. The tags and the anchor LCAs are those of the whole gene tree, as when the
algorithm scores a tree on the species placed so far, leaving the others out. -/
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

omit [Fintype S] in
/-- The four gene copies of an SQ are in four distinct species. -/
theorem injOn_species_of_isSQ {G : GeneFamilyTree S} {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) :
    Set.InjOn G.species Q :=
  card_image_iff.1 (hQ.2.1.trans hQ.1.symm)

omit [Fintype S] [DecidableEq S] in
/-- A cherry of a quartet is a pair of its gene copies. -/
theorem subset_and_card_of_mem_cherries {G : GeneFamilyTree S} {Q P : Finset (Fin G.m)}
    (hP : P ∈ G.cherries Q) : P ⊆ Q ∧ P.card = 2 := by
  obtain ⟨hP, h2⟩ := mem_filter.1 hP
  obtain ⟨U, -, rfl⟩ := mem_image.1 hP
  exact ⟨inter_subset_right, h2⟩

omit [Fintype S] in
/-- The species of `P ⊆ Q` and of the rest of `Q` together are the species of `Q`. -/
theorem speciesOf_union_sdiff (G : GeneFamilyTree S) {Q P : Finset (Fin G.m)} (hPQ : P ⊆ Q) :
    G.speciesOf P ∪ G.speciesOf (Q \ P) = G.speciesOf Q := by
  simp only [GeneFamilyTree.speciesOf]
  rw [← image_union, union_sdiff_of_subset hPQ]

omit [Fintype S] in
/-- The species of a cherry `P` of an SQ `Q` and those of the rest of `Q` form a quartet tree. -/
theorem isQuartetTree_cherry {G : GeneFamilyTree S} {Q P : Finset (Fin G.m)} (hQ : G.IsSQ Q)
    (hP : P ∈ G.cherries Q) :
    IsQuartetTree ({G.speciesOf P, G.speciesOf (Q \ P)} : Finset (Finset S)) := by
  obtain ⟨hPQ, hP2⟩ := subset_and_card_of_mem_cherries hP
  have hinj := injOn_species_of_isSQ hQ
  have h1 : (G.speciesOf P).card = 2 := by
    rw [GeneFamilyTree.speciesOf, card_image_of_injOn (hinj.mono (coe_subset.2 hPQ)), hP2]
  have h2 : (G.speciesOf (Q \ P)).card = 2 := by
    rw [GeneFamilyTree.speciesOf, card_image_of_injOn (hinj.mono (coe_subset.2 sdiff_subset)),
      card_sdiff_of_subset hPQ, hQ.1, hP2]
  have hd : Disjoint (G.speciesOf P) (G.speciesOf (Q \ P)) := by
    have h := card_union_add_card_inter (G.speciesOf P) (G.speciesOf (Q \ P))
    rw [speciesOf_union_sdiff G hPQ, hQ.2.1, h1, h2] at h
    exact disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega))
  have hne : G.speciesOf P ≠ G.speciesOf (Q \ P) := by
    intro h
    rw [← h, disjoint_self, bot_eq_empty] at hd
    rw [hd, card_empty] at h1
    omega
  refine ⟨card_pair hne, ?_, ?_⟩
  · intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact h1
    · rw [mem_singleton.1 hB]
      exact h2
  · intro B hB D hD hBD
    rcases mem_insert.1 hB with rfl | hB <;> rcases mem_insert.1 hD with rfl | hD
    · exact absurd rfl hBD
    · rw [mem_singleton.1 hD]
      exact hd
    · rw [mem_singleton.1 hB]
      exact hd.symm
    · rw [mem_singleton.1 hB, mem_singleton.1 hD] at hBD
      exact absurd rfl hBD

omit [Fintype S] in
/-- A topology of a quartet `Q` has the species of `Q` as its taxa. -/
theorem taxa_of_hasTopology {G : GeneFamilyTree S} {Q : Finset (Fin G.m)} {s : QuartetTree S}
    (h : HasTopology G Q s) : s.taxa = G.speciesOf Q := by
  obtain ⟨P, hP, hs⟩ := h
  rw [QuartetTree.taxa, hs, sup_insert, sup_singleton, id, id,
    speciesOf_union_sdiff G (subset_and_card_of_mem_cherries hP).1]

omit [Fintype S] in
/-- By Proposition 1, two SQs of the same equivalence class of a tagged gene tree have the same
topology. -/
theorem eq_of_hasTopology (hP1 : Proposition1 S) {G : GeneFamilyTree S} (hG : G.IsTagged)
    {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂)
    (hc : G.classOf Q₁ = G.classOf Q₂) {s₁ s₂ : QuartetTree S} (hs₁ : HasTopology G Q₁ s₁)
    (hs₂ : HasTopology G Q₂ s₂) : s₁ = s₂ := by
  have ht₁ := taxa_of_hasTopology hs₁
  have ht₂ := taxa_of_hasTopology hs₂
  obtain ⟨P₁, hP₁, e₁⟩ := hs₁
  obtain ⟨P₂, hP₂, e₂⟩ := hs₂
  obtain ⟨hsp, hlca⟩ := Prod.ext_iff.1 hc
  have h := hP1 G hG Q₁ Q₂ ⟨h₁, h₂, hsp, hlca⟩ P₁ hP₁ P₂ hP₂
  refine QuartetTree.eq_of_taxa_eq_of_mem (ht₁.trans (hsp.trans ht₂.symm))
    (B := G.speciesOf P₁) ?_ ?_
  · rw [e₁]
    exact mem_insert_self _ _
  · rw [e₂]
    rcases h with h | h <;> simp [h]

/-- On all the species, the per-locus score of a tree on a set of species is the per-locus quartet
score of Zhang et al. 2020. -/
theorem perLocusScoreOn_univ (G : GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreOn univ G T = G.perLocusScore T := by
  simp [perLocusScoreOn, GeneFamilyTree.perLocusScore]

/-- On all the species, the total per-locus score is that of Zhang et al. 2020. -/
theorem perLocusScoreTotalOn_univ {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (T : Finset (Finset S)) :
    perLocusScoreTotalOn univ 𝒢 T = perLocusScoreTotal 𝒢 T := by
  simp [perLocusScoreTotalOn, perLocusScoreTotal, perLocusScoreOn_univ]

/-- **The per-locus score is a weighted quartet score.** Given Proposition 1 of Zhang et al. 2020,
the per-locus score of any tree `T` on the species `C`, with respect to a tagged gene tree `G`, is
the quartet score of `T` for the weights `classWeight G` restricted to `C`. -/
theorem perLocusScoreOn_eq (hP1 : Proposition1 S) {G : GeneFamilyTree S} (hG : G.IsTagged)
    (C : Finset S) (T : Finset (Finset S)) :
    (perLocusScoreOn C G T : ℝ) =
      quartetSupport (restrictWeight C fun s => (classWeight G s : ℝ)) T := by
  have hrhs : quartetSupport (restrictWeight C fun s => (classWeight G s : ℝ)) T =
      ∑ s ∈ univ.filter (fun s : QuartetTree S => Displays T s ∧ s.taxa ⊆ C),
        (classWeight G s : ℝ) := by
    rw [quartetSupport, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [restrictWeight]
    split_ifs <;> simp_all
  have hdisj : ((univ.filter fun s : QuartetTree S => Displays T s ∧ s.taxa ⊆ C :
      Finset (QuartetTree S)) : Set (QuartetTree S)).PairwiseDisjoint
      fun s => (univ.filter fun Q => G.IsSQ Q ∧ HasTopology G Q s).image G.classOf := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨Q₁, hQ₁, rfl⟩ := mem_image.1 hc₁
    obtain ⟨Q₂, hQ₂, hc⟩ := mem_image.1 hc₂
    simp only [mem_filter, mem_univ, true_and] at hQ₁ hQ₂
    exact hne (eq_of_hasTopology hP1 hG hQ₁.1 hQ₂.1 hc.symm hQ₁.2 hQ₂.2)
  have hset : (univ.filter fun Q => G.IsSQ Q ∧ G.speciesOf Q ⊆ C ∧ G.Matches T Q).image
      G.classOf = (univ.filter fun s : QuartetTree S => Displays T s ∧ s.taxa ⊆ C).biUnion
        fun s => (univ.filter fun Q => G.IsSQ Q ∧ HasTopology G Q s).image G.classOf := by
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨Q, ⟨hQ, hC, P, hP, A, hA, hAP⟩, rfl⟩
      have hs : HasTopology G Q ⟨_, isQuartetTree_cherry hQ hP⟩ := ⟨P, hP, rfl⟩
      have ht := taxa_of_hasTopology hs
      refine ⟨⟨_, isQuartetTree_cherry hQ hP⟩, ⟨⟨A, hA, ?_⟩, ht ▸ hC⟩, Q, ⟨hQ, hs⟩, rfl⟩
      rw [ht]
      rcases hAP with h | h <;> simp [h]
    · rintro ⟨s, ⟨⟨A, hA, hAs⟩, hC⟩, Q, ⟨hQ, hs⟩, rfl⟩
      have ht := taxa_of_hasTopology hs
      obtain ⟨P, hP, e⟩ := hs
      refine ⟨Q, ⟨hQ, ht ▸ hC, P, hP, A, hA, ?_⟩, rfl⟩
      rw [e, ht] at hAs
      simpa using hAs
  rw [hrhs, perLocusScoreOn, hset, card_biUnion hdisj, Nat.cast_sum]
  rfl

/-- **The total per-locus score is a weighted quartet score**, for the weights `plWeight 𝒢`, given
Proposition 1 of Zhang et al. 2020. -/
theorem perLocusScoreTotalOn_eq (hP1 : Proposition1 S) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (C : Finset S) (T : Finset (Finset S)) :
    (perLocusScoreTotalOn C 𝒢 T : ℝ) = quartetSupport (restrictWeight C (plWeight 𝒢)) T := by
  rw [perLocusScoreTotalOn, Nat.cast_sum]
  simp only [fun g => perLocusScoreOn_eq hP1 (h𝒢 g) C T, quartetSupport, restrictWeight,
    plWeight]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- On all the species the restriction changes nothing. -/
theorem restrictWeight_univ (w : QuartetTree S → ℝ) : restrictWeight univ w = w := by
  funext s
  simp [restrictWeight]

end AstralPro2
