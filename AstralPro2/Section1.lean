module

public import AstralPro2.Score.SingleCopy
public import AstralPro2.Search.Cost
public import AstralPro2.Score.Total

/-!
# Section 1 (Introduction)

The claims of Zhang, Mirarab 2022, Section 1, about the per-locus quartet score of ASTRAL-Pro and
about the running time of ASTRAL-Pro 2.

* `section1_extends` (`sec1:extends`): "The main insight of A-Pro is to extend the notion of the
  quartet score, the bedrock of ASTRAL, into multi-copy genes": on single-copy gene trees whose
  nodes are all speciations, the per-locus quartet score is ASTRAL's quartet score, the number of
  quartet trees that the species tree and the gene tree both display.
* `section1_exact` (`sec1:exact`): "While the objective function is computed exactly, the search
  space formation is heuristic": ASTRAL's dynamic program with the per-locus weights returns a tree
  of largest per-locus score among the binary trees with sides in the search space.
* `section1_linear` (`sec1:linear`): "This algorithm reduces the asymptotic running time growth
  from quadratic to linear with respect to the number of genes": a run asks for the weights of at
  most `1000 r (b + 2) n⁴` tripartitions, a number that does not depend on the gene trees, its
  output depends on the weights only through them, and each is a sum over the gene trees.

The statements on the per-locus score assume Proposition 1 of Zhang et al. 2020
(`External.Zhang2020.Proposition1`), and those on the search Theorem 3 of Zhang, Mirarab 2022
(wASTRAL, `External.ZhangMirarab2022.Theorem3`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020 External.ZhangMirarab2022

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The per-locus score extends the quartet score** (`sec1:extends`; Zhang, Mirarab 2022,
Section 1: "The main insight of A-Pro is to extend the notion of the quartet score, the bedrock of
ASTRAL, into multi-copy genes"): on a gene tree with one copy per species, given by a hierarchy,
and every node tagged as speciation, the per-locus quartet score of a tree `T` is the number of
quartets of the gene tree whose topology, mapped to species, `T` displays, and it is ASTRAL's
quartet score: the number of quartet trees on the species of the gene tree that both trees
display. -/
theorem section1_extends (G : GeneFamilyTree S) (hG : IsHierarchy G.clusters)
    (hinj : Function.Injective G.species) (hspec : ∀ U, G.isSpeciation U = true)
    (T : Finset (Finset S)) :
    G.perLocusScore T =
        (univ.filter fun Q : Finset (Fin G.m) => Q.card = 4 ∧ G.Matches T Q).card ∧
      (G.perLocusScore T : ℝ) = quartetSupport (geneQuartetWeight G) T :=
  ⟨perLocusScore_singleCopy G hinj hspec T,
    perLocusScore_singleCopy_eq_quartetSupport G hG hinj hspec T⟩

/-- **ASTRAL-Pro computes its objective exactly** (`sec1:exact`; Zhang, Mirarab 2022, Section 1),
given Proposition 1 of Zhang et al. 2020: for tagged gene trees and a search space `𝒞`, the sides of
a set of bipartitions containing those of some binary tree, ASTRAL's dynamic program with the
per-locus weights returns a binary tree with sides in `𝒞` whose per-locus quartet score is the
largest among the binary trees with sides in `𝒞`. -/
theorem section1_exact (hP1 : Proposition1 S) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)} (h𝒞 : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞)
    (hne : ∃ T, IsBinaryTree T ∧ T ⊆ 𝒞) :
    IsBinaryTree (astralTree (plWeight 𝒢) 𝒞) ∧ astralTree (plWeight 𝒢) 𝒞 ⊆ 𝒞 ∧
      ∀ T, IsBinaryTree T → T ⊆ 𝒞 →
        perLocusScoreTotal 𝒢 T ≤ perLocusScoreTotal 𝒢 (astralTree (plWeight 𝒢) 𝒞) := by
  have h := astralTree_isAstralOptimal (plWeight 𝒢) h𝒞 hne
  exact ⟨h.isBinaryTree, h.subset, fun T hT hsub =>
    (perLocusScoreTotal_le_iff hP1 h𝒢 _ _).2 (h.le T hT hsub)⟩

/-- The weight of a tripartition for the per-locus score is the sum over the gene trees of its
weight for each gene tree. -/
theorem tripartitionWeight_plWeight {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (A B D : Finset S) :
    tripartitionWeight (plWeight 𝒢) A B D =
      ∑ g, tripartitionWeight (fun s => (classWeight (𝒢 g) s : ℝ)) A B D := by
  unfold tripartitionWeight plWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **The work grows linearly with the number of genes** (`sec1:linear`; Zhang, Mirarab 2022,
Section 1), given Theorem 3 of wASTRAL: for any number `k` of gene trees, a run of ASTRAL-Pro 2 with
`r` rounds on orders of all the `n` species, a scan of the interchanges and a budget of `b`
interchanges asks for the weights of a set of at most `1000 r (b + 2) n⁴` tripartitions; its
output is the same for any weights that agree with the per-locus weights on that set; and each
per-locus weight is a sum of `k` weights, one per gene tree. So the run needs at most
`1000 r (b + 2) n⁴ k` weights of one tripartition for one gene tree. -/
theorem section1_linear (hT3 : Theorem3 S) {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (x₀ : S)
    {scan : Finset (Finset S) → List (Finset (Finset S))} (hscan : IsNNIScan scan) (b : ℕ) {r : ℕ}
    {orders : Fin r → List S} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    (runQueries (plWeight 𝒢) x₀ scan b orders).card ≤ 1000 * r * (b + 2) * Fintype.card S ^ 4 ∧
      (∀ w' : QuartetTree S → ℝ,
        (∀ q ∈ runQueries (plWeight 𝒢) x₀ scan b orders,
          tripWeight w' q = tripWeight (plWeight 𝒢) q) →
          astralPro2 w' x₀ scan b orders = astralPro2 (plWeight 𝒢) x₀ scan b orders) ∧
      ∀ q : Tripartition S,
        tripWeight (plWeight 𝒢) q = ∑ g, tripWeight (fun s => (classWeight (𝒢 g) s : ℝ)) q :=
  ⟨card_runQueries_le hT3 (plWeight 𝒢) x₀ hscan b hnd hall,
    fun _ h => astralPro2_congr hT3 x₀ hscan b hnd hall h,
    fun q => tripartitionWeight_plWeight 𝒢 q.1 q.2.1 q.2.2⟩

end AstralPro2
