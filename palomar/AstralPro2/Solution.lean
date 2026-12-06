module

public import AstralPro2.Defs
public import AstralPro2.Bridge
public import AstralPro2.Section1
public import AstralPro2.Section2

/-! # ASTRAL-Pro 2 (Zhang, Mirarab 2022): the proofs of the statements of record

Restates each theorem of `AstralPro2.Challenge` word for word, in the namespace
`AstralPro2Challenge`, and proves it from the library (formalize-math-paper, Phase 6), through the
agreement of the Challenge's definitions with those of the library (`AstralPro2.Bridge`). It is the
entry point of the library. -/

@[expose] public noncomputable section

namespace AstralPro2Challenge

open Finset
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The per-locus score extends the quartet score** (Section 1): on a gene tree with one copy per
species, given by a hierarchy, and every node tagged as speciation, the per-locus quartet score of a
tree `T` is the number of quartets of the gene tree whose topology, mapped to species, `T`
displays, and it is ASTRAL's quartet score: the number of quartet trees on the species of the gene
tree that both trees display. -/
theorem section1_extends (G : GeneFamilyTree S) (hG : IsHierarchy G.clusters)
    (hinj : Function.Injective G.species) (hspec : ∀ U, G.isSpeciation U = true)
    (T : Finset (Finset S)) :
    G.perLocusScore T =
        (univ.filter fun Q : Finset (Fin G.m) => Q.card = 4 ∧ G.Matches T Q).card ∧
      (G.perLocusScore T : ℝ) = quartetSupport (geneQuartetWeight G) T := by
  obtain ⟨h1, h2⟩ := AstralPro2.section1_extends G.toLib hG hinj hspec T
  refine ⟨h1, ?_⟩
  rw [quartetSupport_eq, geneQuartetWeight_eq]
  exact h2

/-- **The work grows linearly with the number of genes** (Section 1), given Theorem 3 of wASTRAL:
for any number `k` of gene trees, a run with `r` rounds on orders of all the `n` species and a
budget of `b` interchanges reads the weights of at most `1000 r (b + 2) n⁴` tripartitions; its
output is the same for any weights that agree with the per-locus weights on them; and each
per-locus weight is a sum of `k` weights, one per gene tree. -/
theorem section1_linear (hT3 : Theorem3 S) {k : ℕ} (𝒢 : Fin k → GeneFamilyTree S) (x₀ : S)
    (b : ℕ) {r : ℕ} {orders : Fin r → List S} (hnd : ∀ j, (orders j).Nodup)
    (hall : ∀ j x, x ∈ orders j) :
    (runQueries (plWeight 𝒢) x₀ b orders).card ≤ 1000 * r * (b + 2) * Fintype.card S ^ 4 ∧
      (∀ w' : QuartetTree S → ℝ,
        (∀ q ∈ runQueries (plWeight 𝒢) x₀ b orders, tripWeight w' q = tripWeight (plWeight 𝒢) q) →
          astralPro2 w' x₀ b orders = astralPro2 (plWeight 𝒢) x₀ b orders) ∧
      ∀ q : Tripartition S,
        tripWeight (plWeight 𝒢) q = ∑ g, tripWeight (fun s => (classWeight (𝒢 g) s : ℝ)) q := by
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section1_linear ((theorem3_iff S).1 hT3)
    (fun g => (𝒢 g).toLib) x₀ b hnd hall
  refine ⟨?_, fun w' hw' => ?_, fun q => ?_⟩
  · rw [runQueries_eq]
    exact h1
  · rw [astralPro2_eq, astralPro2_eq]
    refine h2 w' fun q hq => ?_
    have h := hw' q (by rw [runQueries_eq]; exact hq)
    rw [tripWeight_eq, tripWeight_eq] at h
    exact h
  · exact (tripWeight_eq _ q).trans ((h3 q).trans
      (Finset.sum_congr rfl fun g _ => (tripWeight_eq _ q).symm))

/-- **Each species is placed where it maximizes the per-locus score** (Section 2, step (i)), given
Proposition 1 of ASTRAL-Pro and Theorem 3 of wASTRAL: for tagged gene trees, a binary tree `R` on
the species `C` and a species `i ∉ C`, the placement step returns a placement of `i` on `R` whose
per-locus score on the species `insert i C` is the largest among the placements. -/
theorem section2_place (hP1 : Proposition1 S) (hT3 : Theorem3 S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) {𝒞 : Finset (Finset S)}
    {C : Finset S} {R : Finset (Finset S)} (hR : IsBinaryClusterTree 𝒞 C R) {i : S}
    (hi : i ∉ C) :
    placeBest (plWeight 𝒢) R C i ∈ placements R i ∧
      ∀ P ∈ placements R i, perLocusScoreTotalOn (insert i C) 𝒢 P ≤
        perLocusScoreTotalOn (insert i C) 𝒢 (placeBest (plWeight 𝒢) R C i) := by
  have h := AstralPro2.section2_place ((proposition1_iff S).1 hP1) ((theorem3_iff S).1 hT3)
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 ((isBinaryClusterTree_iff 𝒞 C R).1 hR) hi
  rw [placeBest_eq]
  exact h

/-- **The interchanges improve the per-locus score** (Section 2, step (ii)), given Proposition 1 of
ASTRAL-Pro: from a binary tree `T`, with a budget of `b` moves, the interchanges make at most `b`
moves, each to a neighboring tree of strictly larger per-locus score, and end on a binary tree; if
they stop before the budget is spent, no neighbor of the last tree has a larger score. -/
theorem section2_nni (hP1 : Proposition1 S) {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S}
    (h𝒢 : ∀ g, (𝒢 g).IsTagged) (b : ℕ) {T : Finset (Finset S)} (hT : IsBinaryTree T) :
    let f := quartetSupport (plWeight 𝒢)
    (nniPath f b T).head? = some T ∧ (nniPath f b T).getLast? = some (nniPhase f b T) ∧
      (nniPath f b T).length ≤ b + 1 ∧
      List.IsChain (fun T₁ T₂ => T₂ ∈ nniNeighbors T₁ ∧
        perLocusScoreTotal 𝒢 T₁ < perLocusScoreTotal 𝒢 T₂) (nniPath f b T) ∧
      IsBinaryTree (nniPhase f b T) ∧
      ((nniPath f b T).length ≤ b →
        ∀ T' ∈ nniNeighbors (nniPhase f b T),
          perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (nniPhase f b T)) := by
  intro f
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := AstralPro2.section2_nni ((proposition1_iff S).1 hP1)
    (𝒢 := fun g => (𝒢 g).toLib) h𝒢 b hT
  have hf : f = Phylogenetics.quartetSupport (AstralPro2.plWeight fun g => (𝒢 g).toLib) :=
    funext (quartetSupport_eq _)
  rw [nniPath_eq, nniPhase_eq, hf]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The final tree** (Section 2, steps (iii) and (iv)), given Proposition 1 of ASTRAL-Pro,
Theorem 3 of wASTRAL and the correctness of its final dynamic program: for tagged gene trees and
`r ≥ 1` rounds on orders of all the species, the output is a binary tree, each of its internal nodes
is an internal node of one of the `r` greedy trees, its per-locus score is the largest among the
binary trees with that property, and so at least that of each greedy tree. -/
theorem section2_dp (hP1 : Proposition1 S) (hT3 : Theorem3 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) (b : ℕ) {r : ℕ}
    (hr : 0 < r) {orders : Fin r → List S} (hnd : ∀ j, (orders j).Nodup)
    (hall : ∀ j x, x ∈ orders j) :
    let T := fun j => greedyRound (plWeight 𝒢) b (orders j)
    IsBinaryTree (astralPro2 (plWeight 𝒢) x₀ b orders) ∧
      NodesIn T (astralPro2 (plWeight 𝒢) x₀ b orders) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ b orders)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤
        perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ b orders) := by
  intro T
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_dp ((proposition1_iff S).1 hP1)
    ((theorem3_iff S).1 hT3) ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ b
    hr hnd hall
  have hT : T = fun j => AstralPro2.greedyRound (plWeight 𝒢) b (orders j) :=
    funext fun j => greedyRound_eq _ _ _
  rw [astralPro2_eq, hT]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

/-- **The final step for greedy trees from any strategy** (Section 2, steps (i) and (iv)), given
Proposition 1 of ASTRAL-Pro and the correctness of wASTRAL's final dynamic program: for tagged gene
trees and any `r ≥ 1` binary greedy trees, however they were built (the divide-and-conquer variant
of step (i) for `n ≥ 100` included), the final tree is a binary tree whose internal nodes are
internal nodes of the greedy trees, of largest per-locus score among such trees, hence at least
that of each greedy tree. -/
theorem section2_final (hP1 : Proposition1 S) (hDP : DynamicProgram S) {k : ℕ}
    {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) {r : ℕ} (hr : 0 < r)
    {T : Fin r → Finset (Finset S)} (hT : ∀ j, IsBinaryTree (T j)) :
    IsBinaryTree (finalTree (plWeight 𝒢) x₀ T) ∧ NodesIn T (finalTree (plWeight 𝒢) x₀ T) ∧
      (∀ T', IsBinaryTree T' → NodesIn T T' →
        perLocusScoreTotal 𝒢 T' ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T)) ∧
      ∀ j, perLocusScoreTotal 𝒢 (T j) ≤ perLocusScoreTotal 𝒢 (finalTree (plWeight 𝒢) x₀ T) := by
  obtain ⟨h1, h2, h3, h4⟩ := AstralPro2.section2_final ((proposition1_iff S).1 hP1)
    ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ hr hT
  rw [finalTree_eq]
  exact ⟨h1, (nodesIn_iff _ _).2 h2, fun T' hT' hN => h3 T' hT' ((nodesIn_iff _ _).1 hN), h4⟩

/-- **The dynamic number of rounds** (Section 2, feature (ii)), given Proposition 1 of ASTRAL-Pro,
Theorem 3 of wASTRAL and the correctness of its final dynamic program: for tagged gene trees and a
sequence of orders of all the species, the heuristic settles on `8` to `24` rounds; its output is a
binary tree whose per-locus score is at least that of the output with any smaller number of rounds
and that of each greedy tree it uses; and if it stops before `24` rounds, the last four rounds did
not improve the score. -/
theorem section2_dynamic (hP1 : Proposition1 S) (hT3 : Theorem3 S) (hDP : DynamicProgram S)
    {k : ℕ} {𝒢 : Fin k → GeneFamilyTree S} (h𝒢 : ∀ g, (𝒢 g).IsTagged) (x₀ : S) (b : ℕ)
    {orders : ℕ → List S} (hnd : ∀ j, (orders j).Nodup) (hall : ∀ j x, x ∈ orders j) :
    let v := fun r => quartetSupport (plWeight 𝒢) (astralPro2 (plWeight 𝒢) x₀ b
      fun j : Fin r => orders j)
    let out := astralPro2Dynamic (plWeight 𝒢) x₀ b orders
    8 ≤ dynamicRounds v ∧ dynamicRounds v ≤ 24 ∧ IsBinaryTree out ∧
      (∀ r, 0 < r → r ≤ dynamicRounds v →
        perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ b fun j : Fin r => orders j) ≤
          perLocusScoreTotal 𝒢 out) ∧
      (∀ j < dynamicRounds v,
        perLocusScoreTotal 𝒢 (greedyRound (plWeight 𝒢) b (orders j)) ≤ perLocusScoreTotal 𝒢 out) ∧
      (dynamicRounds v < 24 →
        perLocusScoreTotal 𝒢 out = perLocusScoreTotal 𝒢 (astralPro2 (plWeight 𝒢) x₀ b
          fun j : Fin (dynamicRounds v - 4) => orders j)) := by
  intro v out
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := AstralPro2.section2_dynamic ((proposition1_iff S).1 hP1)
    ((theorem3_iff S).1 hT3) ((dynamicProgram_iff S).1 hDP) (𝒢 := fun g => (𝒢 g).toLib) h𝒢 x₀ b
    hnd hall
  have hv : v = fun r => Phylogenetics.quartetSupport (plWeight 𝒢)
      (AstralPro2.astralPro2 (plWeight 𝒢) x₀ b fun j : Fin r => orders j) :=
    funext fun r => by rw [← astralPro2_eq, ← quartetSupport_eq]
  have hout : out = AstralPro2.astralPro2Dynamic (plWeight 𝒢) x₀ b orders :=
    astralPro2Dynamic_eq _ _ _ _
  rw [hv, hout]
  simp only [astralPro2_eq, greedyRound_eq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Adding taxa onto a backbone tree** (Section 2, feature (iii)), given Theorem 3 of wASTRAL:
placing species onto a binary backbone tree `R₀` on the species `C₀`, each by the placement step,
gives a binary tree on all of them whose restriction to `C₀` is the backbone, and reads the weights
of at most `4 n²` tripartitions per species added, for `n` species. -/
theorem section2_backbone (hT3 : Theorem3 S) (w : QuartetTree S → ℝ) {𝒞 : Finset (Finset S)}
    {C₀ : Finset S} {R₀ : Finset (Finset S)} (hR₀ : IsBinaryClusterTree 𝒞 C₀ R₀) {l : List S}
    (hl : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ C₀) :
    IsBinaryClusterTree univ (C₀ ∪ l.toFinset) (greedyFrom w (C₀, R₀) l).2 ∧
      restrictTo C₀ (greedyFrom w (C₀, R₀) l).2 = R₀ ∧
      (greedyQueries w (C₀, R₀) l).card ≤ l.length * (4 * Fintype.card S ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := AstralPro2.section2_backbone ((theorem3_iff S).1 hT3) w
    ((isBinaryClusterTree_iff 𝒞 C₀ R₀).1 hR₀) hl hdisj
  rw [greedyFrom_eq, greedyQueries_eq]
  exact ⟨(isBinaryClusterTree_iff _ _ _).2 h1, h2, h3⟩

omit [Fintype S] in
/-- **Polytomies** (Section 2, feature (iv)): a gene tree with polytomies, resolved into any binary
tree whose new nodes and polytomies are tagged as duplications, has the same per-locus score for
every tree, whatever the resolution. -/
theorem section2_polytomy {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  rw [GeneFamilyTree.perLocusScore_eq, GeneFamilyTree.perLocusScore_eq, resolveTags_toLib,
    resolveTags_toLib]
  exact AstralPro2.section2_polytomy (G := G.toLib) hG hH₁ hH₂ hsub₁ hsub₂ T

end AstralPro2Challenge
