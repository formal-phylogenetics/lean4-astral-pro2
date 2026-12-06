module

public import AstralPro2.Score.Weights

/-!
# Polytomies in gene trees

Zhang, Mirarab 2022, Section 2, feature (iv): "Unlike the original A-Pro that failed when input
trees were not binary, A-Pro2 randomly resolves polytomies; it tags resolved nodes as duplication
and hence ignores them."

A gene tree `G` with polytomies is a hierarchy of clusters, not necessarily binary, with tags on
its nodes. A resolution is a binary hierarchy `H` containing the clusters of `G`. The tags of the
resolution (`resolveTags G H`) keep those of the binary nodes of `G` (the clusters of `G` with two
children in `G`) and tag every other node of `H` as duplication: the nodes that the resolution
creates and the polytomies of `G` themselves, as ASTER's implementation of ASTRAL-Pro 2 does
(each node of the random binary resolution of a polytomy is marked, and a marked node is a
duplication). The per-locus quartet score does not depend on the resolution
(`perLocusScoreOn_resolveTags`): every SQ of a resolution has the LCAs of its triples at binary
nodes of `G` (`isSQ_resolveTags`), where all resolutions agree.

Tagging the polytomy itself as duplication matters: if it kept a speciation tag, a polytomy with
four leaves of four species would give an SQ whose topology is that of the random resolution.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AstralPro2

open Phylogenetics External.Zhang2020

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The resolution `H` of the gene tree `G`, with the tags of ASTRAL-Pro 2: a node of `H` is a
speciation exactly when it is a node of `G` with two children in `G` tagged as speciation there;
the other nodes of `H` are duplications. -/
def resolveTags (G : GeneFamilyTree S) (H : Finset (Finset (Fin G.m))) : GeneFamilyTree S where
  m := G.m
  clusters := H
  species := G.species
  isSpeciation U :=
    decide (U ∈ G.clusters ∧ (childClusters G.clusters U).card = 2) && G.isSpeciation U

/-- The tags of a resolution satisfy Definition 1 of Zhang et al. 2020 when those of the binary
nodes of `G` do. -/
theorem isTagged_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    (htag : ∀ U ∈ G.clusters, (childClusters G.clusters U).card = 2 → G.isSpeciation U = true →
      ∀ A ∈ childClusters G.clusters U, ∀ B ∈ childClusters G.clusters U, A ≠ B →
        Disjoint (G.speciesOf A) (G.speciesOf B))
    {H : Finset (Finset (Fin G.m))} (hH : IsBinaryHierarchy H) (hsub : G.clusters ⊆ H) :
    (resolveTags G H).IsTagged := by
  sorry

/-- **The resolved nodes are ignored**: in a resolution of `G`, the LCA of any three gene copies of
an SQ is a cluster of `G` with two children in `G`, and the same cluster in every resolution. -/
theorem isSQ_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H : Finset (Finset (Fin G.m))} (hH : IsBinaryHierarchy H) (hsub : G.clusters ⊆ H)
    {Q : Finset (Fin G.m)} (hQ : (resolveTags G H).IsSQ Q) {T : Finset (Fin G.m)} (hTQ : T ⊆ Q)
    (hT : T.card = 3) :
    lca H T ∈ G.clusters ∧ (childClusters G.clusters (lca H T)).card = 2 ∧
      lca H T = lca G.clusters T := by
  sorry

/-- **Polytomies are resolved without effect** (`feat:polytomy`; Zhang, Mirarab 2022, Section 2,
feature (iv)): the per-locus quartet score of any tree `T`, on any set `C` of species, is the same
for every binary resolution of the gene tree `G`, with the tags of ASTRAL-Pro 2. -/
theorem perLocusScoreOn_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (C : Finset S) (T : Finset (Finset S)) :
    perLocusScoreOn C (resolveTags G H₁) T = perLocusScoreOn C (resolveTags G H₂) T := by
  sorry

/-- The per-locus quartet score of Zhang et al. 2020 is the same for every binary resolution. -/
theorem perLocusScore_resolveTags {G : GeneFamilyTree S} (hG : IsHierarchy G.clusters)
    {H₁ H₂ : Finset (Finset (Fin G.m))} (hH₁ : IsBinaryHierarchy H₁) (hH₂ : IsBinaryHierarchy H₂)
    (hsub₁ : G.clusters ⊆ H₁) (hsub₂ : G.clusters ⊆ H₂) (T : Finset (Finset S)) :
    (resolveTags G H₁).perLocusScore T = (resolveTags G H₂).perLocusScore T := by
  sorry

end AstralPro2
