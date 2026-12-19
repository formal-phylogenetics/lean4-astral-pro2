# ASTRAL-Pro (Zhang, Scornavacca, Molloy, Mirarab 2020)

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: quartet-based species-tree
inference despite paralogy*, Mol. Biol. Evol. 37 (2020), 3292-3307,
<https://doi.org/10.1093/molbev/msaa139>.

ASTRAL-Pro 2 maximizes ASTRAL-Pro's per-locus quartet score. This directory states, in the source's
terms, what ASTRAL-Pro 2's claims use:

| Source | Lean | Status |
| --- | --- | --- |
| Definitions 1-5: tagged gene family trees, speciation-driven quartets (SQs), the anchor LCA `ψ_G(Q)`, equivalent SQs, the per-locus quartet score `q(S, G)` | [`External.Zhang2020.GeneFamilyTree`](Defs.lean#L49), `.IsTagged`, `.IsSQ`, `.anchors`, `.anchorLCA`, `.Equivalent`, `.Matches`, `.perLocusScore`, [`perLocusScoreTotal`](../../../palomar/AstralPro2/Challenge.lean#L168) | definitions |
| Proposition 1: equivalent SQs have the same topology, mapped to species | [`External.Zhang2020.Proposition1`](Defs.lean#L132) (the statement), [`External.Zhang2020.proposition1`](Results.lean#L152) ([`Results.lean`](Results.lean)) | proved from lean4-astral-pro's [`AstralPro.GeneTree.prop1`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/93d1aa331306ae61d93f0cb92679048f7be3e5ee/AstralPro/Score/Quartets.lean#L1012) |
| Lemmas 2 and 4: the count `QI_pro(P, M_w)` of the classes anchored at a speciation node, and `w_pro(P)`, the score of a tripartition, which ASTRAL-Pro 2's Algorithm S1 computes | [`External.Zhang2020.qiPro`](Lemma4.lean#L303), `.wpro`, `.GTree`, `.GTree.m3` ([`Lemma4.lean`](Lemma4.lean)) | definitions, equal to lean4-astral-pro's [`AstralPro.qiPro`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/93d1aa331306ae61d93f0cb92679048f7be3e5ee/AstralPro/Score/Defs.lean#L218) and [`AstralPro.wPro`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/93d1aa331306ae61d93f0cb92679048f7be3e5ee/AstralPro/Score/Defs.lean#L239) ([`External.Zhang2020.qiPro_eq_astralPro`](Results.lean#L185), [`External.Zhang2020.wpro_eq_wPro`](Results.lean#L666), in [`Results.lean`](Results.lean)); Lemma 4's identity between `w_pro` summed over a species tree and the per-locus score is not used |

A gene family tree is given by its clusters on the gene copies `Fin m` (the paper's
`ℒ_G = {1, …, m_G}`), with the species `α_G` of each copy and the tag of each node. The topology of a
quartet `Q` in `G` is read from its cherries, the sets `U ∩ Q` with two elements for `U` a cluster.

Lemma 2 counts with the left and right child of each node, so `w_pro` is defined on ordered rooted
binary gene trees ([`External.Zhang2020.GTree`](Lemma4.lean#L53)), whose speciation nodes have children with disjoint species sets, and a
tripartition is given by a coloring of the species. [`External.Zhang2020.GTree.toGeneTree`](Results.lean#L578) is the gene tree of
lean4-astral-pro with the leaves of a [`GTree`](../../../palomar/AstralPro2/Challenge.lean#L206), numbered from left to right, its clusters, species,
left children and tags, and `w_pro` of a [`GTree`](../../../palomar/AstralPro2/Challenge.lean#L206) is [`AstralPro.wPro`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/93d1aa331306ae61d93f0cb92679048f7be3e5ee/AstralPro/Score/Defs.lean#L239) of it.

Proposition 1 is a result of ASTRAL-Pro, proved in its formalization,
[lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro), which this repository
requires. [`External.Zhang2020.proposition1`](Results.lean#L152) proves the statement here from that
repository's theorem [`AstralPro.GeneTree.prop1`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/93d1aa331306ae61d93f0cb92679048f7be3e5ee/AstralPro/Score/Quartets.lean#L1012): its gene trees carry the left child of each node,
which a gene family tree here gives by choosing a child, and the tags, the speciation-driven quartets,
the anchors and the equivalence of quartets agree.
