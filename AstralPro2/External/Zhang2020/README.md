# ASTRAL-Pro (Zhang, Scornavacca, Molloy, Mirarab 2020)

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: quartet-based species-tree
inference despite paralogy*, Mol. Biol. Evol. 37 (2020), 3292-3307,
<https://doi.org/10.1093/molbev/msaa139>.

ASTRAL-Pro 2 maximizes ASTRAL-Pro's per-locus quartet score. This directory states, in the source's
terms, what ASTRAL-Pro 2's claims use:

| Source | Lean | Status |
| --- | --- | --- |
| Definitions 1-5: tagged gene family trees, speciation-driven quartets (SQs), the anchor LCA `ψ_G(Q)`, equivalent SQs, the per-locus quartet score `q(S, G)` | [`External.Zhang2020.GeneFamilyTree`](Defs.lean#L49), `.IsTagged`, `.IsSQ`, `.anchors`, `.anchorLCA`, `.Equivalent`, `.Matches`, `.perLocusScore`, [`perLocusScoreTotal`](../../../palomar/AstralPro2/Challenge.lean#L280) | definitions |
| Proposition 1: equivalent SQs have the same topology, mapped to species | [`External.Zhang2020.Proposition1`](Defs.lean#L132) (a statement) | assumed: a named hypothesis of the statements whose proofs use it |

A gene family tree is given by its clusters on the gene copies `Fin m` (the paper's
`ℒ_G = {1, …, m_G}`), with the species `α_G` of each copy and the tag of each node. The topology of a
quartet `Q` in `G` is read from its cherries, the sets `U ∩ Q` with two elements for `U` a cluster.

Proposition 1 is a result of ASTRAL-Pro, which its formalization, lean4-astral-pro, in progress, is
to prove. Until that repository proves it and is published, Proposition 1 is a hypothesis here;
then this repository requires it and proves the statement from its theorem.
