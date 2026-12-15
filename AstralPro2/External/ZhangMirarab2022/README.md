# wASTRAL (Zhang, Mirarab 2022)

C. Zhang, S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
species trees*, Mol. Biol. Evol. 39 (2022), msac215, <https://doi.org/10.1093/molbev/msac215>,
"Optimization Algorithm" and Supplementary Algorithms S1 and S2.

ASTRAL-Pro 2 adopts wASTRAL's placement-based search ("a new optimization algorithm that we have
recently introduced (Zhang and Mirarab, 2022)"). This directory states it, for any quartet weights:

| Source | Lean | Status |
| --- | --- | --- |
| Supplementary Algorithm S2, `OptimalTreeDP`: ASTRAL's recursion with the splits constrained by nodes (tripartitions) | [`External.ZhangMirarab2022.nodeValue`](Defs.lean#L70), `.nodeTrace` | definitions |
| Supplementary Algorithm S1, `Place`: the dynamic program over the nodes of all placements of a species | [`External.ZhangMirarab2022.place`](Defs.lean#L109), `.placements`, `.placementNodes`, `.placeBest`, `.restrictWeight` | definitions |
| The final dynamic program over the nodes of the greedy trees | [`External.ZhangMirarab2022.finalNodes`](Defs.lean#L143), `.finalTree`, `.NodesIn` | definitions |
| Theorem 3: the placement returned is a placement of largest score | [`External.ZhangMirarab2022.Theorem3`](Defs.lean#L132) (the statement), [`External.ZhangMirarab2022.theorem3`](Results.lean#L129) ([`Results.lean`](Results.lean)) | proved from lean4-wastral's [`Wastral.AstralPro2.theorem3`](https://github.com/formal-phylogenetics/lean4-wastral/blob/7957ad726a065859244d70a59be3adb9ad24601c/Wastral/Algorithm/AstralPro2Bridge.lean#L589) |
| "The DP step computes an optimal species tree restricted to the tripartitions of `W*`" | [`External.ZhangMirarab2022.DynamicProgram`](Defs.lean#L161) (the statement), [`External.ZhangMirarab2022.dynamicProgram`](Results.lean#L134) ([`Results.lean`](Results.lean)) | proved from lean4-wastral's [`Wastral.AstralPro2.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-wastral/blob/7957ad726a065859244d70a59be3adb9ad24601c/Wastral/Algorithm/AstralPro2Bridge.lean#L607) |

A tree on the species placed so far is a rooted binary tree on a set of species, given by its
clusters. A rooted node `(C, A)`, a cluster with one of its children, stands for the tripartition
`A | C \ A | Cᶜ`. The final dynamic program roots every tree at the pendant edge of one taxon `x₀`,
so that its nodes other than the root are the internal nodes of the unrooted tree; the constraint
is on the unrooted internal nodes ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1138)) and does not depend on `x₀`.

Theorem 3 and the correctness of the final dynamic program are results of wASTRAL, proved for any
quartet weights in its formalization,
[lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral), which this repository
requires. [`External.ZhangMirarab2022.theorem3`](Results.lean#L129) and
[`External.ZhangMirarab2022.dynamicProgram`](Results.lean#L134) prove the statements here from that repository's
theorems [`Wastral.AstralPro2.theorem3`](https://github.com/formal-phylogenetics/lean4-wastral/blob/7957ad726a065859244d70a59be3adb9ad24601c/Wastral/Algorithm/AstralPro2Bridge.lean#L589) and [`Wastral.AstralPro2.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-wastral/blob/7957ad726a065859244d70a59be3adb9ad24601c/Wastral/Algorithm/AstralPro2Bridge.lean#L607), stated over
definitions with the same text as those of [`Defs.lean`](Defs.lean), and with the placements and
the restricted weights of the library
[lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) ([`PhyloAstral.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L60),
[`PhyloAstral.placements`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L64), [`PhyloAstral.restrictWeight`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L188)).
[`External.ZhangMirarab2022.Theorem3`](Defs.lean#L132) is the half of wASTRAL's Theorem 3 that does not depend on the
weights: the counters with which wASTRAL computes its weights (its Figure 6, Table S1 and
Propositions 5 to 7) are replaced by exact weights.
