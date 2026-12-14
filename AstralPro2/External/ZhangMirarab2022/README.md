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
| Theorem 3: the placement returned is a placement of largest score | [`External.ZhangMirarab2022.Theorem3`](Defs.lean#L132) (a statement) | assumed: a named hypothesis |
| "The DP step computes an optimal species tree restricted to the tripartitions of `W*`" | [`External.ZhangMirarab2022.DynamicProgram`](Defs.lean#L161) (a statement) | assumed: a named hypothesis |

A tree on the species placed so far is a rooted binary tree on a set of species, given by its
clusters. A rooted node `(C, A)`, a cluster with one of its children, stands for the tripartition
`A | C \ A | Cᶜ`. The final dynamic program roots every tree at the pendant edge of one taxon `x₀`,
so that its nodes other than the root are the internal nodes of the unrooted tree; the constraint
is on the unrooted internal nodes ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L784)) and does not depend on `x₀`.

Theorem 3 and the correctness of the final dynamic program are results of wASTRAL, which its
formalization, lean4-wastral, in progress, is to prove for any quartet weights. Until that
repository proves them and is published they are hypotheses here; then this repository requires it
and proves these statements from its theorems. [`Theorem3`](../../../palomar/AstralPro2/Challenge.lean#L693) is the half of wASTRAL's Theorem 3 that
does not depend on the weights: the counters with which wASTRAL computes its weights (its Figure 6,
Table S1 and Propositions 5 to 7) are replaced by exact weights.
