# Audit of the paper and the formalization

Paper: Chao Zhang, Siavash Mirarab, *ASTRAL-Pro 2: ultrafast species tree reconstruction from
multi-copy gene family trees*, Bioinformatics 38(21) (2022), 4949-4950,
[doi:10.1093/bioinformatics/btac620](https://doi.org/10.1093/bioinformatics/btac620), an
Applications Note, and its Supplementary Material (three pages: Figures S1 and S2, the data sets,
Algorithm S1 and the optimization algorithm). The audit was made against the published texts; the
paper has no arXiv or bioRxiv version and no TeX source. Labels such as `sec2:dp` and `supp:supertree`
are assigned by the formalization, since neither text numbers its results.

Status of the formalization:

- Every mathematical claim of the paper's two sections is stated and proved: the per-locus quartet
  score as ASTRAL's quartet score on single-copy gene trees, the exactness of ASTRAL-Pro's
  objective, the work linear in the number of genes, the placement step, the nearest-neighbor
  interchanges, the final step over the greedy trees (also for greedy trees built in any way), the
  dynamic number of rounds, backbones and polytomies.
- So is the algorithm of the Supplementary Material: the counters of Algorithm S1, which compute
  ASTRAL-Pro's weights once a term of its line 7 is removed (E5), and not as printed; the
  interchanges as first-improvement moves; the two-step greedy search for at least `100` species,
  with the claim that its partition trees define a unique super-tree; and the overall algorithm,
  with its rule for the number of rounds (E7).
- The results of the earlier papers of the ASTRAL family that the claims use are proved:
  Proposition 1 of ASTRAL-Pro (Zhang et al. 2020), stated in [`AstralPro2/External/`](../../AstralPro2/External) in its source's
  terms and proved from its formalization, lean4-astral-pro, and Theorem 3 and the correctness of
  the final dynamic program of wASTRAL (Zhang, Mirarab 2022), proved in the library of ASTRAL and
  the methods built on it, lean4-phylo-astral. This repository requires both (Section 2).
- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and so do those of the repositories it requires
  (Section 8).
- The Challenge, [`palomar/AstralPro2/Challenge.lean`](../../palomar/AstralPro2/Challenge.lean), states the paper's claims in Mathlib's
  vocabulary; the Solution proves them from the library through [`AstralPro2.Bridge`](../../AstralPro2/Bridge.lean), and
  Comparator accepts it, with the NanoDa and Lean kernels.
- The statements are the paper's and its Supplementary Material's, read as Section 6 says. Neither
  gives proofs, so every proof is the formalization's own (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E5: in the Supplementary Material, Algorithm S1's line 7 has a term that counts the balanced quartet classes at a second tripartition, so the counter is not ASTRAL-Pro's `w_pro`, which the caption says it computes; ASTER's code omits the term, and without it the claim holds. |
| Imprecise or inconsistent claims | E1: "from quadratic to linear": ASTRAL-Pro's proven bound (its Claim 3) is super-quadratic in the number of genes, and "quadratic" describes the observed growth; the linear growth of ASTRAL-Pro 2 is proved. E3: step (iv) constrains the internal nodes of the output, feature (ii) speaks of bipartitions; the Supplementary Material settles on the nodes. E7: the main text stops adding rounds when the score does not improve, the Supplementary Material when the tree does not change. |
| Gaps | E2: the main text does not define the score of a tree on the species placed so far; the Supplementary Material does. E4: "it tags resolved nodes as duplication and hence ignores them" holds only if every node of the resolution, the polytomy itself included, is tagged as duplication; under narrower readings of "resolved nodes" the score depends on the random resolution. E6: the interchanges examine "all previously unexplored branches", which is undefined, and under one reading they can stop before "no improvement is possible". |
| Missing hypotheses | none; E4's reading is stated in the formalization. |
| Redundant hypotheses | none in the paper; the formalization's single-copy count holds for any gene tree (Section 5). |
| Typos | E8: a reference's arXiv number, minor slips of wording and of a figure, and in the Supplementary Material a procedure's name and slips of wording. |
| Use of cited results | ASTRAL-Pro's per-locus score and its Lemma 4: correct, but for Algorithm S1's line 7 (E5). wASTRAL's search: correct as far as the formalization can check; adopting it for the per-locus score needs that score to be a weighted quartet score, which the paper leaves implicit and which holds by ASTRAL-Pro's Proposition 1, and counters that compute the per-locus weights, which Algorithm S1 gives once corrected (Section 2). |

## 2. Results from prior work and how the paper uses them

### Proved in `External/` and in the required libraries

| Result | Where the paper uses it | Source | Statement in the formalization | Proof |
| --- | --- | --- | --- | --- |
| Proposition 1: equivalent SQs have the same topology, mapped to species | Throughout: it makes the per-locus score a sum over quartet trees, which the placement and the dynamic programs optimize | Zhang et al. 2020, Materials and Methods | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132), proved as [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152) | From lean4-astral-pro, [`AstralPro.GeneTree.prop1`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/12cbf2f1ac41e90ddb3d22775022aca09451e869/AstralPro/Score/Quartets.lean#L1012) |
| Theorem 3: the placement step returns a placement of largest score | Section 2, step (i): "add species one-by-one ... at a place maximizing the per-locus quartet score" | Zhang, Mirarab 2022 (wASTRAL), Theorem 3 and Supplementary Algorithm S1 | [`PhyloAstral.Theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L149), proved as [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) | In lean4-phylo-astral, acknowledged to Zhang, Mirarab 2022 and to lean4-wastral |
| The final dynamic program computes an optimal tree restricted to the tripartitions of the greedy trees | Section 2, step (iv) | Zhang, Mirarab 2022 (wASTRAL), "Dynamic Programming" and Supplementary Algorithm S2 | [`PhyloAstral.DynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L178), proved as [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) | In lean4-phylo-astral, acknowledged to Zhang, Mirarab 2022 and to lean4-wastral |

Proposition 1 is stated in [`AstralPro2/External/Zhang2020/`](../../AstralPro2/External/Zhang2020), with the definitions of ASTRAL-Pro in its
own terms, and was checked against its source. `Proposition1` states that the cherries of two
equivalent SQs give the same split of their four species, the unrooted form of "Ω(G↾Q₁) and
Ω(G↾Q₂) are isomorphic", and all the per-locus score needs. lean4-astral-pro proves the rooted form,
that the two trees on species are equal, for gene trees that carry the left child of each node: a
gene family tree here gives one by choosing a child of each node, and the tags, the
speciation-driven quartets, the anchors and the equivalence agree ([`AstralPro2/External/Zhang2020/Results.lean`](../../AstralPro2/External/Zhang2020/Results.lean)).
`w_pro` of Lemmas 2 and 4 is defined there on ordered gene trees with species at their leaves
([`External.Zhang2020.GTree`](../../AstralPro2/External/Zhang2020/Lemma4.lean#L53)), and equals lean4-astral-pro's [`AstralPro.wPro`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/12cbf2f1ac41e90ddb3d22775022aca09451e869/AstralPro/Score/Defs.lean#L239) of the gene tree with
the same leaves, clusters, species, left children and tags ([`External.Zhang2020.wpro_eq_wPro`](../../AstralPro2/External/Zhang2020/Results.lean#L666)).
ASTRAL-Pro's supplementary proof of Proposition 1 is corrected by a corrigendum (Section 10).
`Theorem3` is the half of the source's Theorem 3 that does not depend on the weights, for any real
weights in place of the source's: the dynamic program over the nodes of all placements returns a
placement of largest score. The source proves its theorem for its own weights, computed by counters
(its Figure 6, Table S1 and Propositions 5 to 7), which `Theorem3` replaces by exact weights.
`DynamicProgram` is ASTRAL's recursion over the nodes of the greedy trees, all rooted at one taxon,
and follows ASTRAL-Pro 2's wording of the constraint (Section 6). lean4-phylo-astral states both
over its definitions of the search, [`PhyloAstral.nodeValue`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L101), [`PhyloAstral.nodeTrace`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L121),
[`PhyloAstral.placeBest`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L141) and [`PhyloAstral.finalTree`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L165), with its placements and restricted weights,
[`PhyloAstral.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L60), [`PhyloAstral.placements`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L64) and [`PhyloAstral.restrictWeight`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L188), which the library
of this repository uses and which [`AstralPro2.Bridge`](../../AstralPro2/Bridge.lean) proves equal to the Challenge's. The two-step greedy search of the
Supplementary Material runs the default search on the species of a backbone, as trees over the
subtype of those species; the two theorems hold for any finite type of species, so the statements on
it use them there too.

### Assumed

None.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| ASTRAL's dynamic program over bipartitions solves the problem restricted to them | Section 1, "the objective function is computed exactly" | [`Phylogenetics.astralTree_isAstralOptimal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1226) (lean4-phylogenetics) |
| Each quartet tree displayed by a binary tree is anchored at exactly two of its nodes | the dynamic programs | [`Phylogenetics.two_mul_quartetSupport_unroot`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L534) (lean4-phylogenetics) |
| A nearest-neighbor interchange of a binary tree is a binary tree | step (ii) | [`AstralPro2.IsBinaryTree.nniMove`](../../AstralPro2/Search/NNI.lean#L106), from [`Phylogenetics.IsBinaryTree.nni`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/NNI.lean#L291) (lean4-phylogenetics), whose interchanges on four subtrees are those here on three ([`AstralPro2.isNNI_iff_isNNIQuad`](../../AstralPro2/Search/NNI.lean#L71), [`AstralPro2.nniMove_eq_nni`](../../AstralPro2/Search/NNI.lean#L94)) |
| Placing a species on a binary tree gives a binary tree | step (i) | [`Phylogenetics.IsBinaryClusterTree.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L155) (lean4-phylo-astral) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| ASTRAL-Pro's per-locus quartet score (Zhang et al. 2020) | Sections 1 and 2 | Correct. |
| ASTRAL-Pro's `w_pro` (Zhang et al. 2020, Lemmas 2 and 4) | Supplementary Material, Algorithm S1, which computes it | The definition is used correctly; the counters of Algorithm S1 compute it once a term of line 7 is removed (E5). |
| wASTRAL's placement-based search (Zhang, Mirarab 2022) | Section 2 | Correct as far as can be checked. wASTRAL's search maximizes a weighted quartet score; the per-locus score is one (`perLocusScoreTotalOn_eq`, from Proposition 1), though the paper does not say so. The search also needs counters that compute the per-locus weights of tripartitions, which Algorithm S1 adapts from wASTRAL's (E5). |

The other citations give context and are not used in the claims: Hill et al. 2020, Willson et al.
2022, Yan et al. 2022, Smith and Hahn 2021, Mirarab et al. 2021, Yin et al. 2019 (ASTRAL-MP), Mai
and Mirarab 2022 (tree completion), Molloy and Warnow 2020 (the S100 data).

## 3. Errors and gaps in the paper

### E1. Section 1, "from quadratic to linear"

"This algorithm reduces the asymptotic running time growth from quadratic to linear with respect to
the number of genes." The linear part is a claim about ASTRAL-Pro 2, and it holds in the following
form (`section1_linear`): a run with `r` rounds, `n` species and a budget of `b` interchanges reads
the weights of at most `1000 r (b + 2) n⁴` tripartitions, a number that does not depend on the gene
trees; its output depends on the weights only through them; and each weight is a sum of one term per
gene tree. The cost of one per-gene term, which ASTRAL-Pro 2 computes with the counters of
Algorithm S1 (E5), is not modelled. The quadratic part is a claim about ASTRAL-Pro, whose running time ASTRAL-Pro
bounds by `O(D|X|^1.73)` (its Claim 3), where both the search space `X` and the number `D` of
distinct gene tree tripartitions tagged as speciations grow with the number of genes: the proven
bound is super-quadratic in it, and "quadratic" matches the observed growth (wASTRAL calls ASTRAL-III "roughly `O(k²n²)` in
practice"). The result that matters, linear growth for ASTRAL-Pro 2, holds.

### E2. Section 2, step (i): the score of a partial tree

"Add species one-by-one ... at a place maximizing the per-locus quartet score": the per-locus score
is defined for species trees on all the species. The Supplementary Material defines the score of a
tree on the species placed so far: "the number of shared quartet topologies between the placed tree
and equivalence classes of speciation-driven quartets in the gene trees" (default greedy tree
search, step 2). The formalization scores a tree on the species `C` placed so far by the equivalence
classes of SQs whose four species lie in `C`, with the tags and anchor LCAs of the whole gene tree
(`perLocusScoreOn`), which is that definition, and what wASTRAL's placement step does with the
weights of the quartets on the species placed. On all the species it is the per-locus score.

### E3. Section 2: nodes or bipartitions in the final step

Step (iv) constrains the output so that "each internal node of the output tree is in at least one
of the r greedy trees", while feature (ii)(b) says "perform DP using bipartitions from all previous
rounds". A constraint on bipartitions gives a larger search space. wASTRAL has the same two
wordings, and its "Dynamic Programming" section settles on tripartitions, as does the Supplementary
Material: "a set of tripartitions corresponding to the internal nodes of the greedy trees", and "an
optimal tree restricted to all internal nodes corresponding to some elements of the set of
tripartitions" (default DP tree search). The formalization constrains the nodes (Section 6).

### E4. Section 2, feature (iv): which nodes are tagged

"A-Pro2 randomly resolves polytomies; it tags resolved nodes as duplication and hence ignores
them." "Hence ignores them" holds only if every node of the resolution, the polytomy itself
included, is tagged as duplication; under a narrower reading of "resolved nodes" the per-locus
score depends on the random resolution.

- Only the nodes that the resolution creates tagged as duplication, the polytomy keeping a
  speciation tag: a polytomy with four leaves of four species `a, b, c, d` resolved as
  `((a,b),(c,d))` gives an SQ of topology `ab|cd`, and resolved as `((a,c),(b,d))` one of topology
  `ac|bd`.
- Only the polytomy tagged as duplication, the created nodes tagged by Definition 1's test: a
  polytomy with children `(a,b)`, `(c,d)` and a leaf `e`, all of distinct species, resolved as
  `(((a,b),(c,d)),e)` has a speciation at the new node `{a,b,c,d}` and an SQ of topology `ab|cd`;
  resolved as `(((a,b),e),(c,d))` it has none on these four copies.

With every node of the resolution tagged as duplication the score is the same for every resolution
(`section2_polytomy`); the formalization states this tagging (`resolveTags`), the reading under
which the paper's sentence holds. ASTER's implementation marks every node of a polytomy's random
resolution, the polytomy included, as duplication, with one exception: it roots the gene tree after
resolving it, and a root placed on an edge inside a resolved polytomy is a new node that it tags by
Definition 1's test. With such a root its score can still depend on the resolution: the unrooted
gene tree `(a,b,c,d)` on four species, resolved as `((a,b),(c,d))` and rooted on the central edge,
has a speciation at the root and the SQ `ab|cd`. The tagging also discards the quartets that the
polytomy resolves, such as two leaves in one child and two in another, whose topology the
multifurcating tree does determine (Section 11).

### E5. Supplementary Material, Algorithm S1: the counter counts some classes twice

Algorithm S1 keeps "a global counter `Q` [that] updates `w_pro(A|B|C)` with the current species
tree tripartition `A|B|C`, where `w_pro` is defined in Lemma 4 of Zhang et al. (2020)". At a
speciation node `w` with children `(u, v)`, line 7 adds, for each rotation `(X, Y, Z)` of
`(A, B, C)`, the terms `C(u_X, 2) v_Y v_Z + C(v_X, 2) u_Y u_Z` for the balanced quartets anchored
at `w`: two species of one color below one child and one species of each other color below the
other. Lemma 2 of ASTRAL-Pro counts such a quartet at one tripartition only, the one that puts
together the pair below the left child (the term `Σ_{j<k} C(I_1i, 2) I_2j I_2k` of its formula (3)),
so that the sum of `w_pro` over the tripartitions of a species tree counts each class once
(Lemma 4). With both terms, `Q` is not `w_pro`. On the gene tree `((a,b),(c,d))` with only
speciations, the tripartition `{c,d}|{a}|{b}` gets `Q = 1` where `w_pro` is `0`, and over the two
tripartitions of the species tree `ab|cd` the counters sum to `2` where `w_pro` sums to `1`
(`supplement_countersPrinted`). Summed over the tripartitions of a species tree, `Q` counts a class
twice when two of its species are below each child of its anchor LCA and once otherwise, so it
would make the objective depend on how the gene trees are rooted, even for single-copy gene trees. ASTER's code computes the
counters with the second term commented out (`src/multitree.hpp`, `Tripartition::Partition::normal`,
at commits 6f98799 and ddc3dc6 of `chaoszhang/ASTER`). Without it the counters compute `w_pro` on
every gene tree whose speciation nodes have children with disjoint species sets, which ASTRAL-Pro's
tagging gives, and recoloring one species, as `UpdateCounters` and `RecursiveUpdate` do, keeps
them equal to their values for the new coloring (`supplement_counters`). The formalization proves
both versions. The error is in the printed algorithm: the code at these commits computes `w_pro`.

### E6. Supplementary Material: which branches the interchanges examine

Step 4 of the default greedy search: "perform NNI moves to improve the A-Pro objective score and
stop when no improvement is possible or reaching `m = O(√n)` successful NNI moves. We examine NNIs
of all previously unexplored branches in post-order and stop once we find a NNI move that improves
the A-Pro objective score". "Previously unexplored branches" is not defined. If a branch examined
without success before a move is skipped after it, the search can stop at a tree that has an
improving interchange, around a branch whose neighborhood the move changed, against "stop when no
improvement is possible". The formalization reads the search as first improvement over a scan of
all the branches of the current tree (`IsNNIScan`, `firstImproving`), the reading under which it
stops at a local optimum or after `m` moves (`section2_nni`); the order of the scan is a parameter.

### E7. The dynamic number of rounds: two stopping rules

The main text, feature (ii)(c): "repeat step (b) until no improvement to the optimal score is
obtained or step (b) has been repeated five times". The Supplementary Material, step 3 of the
overall algorithm: "repeat step 2 until the updated tree does not change compared to the previous
tree or step 2 is repeated 5 times". When the score improves the tree changes, but the tree can
change while the score does not (a tie), so the second rule runs at least as many rounds as the first
([`dynamicRepeats_le_dynamicRepeatsTree`](../../AstralPro2/Search/Algorithm.lean#L258)). Both give `8` to `24` rounds, with "repeated five times" read
as at most five runs (Section 6). The formalization states both
(`section2_dynamic` for the main text, `section2_dynamicTree` and `supplement_overall` for the
Supplementary Material).

### E8. Typos

- References: "Hill,M. et al. (2020) ... arXiv, 2007, 6697" is arXiv:2007.06697, published as Hill,
  Legried, Roch, Ann. Appl. Probab. 32(6) (2022) 4681-4705.
- Section 1: "with the promise of greatly expand" for "greatly expanding"; "Among the methods for
  multi-copy gene tree inference" for species tree inference.
- The memory of ASTRAL-Pro on 500 species and 1000 genes is "80 GB" in Section 1 and "84 GB" in
  Section 2.
- Supplementary Material: Algorithm S1's caption calls the procedure that recolors the leaves of
  species `i` "RecursiveUpdate(i, Y, X, G)", which is `UpdateCounters(i, G, Y, X)` (line 13),
  `RecursiveUpdate` being the procedure of line 1; "the same DEP algorithm as A-Pro" for DP;
  "Randomly selecting" for "randomly select"; "add all the unplaced taxon" for taxa; "with an
  additional r round" for rounds; "each others", "overal", "optimziation".

## 4. Missing hypotheses

None. Feature (iv) needs a reading of "resolved nodes" rather than a hypothesis (E4): every node of
the resolution is tagged as duplication, which `resolveTags` states (a node is a speciation only if
it is a node of the gene tree with two children there).

## 5. Redundant hypotheses

The paper states no hypotheses beyond its definitions. In the formalization, the count of
[`perLocusScore_singleCopy`](../../AstralPro2/Score/SingleCopy.lean#L35) holds for any gene tree with one copy per species and only speciations,
not only binary ones; the form with ASTRAL's quartet score needs the gene tree to be a hierarchy.

## 6. How the formalization reads the paper

- Species form a finite type. Rooted trees are given by their clusters and unrooted trees by the
  sides of their splits, as in lean4-phylogenetics. A gene family tree has the gene copies
  `Fin m`, the paper's `{1, …, m_G}`, with the species of each copy and a tag on each node
  (ASTRAL-Pro's notation). Gene trees are binary, as ASTRAL-Pro's notations require ("we are
  given a set of binary gene trees"), except in feature (iv) and in the single-copy claim, which
  holds for any hierarchy.
- The anchors of a quartet are the nodes of the gene tree at the degree-three nodes of `G↾Q`, whose
  clusters are the traces `U ∩ Q` with two or three elements; the topology of `Q` is read from a
  trace with two elements (`cherries`).
- The search is stated for any real quartet weights, and the per-locus score enters through the
  weights `plWeight`, the number of equivalence classes of each topology.
- A placement puts the new species above a node of the rooted tree, the root included. There are
  `2c - 1` such placements on a tree with `c` species, for `2c - 3` edges of the unrooted tree; the
  three placements around the root give the same unrooted tree.
- The final dynamic program roots every tree at the pendant edge of a taxon `x₀`, so that its nodes
  other than the root are the internal nodes of the unrooted tree; its constraint is on the
  unrooted internal nodes ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1138)) and does not depend on `x₀`. wASTRAL's
  Algorithm S2, read literally, adds to the search space the tripartitions of every placement of the
  last species of a round, a larger space; the formalization follows ASTRAL-Pro 2's wording.
- The random choices are parameters: the orders of the rounds, the backbone's species and orders,
  and the order of all the species in a two-step round (`RoundChoices`). So is the budget `b` of
  interchanges, `O(√n)` in the paper, and the order in which the interchanges are examined, which the
  Supplementary Material takes along the branches in post order: a scan lists the trees one
  interchange away from each tree (`IsNNIScan`), and each move is the first of them that scores
  higher (`firstImproving`), the Supplementary Material's "successful move". The scan depends on the
  tree alone (E6).
- The dynamic number of rounds is computed from the outputs with the first `r` greedy trees, for
  either stopping rule (E7). "Step (b) has been repeated five times", and the Supplementary
  Material's "step 2 is repeated 5 times", are read as at most five runs of that step, so 8 to 24
  rounds; read as five repetitions after a first run, they would allow 28. wASTRAL's default of 16
  to 32 rounds, from 12, supports the first reading.
- The two-step greedy search (Supplementary Material) is read in the representation of the
  placements: a branch of a rooted tree is the edge above one of its nodes, the root included; a
  taxon is placed on the wrong branch when its place relative to the backbone in its partition tree,
  the restriction of that tree to the taxon and the backbone, differs from its placement in step 2,
  and the wrongly placed taxa are removed once the partition tree is complete, as "to get a fully
  resolved partition tree and remove taxa" says (ASTER's code drops each one as soon as it is
  placed); the three placements around the root of the backbone are one edge of the unrooted
  backbone, so the taxa on that edge may fall into up to three partitions, and a taxon on that edge
  in its partition tree but around the root at another place counts as wrongly placed, and is placed
  again in step 7; `m` is the number of the backbone's species, which
  is also its number of rounds ("setting `r = m`") and the budget of interchanges of steps 6 and 8;
  each partition is placed in the order that a random order of all the species induces on it, as
  are the unplaced taxa of step 7. The backbone and the interchanges of step 6 are on part of the
  species, so they are run on trees over the subtype of those species, scored by the quartets on
  them, and the tree after step 6 is rooted at one of its species for the placements of step 7.
- Algorithm S1's gene family trees are ordered rooted binary trees ([`GTree`](../../palomar/AstralPro2/Challenge.lean#L205)), the left child `u`
  of a node giving the set `M₁` of ASTRAL-Pro's Lemma 2, and their speciation nodes have children
  with disjoint species sets, as ASTRAL-Pro's tagging gives. A coloring gives each species placed
  so far one of the three colors and leaves the others uncolored. The counters are given by the
  recursions of lines 7 to 9 and 20, a duplication node counting each species below it once, as the
  loop of lines 14 to 17 maintains; the updates of `UpdateCounters` and `RecursiveUpdate` are
  modelled as the recomputation, from the leaves up, of the counters of the nodes whose subtree
  contains the recolored species (`recolor`), the nodes that those procedures visit. `w_pro` is
  Lemma 4's sum for one gene tree, with `M₃` defined through lowest common ancestors as in Lemma 2
  (`GTree.m3`), and it is lean4-astral-pro's [`AstralPro.wPro`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/12cbf2f1ac41e90ddb3d22775022aca09451e869/AstralPro/Score/Defs.lean#L239) ([`External.Zhang2020.wpro_eq_wPro`](../../AstralPro2/External/Zhang2020/Results.lean#L666)).
  Lemma 4's statement that `w_pro` summed over the tripartitions of a species tree is
  its per-locus score is ASTRAL-Pro's, and is not used: no statement links the counters on [`GTree`](../../palomar/AstralPro2/Challenge.lean#L205)
  to the weights `plWeight` of the other claims.
- Running time is measured by the tripartitions whose weights a run reads.
- Rooting and tagging gene trees (ASTRAL-Pro's Algorithm 1, which ASTER applies after resolving
  polytomies) is not modelled: the polytomy result takes the rooted gene tree and its tags as given,
  with every node of a resolution tagged as duplication, a root inside it included (E4).

## 7. Departures from the paper's proofs

Neither the paper nor its Supplementary Material gives proofs. The paper is a two-page note that
states the algorithm and its features; the Supplementary Material details the algorithm and asserts,
with no argument, that the partition trees of the two-step search "trivially define a unique
super-tree". Every proof in the formalization is its own, with no argument of the paper to follow or
to depart from: the super-tree exists by grafting the partition trees onto the backbone one at a
time, and it is unique because the restrictions to the partition trees determine each of its
clusters ([`existsUnique_supertree`](../../AstralPro2/Search/Supertree.lean#L613)); the counters compute `w_pro` by an induction on the gene tree
in which a set `M` of species outside the tree plays the part of `M₃` at its root: Lemma 4's sum is
then the global counter plus `Σ_X w*_X |M ∩ X|`, the classes anchored in the tree whose fourth
species is in `M` ([`wproAux_eq_totalQ`](../../AstralPro2/Score/Counters.lean#L219)). The placement and final steps rest on the
results of wASTRAL that the paper adopts, proved in lean4-phylo-astral (Section 2).

## 8. What each result depends on

Generated by [`scripts/Audit.lean`](../../scripts/Audit.lean):

| Result | Lean | Results of prior work used (proved in `External/` or in lean4-phylo-astral) |
| --- | --- | --- |
| Section 1, extends the quartet score | `section1_extends` | none |
| Section 1, the objective is computed exactly | [`section1_exact`](../../AstralPro2/Section1.lean#L63) | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152) |
| Section 1, linear in the number of genes | `section1_linear` | [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) |
| Section 2 (i), placement | `section2_place` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) |
| Section 2 (ii), interchanges | `section2_nni` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152) |
| Section 2 (iii), (iv), the final tree | `section2_dp` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |
| Section 2 (i), (iv), greedy trees built in any way | `section2_final` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |
| Feature (ii), the dynamic number of rounds | `section2_dynamic` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |
| Supplementary Material, the rule of the overall algorithm for the rounds | `section2_dynamicTree` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |
| Feature (iii), backbones | `section2_backbone` | [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) |
| Feature (iv), polytomies | `section2_polytomy` | none |
| Supplementary Material, Algorithm S1, corrected | `supplement_counters` | none |
| Supplementary Material, Algorithm S1 as printed | `supplement_countersPrinted` | none |
| Supplementary Material, the super-tree | `supplement_supertree` | [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) |
| Supplementary Material, the two-step greedy search | `supplement_twoStep` | [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |
| Supplementary Material, the overall algorithm | `supplement_overall` | [`External.Zhang2020.proposition1`](../../AstralPro2/External/Zhang2020/Results.lean#L152), [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349), [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) |

Every declaration of the library, and of the repositories it requires, depends only on Lean's
standard axioms; the audit reads their modules too. The statements on the two-step search use Theorem 3 and
the correctness of the final dynamic program also at the subtype of a backbone's species
(Section 2). The route check has no route to compare, since neither the
paper nor its Supplementary Material proves its claims; the table above matches the
results that [`docs/AstralPro2/paper_routes.tsv`](paper_routes.tsv) records for each claim.

## 9. Not formalized

- The empirical results: accuracy, running times, memory, speedups, the tests of Section 2 and the
  analyses of the yeast and plant data.
- The implementation features: installation without dependencies (feature (i)) and parallel
  efficiency (feature (v)).
- The empirical content of the Supplementary Material: Figures S1 and S2 and the data sets S25 and
  S100.
- The running time of the two-step search and of the counters: the cost of one recoloring, and the
  number of recolorings that a placement makes, are not modelled (Section 11). wASTRAL's guarantees
  for its divide-and-conquer variant (its Algorithm S3 and Theorems 5 and 6) concern its own search
  and are formalized in lean4-wastral.
- ASTRAL-Pro's running time, the "quadratic" half of E1: a claim about another method.
- Background on ASTRAL-Pro: the description of its search space (sampling single-copy trees and
  completing them), of its aims (to avoid counting quartets driven only by duplications and to avoid
  counting twice those that differ only by duplications), and the remark that it failed on
  non-binary input trees; and the remark that ASTRAL's completion of gene trees is not optimal with
  many missing taxa (Mai and Mirarab 2022).

## 10. The paper in the literature

Searched on 2026-12-05: the paper and the works it cites; the citations of the paper in OpenAlex,
Semantic Scholar and Crossref (with their update records), Europe PMC, bioRxiv, arXiv and a general
web search; the GitHub repositories `chaoszhang/ASTER` and `chaoszhang/A-Pro2_data`. Most works that
cite the paper run ASTRAL-Pro 2 on data; they are left out, and the works below are those on its
method, its objective or its competitors in theory. The paper has no erratum: the publisher's page
links none and Crossref records no update.

### Before the paper

- **ASTRAL** (Mirarab et al., Bioinformatics 2014,
  [doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462)): the quartet
  score, its dynamic program over a set of bipartitions, and its consistency under the multispecies
  coalescent; **ASTRAL-III** (Zhang et al., BMC Bioinformatics 2018,
  [doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y)) bounds the search space
  and the running time polynomially. Lafond and Scornavacca (Theor. Comput. Sci. 2019,
  [doi:10.1016/j.tcs.2018.10.005](https://doi.org/10.1016/j.tcs.2018.10.005)) prove the problem
  NP-hard and the constrained algorithm a 2-approximation for its minimization form when every input
  bipartition is in the search space, which ASTRAL-Pro 2's search space, built from greedy trees,
  does not guarantee.
- **ASTRAL-Pro** (Zhang et al., Mol. Biol. Evol. 2020,
  [doi:10.1093/molbev/msaa139](https://doi.org/10.1093/molbev/msaa139), with a corrigendum, Mol. Biol.
  Evol. 38 (2021) 4655, [doi:10.1093/molbev/msab232](https://doi.org/10.1093/molbev/msab232), which
  restates Definition 1 as formalized here and corrects the supplementary proof of Proposition 1):
  the per-locus quartet score, the dynamic program that solves its problem exactly over all
  bipartitions, and the consistency of that problem under the duplication and loss model of
  Arvestad et al. (J. ACM 2009) for correctly rooted and tagged gene trees. It left open consistency
  with imperfect tagging, under the DLCoal model of Rasmussen and Kellis (Genome Res. 2012), and
  multifurcating input.
- **wASTRAL** (Zhang, Mirarab, Mol. Biol. Evol. 2022,
  [doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215); bioRxiv preprint February
  2022, which the paper cites): the placement-based search that ASTRAL-Pro 2 adopts, for weighted
  quartet scores of single-copy gene trees, with its optimal placement (Theorem 3), the correctness
  of the search when every quartet's true topology is strictly heaviest (Theorem 4), its running
  times (Proposition 4, Theorem 5) and its divide-and-conquer variant (Theorem 6). It has no NNI
  step, starts the dynamic heuristic from 12 rounds and switches to divide and conquer at
  `n ≥ 200`, where ASTRAL-Pro 2 starts from 4 and switches at `n ≥ 100`. Its placement builds on the
  quartet placement algorithm of Mai and Mirarab (Bioinformatics 2022,
  [doi:10.1093/bioinformatics/btab875](https://doi.org/10.1093/bioinformatics/btab875)) and the
  recoloring technique of Brodal et al. (SODA 2013).
- **Theory of the neighboring objectives**, for one copy sampled per species or for all copies
  (ASTRAL-multi): Legried, Molloy, Warnow and Roch (J. Comput. Biol. 2021,
  [doi:10.1089/cmb.2020.0424](https://doi.org/10.1089/cmb.2020.0424)) prove ASTRAL-multi consistent
  under duplication and loss; Markin and Eulenstein (Bioinformatics 2021,
  [doi:10.1093/bioinformatics/btab414](https://doi.org/10.1093/bioinformatics/btab414)) and Hill,
  Legried and Roch (Ann. Appl. Probab. 2022,
  [doi:10.1214/22-AAP1799](https://doi.org/10.1214/22-AAP1799), the paper's "Hill et al. 2020")
  prove these methods consistent under DLCoal: Markin and Eulenstein both of them, and Hill, Legried
  and Roch ASTRAL-one, with a sample complexity, and the identifiability of the species tree. None
  of them concerns the per-locus score.
- **Other methods for multi-copy gene trees.** DISCO (Willson et al., Syst. Biol. 2022, online
  August 2021, [doi:10.1093/sysbio/syab070](https://doi.org/10.1093/sysbio/syab070)), cited by the
  paper, decomposes gene family trees into single-copy trees with ASTRAL-Pro's rooting and tagging
  and proves ASTRAL-DISCO consistent under duplication and loss given correct tagging. SpeciesRax
  (Morel et al., Mol. Biol. Evol. 2022, online January 2022,
  [doi:10.1093/molbev/msab365](https://doi.org/10.1093/molbev/msab365)) infers species trees by
  maximum likelihood under duplication, transfer and loss.

### Concurrent work

No work on ASTRAL-Pro 2's question appeared independently within about a year of it; the
competitors of the time are listed under "Before the paper".

### Since the paper

- **ASTER** (Zhang, Nielsen, Mirarab, Mol. Biol. Evol. 2025,
  [doi:10.1093/molbev/msaf172](https://doi.org/10.1093/molbev/msaf172)) describes the search that
  ASTRAL-Pro has used since ASTRAL-Pro 2 (placement, interchanges, a dynamic program over the
  tripartitions of the initial trees, divide and conquer), introduces ASTRAL-Pro 3 with
  branch lengths from CASTLES-Pro (Tabatabaee et al., Genome Biol. Evol. 2025,
  [doi:10.1093/gbe/evaf200](https://doi.org/10.1093/gbe/evaf200)), and states that no scalable
  algorithm yet weights quartets by gene tree uncertainty for multi-copy gene trees.
- **Correct tagging and consistency under DLCoal.** Parsons, Liu, Dua, Markin and Molloy (bioRxiv
  preprint, 2026, [doi:10.64898/2026.01.20.700722](https://doi.org/10.64898/2026.01.20.700722))
  define correct tagging under DLCoal, conjecture that the per-locus objective is consistent under it,
  and show that the usual exchangeability argument fails for the variant of the score that counts
  SQs without grouping them into classes. Its first version's title also named the consistency of
  ASTRAL-Pro; the second drops it.
  wQFM-DISCO (Hakim, Ratul, Bayzid, Bioinformatics Advances 2024,
  [doi:10.1093/bioadv/vbae189](https://doi.org/10.1093/bioadv/vbae189)) claims ASTRAL-DISCO
  consistent under DLCoal for correctly tagged trees.
- **Empirical comparisons** (claims, not theorems): DupLoss-2 (Parsons, Bansal, Syst. Biol. 2026,
  [doi:10.1093/sysbio/syaf073](https://doi.org/10.1093/sysbio/syaf073)) reports ASTRAL-Pro slightly
  more accurate than ASTRAL-Pro 2 on its benchmark, where the paper found no significant difference;
  AleRax (Morel et al., Bioinformatics 2024,
  [doi:10.1093/bioinformatics/btae162](https://doi.org/10.1093/bioinformatics/btae162)) and Weiner et
  al. (Peer Community Journal 2025,
  [doi:10.24072/pcjournal.579](https://doi.org/10.24072/pcjournal.579)) report ASTRAL-Pro 2 less
  accurate than methods that model duplication, transfer and loss (AleRax, SpeciesRax, PhyloGTP),
  AleRax attributing its advantage to gene tree uncertainty; the preprint wQFM-GDL (Rafi et al.,
  bioRxiv 2025, [doi:10.1101/2025.04.04.647228](https://doi.org/10.1101/2025.04.04.647228)) claims a
  lower error than ASTRAL-Pro 3 on large data, which it attributes to the constrained search space.

No later work proves, for the per-locus score, consistency under DLCoal or with imperfect tagging,
a sample complexity, an approximation guarantee or the correctness of the placement search; none
corrects the paper.

### Formalizations

None of ASTRAL-Pro, ASTRAL-Pro 2, wASTRAL or the per-locus score was found outside this collection.
In the collection,
[formal-phylogenetics/lean4-astral](https://github.com/formal-phylogenetics/lean4-astral)
formalizes ASTRAL (2014), including the NP-hardness of its problem, which ASTRAL-Pro's NP-hardness
argument reduces to; [formal-phylogenetics/lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro) and
[formal-phylogenetics/lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral) formalize ASTRAL-Pro and wASTRAL. This repository
requires lean4-astral-pro for the result it uses from ASTRAL-Pro, and the library
[formal-phylogenetics/lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral), which holds the results of wASTRAL that it
uses, Theorem 3 and the final dynamic program (Section 2).

## 11. What's next

### Open directions

- **A running time.** The counters of Algorithm S1 compute the weights of all the tripartitions of
  a placement together, by recoloring species, and the formalization proves what they compute
  (`supplement_counters`). A cost model of the recoloring, which recomputes the nodes above the
  leaves of one species, `O(k H)` nodes for `k` gene family trees of height `H`, together with the
  number of recolorings of a placement (wASTRAL's Proposition 7), would give a running time, as
  wASTRAL's Proposition 4 does for its weights; `section1_linear` bounds only the number of weights
  read.
- **Consistency of the search.** wASTRAL's Theorem 4 shows that its greedy search with the final
  step returns the true species tree whenever every quartet of species has its true topology
  strictly heaviest. Under the gene duplication and loss model with correctly rooted and tagged gene
  trees, ASTRAL-Pro's Proposition 3 says that every SQ has the topology of the species tree, so the
  per-locus weights give the wrong topologies weight `0` and meet that condition as soon as every
  quartet of species has an SQ in some gene tree. Each gene family has a positive probability of no
  duplication or loss, and then all its quartets are SQs, so with many gene trees this holds with
  probability tending to `1`. wASTRAL's proof of Theorem 4 uses only the additivity of the weights
  and the optimality of the placement, which for the per-locus weights also needs ASTRAL-Pro 2's
  counters to be correct, as they are without the extra term of line 7 (E5). The interchanges of step (ii) keep the true tree, the unique maximizer, and
  the divide-and-conquer variant needs an analogue of wASTRAL's Theorem 6. ASTRAL-Pro 2's search,
  not only the exact problem, would then be statistically consistent under that model. No source
  found states it, the Supplementary Material included. Under DLCoal the same
  route needs, for every quartet of species, a strict inequality between the expected numbers of
  classes of its three topologies, which is stronger than the consistency of the objective; Parsons
  et al. state such an inequality only for the variant of the score without classes, and leave it
  open.
- **Polytomies that keep their information.** Feature (iv) discards every quartet anchored at a
  polytomy, including those whose topology the multifurcating gene tree determines (E4). A
  per-locus score for multifurcating gene trees that counts them is the question ASTRAL-Pro left
  open (extending it to multifurcating trees so that low-support branches can be contracted).

### Simpler proofs

The paper has no proofs to simplify.
