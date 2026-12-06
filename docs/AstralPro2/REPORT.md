# Audit of the paper and the formalization

Paper: Chao Zhang, Siavash Mirarab, *ASTRAL-Pro 2: ultrafast species tree reconstruction from
multi-copy gene family trees*, Bioinformatics 38(21) (2022), 4949-4950,
[doi:10.1093/bioinformatics/btac620](https://doi.org/10.1093/bioinformatics/btac620), an
Applications Note. The audit was made against the published text; the paper has no arXiv or bioRxiv
version and no TeX source. Its Supplementary Material, which details the algorithm, was not
available to the audit (Section 9). Labels such as `sec2:dp` are assigned by the formalization,
since the paper numbers no result.

Status of the formalization:

- Every mathematical claim of the paper's two sections is stated and proved: the per-locus quartet
  score as ASTRAL's quartet score on single-copy gene trees, the exactness of ASTRAL-Pro's
  objective, the work linear in the number of genes, the placement step, the nearest-neighbor
  interchanges, the final step over the greedy trees (also for greedy trees built in any way, which
  covers the divide-and-conquer variant), the dynamic number of rounds, backbones and polytomies.
- The formalization is conditional. Three results of earlier papers of the ASTRAL family are named
  hypotheses of the statements whose proofs use them: Proposition 1 of ASTRAL-Pro (Zhang et al.
  2020), and Theorem 3 and the correctness of the final dynamic program of wASTRAL (Zhang, Mirarab
  2022). Each belongs to the formalization of its own paper, which proves it; when that repository
  is published, this one requires it and the hypothesis goes (Section 2). The polytomy, single-copy,
  NNI and backbone-restriction results assume nothing.
- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the assumed results that each claim uses
  (Section 8).
- The Challenge, [`palomar/AstralPro2/Challenge.lean`](../../palomar/AstralPro2/Challenge.lean), states nine theorems in Mathlib's
  vocabulary; the Solution proves them from the library through [`AstralPro2.Bridge`](../../AstralPro2/Bridge.lean), and
  Comparator accepts it, with the NanoDa and Lean kernels.
- No statement of the paper had to change. The paper gives no proofs, so there is no argument to
  follow or to depart from: every proof is the formalization's own (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | none |
| Imprecise or inconsistent claims | E1: "from quadratic to linear": ASTRAL-Pro's running time is not quadratic in the number of genes in the worst case; only the linear growth of ASTRAL-Pro 2 is a precise claim, and it is proved. E3: step (iv) constrains the internal nodes of the output, feature (ii) speaks of bipartitions. |
| Gaps | E2: the score of a tree on the species placed so far is not defined. E4: "it tags resolved nodes as duplication and hence ignores them" holds only if the polytomy itself is tagged as duplication too, as ASTER's code does. |
| Missing hypotheses | E4 (above), stated in the formalization. |
| Redundant hypotheses | none in the paper; the formalization's single-copy count holds for any gene tree (Section 5). |
| Typos | E5: a reference's arXiv number. |
| Use of cited results | ASTRAL-Pro's per-locus score and wASTRAL's search: used correctly; adopting wASTRAL's search for the per-locus score needs that score to be a weighted quartet score, which the paper leaves implicit and which holds by ASTRAL-Pro's Proposition 1 (Section 2). |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

None: every cited result that the claims use is assumed (below). [`AstralPro2/External/`](../../AstralPro2/External) holds the
definitions of the two sources in their own terms and the statements of the assumed results.

### Assumed

| Result | Where the paper uses it | Source | Hypothesis in the formalization | Why it is still assumed |
| --- | --- | --- | --- | --- |
| Proposition 1: equivalent SQs have the same topology, mapped to species | Throughout: it makes the per-locus score a sum over quartet trees, which the placement and the dynamic programs optimize | Zhang et al. 2020, Materials and Methods | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132) | It is ASTRAL-Pro's result, which lean4-astral-pro formalizes and proves; this repository will require it once published (the collection's rule for papers of one family formalized at the same time). |
| Theorem 3: the placement step returns a placement of largest score | Section 2, step (i): "add species one-by-one ... at a place maximizing the per-locus quartet score" | Zhang, Mirarab 2022 (wASTRAL), Theorem 3 and Supplementary Algorithm S1 | [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132) | wASTRAL's result, which lean4-wastral formalizes for any quartet weights. |
| The final dynamic program computes an optimal tree restricted to the tripartitions of the greedy trees | Section 2, step (iv) | Zhang, Mirarab 2022 (wASTRAL), "Dynamic Programming" and Supplementary Algorithm S2 | [`External.ZhangMirarab2022.DynamicProgram`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L161) | wASTRAL's result, which lean4-wastral formalizes. |

Each hypothesis was checked against its source. [`Proposition1`](../../palomar/AstralPro2/Challenge.lean#L285) states that the cherries of two
equivalent SQs give the same split of their four species, the unrooted form of "Ω(G↾Q₁) and
Ω(G↾Q₂) are isomorphic", and all the per-locus score needs. [`Theorem3`](../../palomar/AstralPro2/Challenge.lean#L410) states, besides the
optimality of the source, that the output is one of the placements, which the source's Algorithm S1
returns ("edge of S onto which i is added to get O"). [`DynamicProgram`](../../palomar/AstralPro2/Challenge.lean#L435) follows ASTRAL-Pro 2's
wording of the constraint (Section 6). The three are true: an independent review of the statements
checked an argument for each, so the conditional theorems are not vacuous.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| ASTRAL's dynamic program over bipartitions solves the problem restricted to them | Section 1, "the objective function is computed exactly" | [`Phylogenetics.astralTree_isAstralOptimal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L1125) (lean4-phylogenetics) |
| Each quartet tree displayed by a binary tree is anchored at exactly two of its nodes | the dynamic programs | [`Phylogenetics.two_mul_quartetSupport_unroot`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L487) (lean4-phylogenetics) |
| A nearest-neighbor interchange of a binary tree is a binary tree | step (ii) | [`IsBinaryTree.nniMove`](../../AstralPro2/Search/NNI.lean#L265) |
| Placing a species on a binary tree gives a binary tree | step (i) | [`AstralPro2.IsBinaryClusterTree.place`](../../AstralPro2/Search/Greedy.lean#L123) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| ASTRAL-Pro's per-locus quartet score (Zhang et al. 2020) | Sections 1 and 2 | Correct. |
| wASTRAL's placement-based search (Zhang, Mirarab 2022) | Section 2 | Correct. wASTRAL's search maximizes a weighted quartet score; the per-locus score is one (`perLocusScoreTotalOn_eq`, from Proposition 1), so the adoption is sound, though the paper does not say why. |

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
gene tree. The cost of one per-gene term, which ASTRAL-Pro 2 computes with counters along the gene
tree, is not modelled. The quadratic part is a claim about ASTRAL-Pro, whose running time ASTRAL-Pro
bounds by `O(D|X|^1.73)` (its Claim 3), where both the search space `X` and the number `D` of
distinct gene tree tripartitions grow with the number of genes: the bound is not quadratic in it,
and "quadratic" matches only the observed growth (wASTRAL calls ASTRAL-III "roughly `O(k²n²)` in
practice"). The result that matters, linear growth for ASTRAL-Pro 2, holds.

### E2. Section 2, step (i): the score of a partial tree

"Add species one-by-one ... at a place maximizing the per-locus quartet score": the per-locus score
is defined for species trees on all the species. The formalization scores a tree on the species `C`
placed so far by the equivalence classes of SQs whose four species lie in `C`, with the tags and
anchor LCAs of the whole gene tree (`perLocusScoreOn`), which is what wASTRAL's placement step does
with the weights of the quartets on the species placed, and what ASTRAL-Pro's handling of missing
data suggests. On all the species it is the per-locus score.

### E3. Section 2: nodes or bipartitions in the final step

Step (iv) constrains the output so that "each internal node of the output tree is in at least one
of the r greedy trees", while feature (ii)(b) says "perform DP using bipartitions from all previous
rounds". A constraint on bipartitions gives a larger search space. wASTRAL has the same two
wordings, and its "Dynamic Programming" section settles on tripartitions. The formalization
constrains the nodes (Section 6).

### E4. Section 2, feature (iv): which nodes are tagged

"A-Pro2 randomly resolves polytomies; it tags resolved nodes as duplication and hence ignores
them." If only the nodes that the resolution creates were tagged as duplication, and the polytomy
kept a speciation tag, the per-locus score would depend on the random resolution: a polytomy with
four leaves of four species `a, b, c, d` resolved as `((a,b),(c,d))` gives an SQ of topology
`ab|cd`, and resolved as `((a,c),(b,d))` one of topology `ac|bd`. ASTER's implementation of
ASTRAL-Pro 2 tags every node of the resolution, the polytomy itself included, as duplication. With
that tagging the score is the same for every resolution (`section2_polytomy`), which is what "hence
ignores them" requires; the formalization states this tagging (`resolveTags`). It also discards the
quartets that the polytomy resolves, such as two leaves in one child and two in another, whose
topology the multifurcating tree does determine (Section 11).

### E5. Typos

- References: "Hill,M. et al. (2020) ... arXiv, 2007, 6697" is arXiv:2007.06697, published as Hill,
  Legried, Roch, Ann. Appl. Probab. 32(6) (2022) 4681-4705.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Feature (iv) | the polytomy itself, not only the nodes created by the resolution, is tagged as duplication | E4 | `resolveTags` tags a node as speciation only if it is a node of the gene tree with two children there |

## 5. Redundant hypotheses

The paper states no hypotheses beyond its definitions. In the formalization, the count of
[`perLocusScore_singleCopy`](../../AstralPro2/Score/SingleCopy.lean#L35) holds for any gene tree with one copy per species and only speciations,
not only binary ones; the form with ASTRAL's quartet score needs the gene tree to be a hierarchy.

## 6. How the formalization reads the paper

- Species form a finite type. Rooted trees are given by their clusters and unrooted trees by the
  sides of their splits, as in lean4-phylogenetics. A gene family tree has the gene copies
  `Fin m`, the paper's `{1, …, m_G}`, with the species of each copy and a tag on each node
  (ASTRAL-Pro's notation). Gene trees are binary (Definition 1), as ASTRAL-Pro requires, except in
  feature (iv).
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
  unrooted internal nodes ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L784)) and does not depend on `x₀`. wASTRAL's
  Algorithm S2, read literally, adds to the search space the tripartitions of every placement of the
  last species of a round, a larger space; the formalization follows ASTRAL-Pro 2's wording.
- The random orders of the rounds are parameters, as is the budget `b` of interchanges, `O(√n)` in
  the paper. Each interchange moves to a best-scoring neighbor, which the paper leaves open.
- The dynamic number of rounds is computed from the function `v`, the optimal score with the first
  `r` orders.
- Running time is measured by the tripartitions whose weights a run reads.
- Rooting and tagging gene trees (ASTRAL-Pro's Algorithm 1, which ASTER applies after resolving
  polytomies) is not modelled: the polytomy result takes the rooted gene tree and its tags as given.

## 7. Departures from the paper's proofs

The paper gives no proofs: it is a two-page note that states the algorithm and its features and
refers to its Supplementary Material, which the audit could not read, for the details. Every proof
in the formalization is its own, with no argument of the paper to follow or to depart from. The
placement and final steps rest on the two results of wASTRAL that the paper adopts, assumed here
(Section 2).

## 8. What each result depends on

Generated by [`scripts/Audit.lean`](../../scripts/Audit.lean):

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Section 1, extends the quartet score | `section1_extends` | – |
| Section 1, the objective is computed exactly | [`section1_exact`](../../AstralPro2/Section1.lean#L62) | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132) |
| Section 1, linear in the number of genes | `section1_linear` | [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132) |
| Section 2 (i), placement | `section2_place` | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132), [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132) |
| Section 2 (ii), interchanges | `section2_nni` | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132) |
| Section 2 (iii), (iv), the final tree | `section2_dp` | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132), [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132), [`External.ZhangMirarab2022.DynamicProgram`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L161) |
| Section 2 (i), (iv), greedy trees built in any way | `section2_final` | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132), [`External.ZhangMirarab2022.DynamicProgram`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L161) |
| Feature (ii), the dynamic number of rounds | `section2_dynamic` | [`External.Zhang2020.Proposition1`](../../AstralPro2/External/Zhang2020/Defs.lean#L132), [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132), [`External.ZhangMirarab2022.DynamicProgram`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L161) |
| Feature (iii), backbones | `section2_backbone` | [`External.ZhangMirarab2022.Theorem3`](../../AstralPro2/External/ZhangMirarab2022/Defs.lean#L132) |
| Feature (iv), polytomies | `section2_polytomy` | – |

Every declaration of the library depends only on Lean's standard axioms. The route check has no
route to compare, since the paper states its claims without proofs; the table above matches the
results that [`docs/AstralPro2/paper_routes.tsv`](paper_routes.tsv) records for each claim.

## 9. Not formalized

- The empirical results: accuracy, running times, memory, speedups, the tests of Section 2 and the
  analyses of the yeast and plant data.
- The implementation features: installation without dependencies (feature (i)) and parallel
  efficiency (feature (v)).
- The divide-and-conquer strategy for `n ≥ 100`, beyond the final step over its greedy trees
  (`section2_final`): the paper states no property of it, and its guarantees are wASTRAL's (its
  Algorithm S3 and Theorems 5 and 6), formalized with wASTRAL.
- The counters with which ASTRAL-Pro 2 computes the weights of tripartitions, and so the cost of one
  per-gene weight: they are in the Supplementary Material, which the audit could not read.
- ASTRAL-Pro's running time, the "quadratic" half of E1: a claim about another method.
- The description of ASTRAL-Pro's search space (sampling single-copy trees and completing them),
  background to the paper's contribution.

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
  prove these methods consistent under DLCoal, the latter with a sample complexity. None of them
  concerns the per-locus score.

### Concurrent work

- **DISCO** (Willson et al., Syst. Biol. 2022, online August 2021,
  [doi:10.1093/sysbio/syab070](https://doi.org/10.1093/sysbio/syab070)) decomposes gene family trees
  into single-copy trees with ASTRAL-Pro's rooting and tagging, and proves ASTRAL-DISCO consistent
  under duplication and loss given correct tagging. It is cited by the paper.
- **SpeciesRax** (Morel et al., Mol. Biol. Evol. 2022,
  [doi:10.1093/molbev/msab365](https://doi.org/10.1093/molbev/msab365)): maximum-likelihood species
  trees under duplication, transfer and loss, an empirical competitor.

No concurrent work proves anything about ASTRAL-Pro 2's search.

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
  and show that the usual exchangeability argument fails for a variant of the score. Its first
  version's title announced the consistency of ASTRAL-Pro; its second presents it as a conjecture.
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
  accurate than likelihood methods when gene transfer is present; the preprint wQFM-GDL (Rafi et al.,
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
argument reduces to; the formalizations of ASTRAL-Pro and wASTRAL, which will prove the results this
one assumes, are in progress.

## 11. What's next

### Open directions

- **Unconditional statements.** Requiring the formalizations of ASTRAL-Pro and wASTRAL, once
  published, removes the three hypotheses: Proposition 1 from lean4-astral-pro, Theorem 3 and the
  final dynamic program from lean4-wastral.
- **The cost of one weight.** With ASTRAL-Pro 2's counters (its Supplementary Material) the bound of
  `section1_linear` would become a running time, `O(k H)` per species recolored for gene trees of
  height `H`, as wASTRAL's Proposition 4 gives for its weights.
- **Consistency of the search.** wASTRAL's Theorem 4 shows that its greedy search with the final
  step returns the true species tree whenever every quartet of species has its true topology
  strictly heaviest. Under the gene duplication and loss model with correctly rooted and tagged gene
  trees, ASTRAL-Pro's Proposition 3 says that every SQ has the topology of the species tree, so the
  per-locus weights would meet that condition once every quartet of species has an SQ: ASTRAL-Pro 2's
  search, not only the exact problem, would then be statistically consistent under that model. No
  source states it (Section 10). Under DLCoal the same route needs the consistency of the per-locus
  objective itself, which Parsons et al. conjecture.
- **Polytomies that keep their information.** Feature (iv) discards every quartet anchored at a
  polytomy, including those whose topology the multifurcating gene tree determines (E4). A
  per-locus score for multifurcating gene trees that counts them is the question ASTRAL-Pro left
  open (extending it to multifurcating trees so that low-support branches can be contracted).

### Simpler proofs

The paper has no proofs to simplify.
