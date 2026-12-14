# ASTRAL-Pro 2 (Zhang, Mirarab 2022), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral-pro2/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral-pro2/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang and Siavash Mirarab (2022), "ASTRAL-Pro 2:
ultrafast species tree reconstruction from multi-copy gene family trees", Bioinformatics 38(21),
4949-4950, [doi:10.1093/bioinformatics/btac620](https://doi.org/10.1093/bioinformatics/btac620).
ASTRAL-Pro 2 estimates a species tree from gene family trees, in which a species may have several
gene copies, by maximizing ASTRAL-Pro's per-locus quartet score with the placement-based search of
wASTRAL: species are placed one by one at their best place, nearest-neighbor interchanges improve
each greedy tree, and a dynamic program over the internal nodes of the greedy trees gives the
output.

Every mathematical claim of the paper and of its Supplementary Material is formalized and proved;
one algorithm of the Supplementary Material, as printed, computes another quantity than it claims,
and its corrected form, which the authors' code implements, is proved (E5). The formalization is
**conditional**: results of ASTRAL-Pro and wASTRAL, the methods that ASTRAL-Pro 2 builds on, are
named hypotheses of the statements that use them, never axioms. They are Proposition 1 of ASTRAL-Pro (Zhang et al. 2020:
equivalent speciation-driven quartets have one topology), and Theorem 3 of wASTRAL (Zhang, Mirarab
2022: the placement step is optimal) with the correctness of its final dynamic program. Each belongs
to the formalization of its own paper, lean4-astral-pro or lean4-wastral, both in progress; this
repository will require them once they prove these results and are published. Neither the paper
nor its Supplementary Material gives proofs; the proofs here are the formalization's own. The paper
belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Section 1: the per-locus score extends ASTRAL's quartet score | Proved |
| Section 1: ASTRAL-Pro computes its objective exactly | Proved, given Proposition 1 of ASTRAL-Pro |
| Section 1: running time linear in the number of genes | Proved, as a bound on the weights a run reads; ASTRAL-Pro's "quadratic" growth is not a precise claim (E1) |
| Section 2 (i): each species placed where it maximizes the per-locus score | Proved, given Proposition 1 and wASTRAL's Theorem 3 |
| Section 2 (ii): nearest-neighbor interchanges improve the score | Proved, given Proposition 1, for the Supplementary Material's first-improvement moves |
| Section 2 (iii), (iv): the final tree is optimal among the trees whose nodes are nodes of the greedy trees | Proved, given Proposition 1 and wASTRAL's results; also for greedy trees built in any way |
| Section 2, feature (ii): the dynamic number of rounds | Proved, with the same hypotheses, for the main text's rule and the Supplementary Material's (E7) |
| Section 2, feature (iii): placing taxa onto a backbone | Proved, given wASTRAL's Theorem 3 |
| Section 2, feature (iv): polytomies resolved at random and tagged as duplications are ignored | Proved, with every node of the resolution, the polytomy included, tagged as duplication (E4) |
| Supplementary Material, Algorithm S1: the counters compute ASTRAL-Pro's weights | Proved for line 7 without its last term, as in ASTER's code; false as printed (E5) |
| Supplementary Material: the two-step greedy search for `n ≥ 100`; its partition trees define a unique super-tree | Proved, given wASTRAL's results, also for the trees on a backbone's species |
| Supplementary Material: the overall algorithm | Proved, given Proposition 1 and wASTRAL's results |
| Section 2 and Supplementary Material: experiments, implementation | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/AstralPro2/Challenge.lean`](palomar/AstralPro2/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 1 ✓ | `section1_extends` | On a gene tree with one copy per species and only speciations, the per-locus score of a tree is the number of quartet trees that both display: ASTRAL's quartet score. |
| Section 1 | [`section1_exact`](AstralPro2/Section1.lean#L62) | ASTRAL's dynamic program with the per-locus weights returns a tree of largest per-locus score among the binary trees with bipartitions in its search space. |
| Section 1 ✓ | `section1_linear` | A run reads the weights of at most `1000 r (b + 2) n⁴` tripartitions, whatever the gene trees; its output depends on the weights only through them; each weight is a sum over the gene trees. |
| Section 2 (i) ✓ | `section2_place` | The placement step returns a placement of largest per-locus score on the species placed so far. |
| Section 2 (ii) ✓ | `section2_nni` | At most `b` interchanges, each the first in the scan of the neighbors that has a larger per-locus score, ending on a binary tree, and at a local optimum if they stop early. |
| Section 2 (iv) ✓ | `section2_dp` | The output is a binary tree each of whose internal nodes is one of a greedy tree, of largest per-locus score among such trees, hence at least each greedy tree's. |
| Section 2 (i), (iv) ✓ | `section2_final` | The same for greedy trees built in any way. |
| Feature (ii) ✓ | `section2_dynamic` | For any binary greedy trees, the heuristic settles on 8 to 24 rounds, never scores below fewer rounds or a greedy tree it uses, and stops early only when four more rounds did not improve the score. |
| Supplementary Material ✓ | `section2_dynamicTree` | The same with the Supplementary Material's rule: it stops early only when four more rounds did not change the tree, and never before the rule on the score. |
| Feature (iii) ✓ | `section2_backbone` | Placing species onto a backbone tree keeps the backbone, and reads at most `4 n²` weights per species added. |
| Feature (iv) ✓ | `section2_polytomy` | Every binary resolution of a gene tree with polytomies, tagged as ASTRAL-Pro 2 does, has the same per-locus score. |
| Algorithm S1 ✓ | `supplement_counters` | Without the last term of line 7, the counters give ASTRAL-Pro's `w_pro` for every coloring, and recoloring a species keeps them up to date. |
| Algorithm S1 ✓ | `supplement_countersPrinted` | As printed, the global counter is `w_pro` plus that term, and differs from `w_pro` on `((a,b),(c,d))`. |
| Two-step search, step 5 ✓ | `supplement_supertree` | The partition trees define exactly one super-tree. |
| Two-step search ✓ | `supplement_twoStep` | A two-step greedy tree is a binary tree on all the species. |
| Overall algorithm ✓ | `supplement_overall` | With default greedy trees below 100 species and two-step ones above, the output is a binary tree of largest per-locus score among those whose internal nodes are nodes of the greedy trees, after 8 to 24 rounds. |

## Findings

The paper is a two-page Applications Note with no proofs, and its claims hold. Its Supplementary
Material has one error, in an algorithm whose code is correct. The audit
([`docs/AstralPro2/REPORT.md`](docs/AstralPro2/REPORT.md)) records it, with imprecise claims, gaps
and typos:

| | Finding |
| --- | --- |
| E1 | "From quadratic to linear": the linear growth of ASTRAL-Pro 2 is proved; ASTRAL-Pro's proven bound is super-quadratic in the number of genes, and "quadratic" describes the observed growth. |
| E2 | The main text does not define the score of a tree on the species placed so far; the Supplementary Material does: the classes of SQs on those species, with the tags of the whole gene tree. |
| E3 | The final step constrains the internal nodes of the output in step (iv) and in the Supplementary Material, and bipartitions in feature (ii). |
| E4 | Polytomies are ignored only if every node of the resolution, the polytomy itself included, is tagged as duplication; under narrower readings of "resolved nodes" the score depends on the random resolution. ASTER does so except at a root that its rooting step places inside a resolved polytomy. |
| E5 | Algorithm S1, line 7, counts the quartet classes whose species are split two and two at their anchor at a second tripartition, so its counter is not ASTRAL-Pro's `w_pro`, as its caption says: on `((a,b),(c,d))` it gives 1 where `w_pro` is 0. ASTER's code omits that term, and without it the claim holds. |
| E6 | The interchanges examine "all previously unexplored branches", which is not defined; under one reading they can stop while an interchange still improves the score. |
| E7 | The main text adds rounds until the score does not improve, the Supplementary Material until the tree does not change; both give 8 to 24 rounds, reading "repeated five times" as at most five runs. |
| E8 | Typos: a reference's arXiv number, slips of wording, a memory figure given as 80 GB and 84 GB, and in the Supplementary Material a procedure's name. |

## Layout

| Path | Content |
| --- | --- |
| [`AstralPro2/External/Zhang2020/`](AstralPro2/External/Zhang2020) | ASTRAL-Pro's definitions (tagged gene family trees, speciation-driven quartets, the anchor LCA, the per-locus score) and the statement of its Proposition 1 |
| [`AstralPro2/External/ZhangMirarab2022/`](AstralPro2/External/ZhangMirarab2022) | wASTRAL's search (the dynamic program over allowed nodes, placements, the final step) and the statements of its Theorem 3 and of the correctness of its final dynamic program |
| [`AstralPro2/Score/`](AstralPro2/Score) | The per-locus score as a weighted quartet score, on single-copy trees, and under polytomy resolution; the counters of Algorithm S1 |
| [`AstralPro2/Search/`](AstralPro2/Search) | The greedy rounds and backbones, nearest-neighbor interchanges, the algorithm and the dynamic number of rounds, the tripartitions a run reads, trees on part of the species, the super-tree, the two-step greedy search and the overall algorithm |
| [`AstralPro2/Section1.lean`](AstralPro2/Section1.lean), [`AstralPro2/Section2.lean`](AstralPro2/Section2.lean), [`AstralPro2/Supplement.lean`](AstralPro2/Supplement.lean) | The claims of the paper and of its Supplementary Material |
| [`AstralPro2/Defs.lean`](AstralPro2/Defs.lean), [`AstralPro2/Bridge.lean`](AstralPro2/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/AstralPro2/`](palomar/AstralPro2) | The Challenge, the Solution, [`comparator.json`](palomar/AstralPro2/comparator.json) and [`formalization.yaml`](palomar/AstralPro2/formalization.yaml) |
| [`docs/AstralPro2/`](docs/AstralPro2) | The audit ([`REPORT.md`](docs/AstralPro2/REPORT.md)), how the formalization was made ([`CREDITS.md`](docs/AstralPro2/CREDITS.md)), and the routes of the claims |

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AstralPro2/comparator.json
```

The toolchain is Lean `v4.37.0-rc1` with Mathlib `v4.37.0-rc1`; the repository requires
lean4-phylogenetics and lean4-phylo-species-tree at the commits that [`lake-manifest.json`](lake-manifest.json) pins.

## Credits

Formalization by The-Anh Vu-Le, with AI agents (Claude Code, Claude Opus 5.5) following the
formalize-math-paper skill; [`docs/AstralPro2/CREDITS.md`](docs/AstralPro2/CREDITS.md) says how it was made. License:
Apache-2.0.
