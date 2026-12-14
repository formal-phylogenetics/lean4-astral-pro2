# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the ASTRAL family, with
  ASTRAL-Pro 2 formalized while other sessions formalized ASTRAL-II, ASTRAL-III, ASTRAL-multi and
  ASTRAL-Pro, and left the decisions to the agent.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension,
  Claude Agent SDK), in one session with sub-agents of the same model.
- Procedure: the formalize-math-paper skill, version 4.8.1
  ([vltanh/formalize-math-paper](https://github.com/vltanh/formalize-math-paper)), with the
  conventions of the collection of lean4-phylogenetics.
- Coordination: the sessions formalizing the ASTRAL family agreed on who proves which cited result.
  ASTRAL-Pro's Proposition 1 is lean4-astral-pro's, and wASTRAL's Theorem 3 and final dynamic
  program are lean4-wastral's; this repository requires those repositories and proves the
  statements from their theorems.
- Review: no person has reviewed the formalization. Independent agents, other than the writers,
  checked the statements against the paper before the proofs, the audit report's findings, readings
  and account of the literature against the sources, and the statements of the Supplementary
  Material's claims against it.

## First formalization (2026-12-05)

How it was made:

- The main session read the paper (the published PDF; the Supplementary Material could not be
  obtained), ASTRAL-Pro's definitions and wASTRAL's algorithm and supplement, and ASTER's code for
  the handling of polytomies; it wrote the inventory, the definitions and every statement with
  `sorry` proofs, and the Challenge with its shared definitions.
- Proofs, by sub-agents working on separate modules in parallel: the per-locus score as a weighted
  quartet score and on single-copy trees; the invariance under polytomy resolution; nearest-neighbor
  interchanges; the greedy rounds and backbones; the algorithm and the dynamic number of rounds; the
  bound on the weights a run reads and the congruence of the run; the bridge between the Challenge's
  definitions and the library's, with the Solution; and, after the review, the single-copy score as
  ASTRAL's quartet score. The main session assembled the paper's claims, integrated and built.
- An independent sub-agent checked every statement against the paper and its sources; its
  findings led to stating ASTRAL's quartet score in the single-copy claim, the cost of placing taxa
  onto a backbone, and the final step for greedy trees built in any way, to aligning the labels with
  lean4-astral-pro, and to documentation.
- Another sub-agent surveyed the literature, and another checked the audit report.
- Checks: `lake build` with no `sorry` outside the Challenge; [`scripts/Audit.lean`](../../scripts/Audit.lean) (every
  declaration on Lean's standard axioms); the route check; Comparator (NanoDa and Lean kernels).

Figures, from 2026-12-05 22:51:36 CST (UTC-6) to 2026-12-06 00:14:11 CST, the commit that completes
[`REPORT.md`](REPORT.md), from the session transcript:

- elapsed time: 1.37 hours;
- sub-agents: 12, at most 7 running at once, 2.0 hours of working time in all, 494 tool calls;
  tokens: 0.78 M output, 2.36 M input, 69 M cache reads;
- main session: 270 tool calls; tokens: 0.40 M output, 0.77 M input, 125 M cache reads;
- model calls: 731, all to `claude-opus-5-5` (252 by the main session, 479 by the sub-agents).

The figures leave out the time that the other sessions of the ASTRAL family spent on
coordination.

## Revision with the Supplementary Material (2026-12-06)

The maintainer provided the paper's Supplementary Material, which the first formalization could not
obtain.

How it was made:

- The main session read the Supplementary Material, compared its Algorithm S1 with Lemmas 2 and 4
  of ASTRAL-Pro and with ASTER's code, checked both versions of line 7 numerically on random gene
  trees, wrote the definitions and statements of the two-step greedy search and of the overall
  algorithm and the proofs of the two-step search, assembled the claims, and revised the documents.
- Sub-agents, in parallel: the interchanges as first-improvement moves and the rule on the tree for
  the number of rounds, through the cost model, the Challenge and the bridge; the existence and
  uniqueness of the super-tree; the counters of Algorithm S1, both versions of line 7 and the
  update of the counters; trees on part of the species as trees over a subtype; and the Challenge's
  definitions, the bridge and the Solution for the claims of the Supplementary Material.
- An independent sub-agent checked the new definitions and statements against the Supplementary
  Material, ASTRAL-Pro and ASTER's code, with its own computation of the counters; its findings led
  to stating, in the docstrings and the report, how the rooted reading of a branch and the removal
  of wrongly placed taxa act on the partitions, the reading of "repeated five times", and that the
  counters are not linked to the per-locus weights.
- Checks: `lake build` with no `sorry` outside the Challenge; [`scripts/Audit.lean`](../../scripts/Audit.lean); the route
  check; Comparator (NanoDa and Lean kernels); the metadata against its schema.

Figures, from 2026-12-06 07:32:44 CST to 08:27:00 CST, the commit that completes this revision,
from the session transcript:

- elapsed time: 0.9 hours;
- sub-agents: 6, at most 4 running at once, 1.32 hours of working time in all,
  315 tool calls; tokens: 0.57 M output, 1.44 M input, 48 M cache reads;
- main session: 141 tool calls; tokens: 0.25 M output, 0.45 M input, 50 M cache
  reads;
- model calls: 432, all to `claude-opus-5-5` (144 by the main session, 288 by the
  sub-agents).

## Requiring lean4-astral-pro and lean4-wastral (2026-12-13)

lean4-astral-pro and lean4-wastral were published with proofs of the three results that the
claims had taken as named hypotheses.

How it was made:

- The main session added the two requirements (lean4-astral-pro at c7814b0, lean4-wastral at
  f3f51d3, with what they require), checked that their modules and this repository's import
  together, wrote the statements of the three results as theorems, and revised the documents and
  the hub's catalog entry.
- Sub-agents, in parallel: the agreement of this repository's definitions of wASTRAL's search with
  lean4-wastral's, and Theorem 3 and the final dynamic program from its theorems; the gene trees of
  lean4-astral-pro built from those of this repository, the agreement of the tags, of the
  speciation-driven quartets and of the anchors, and Proposition 1 from its theorem; and the removal
  of the hypotheses from every statement, the Challenge's included, with the audit extended to the
  modules of the required repositories.
- Checks: as above.

Figures, from 2026-12-13 19:04:57 to 19:24:33 PST (UTC-8), the commit that completes this round,
from the session transcript:

- elapsed time: 0.33 hours;
- sub-agents: 3, at most 3 running at once, 0.31 hours of working time in all,
  122 tool calls; tokens: 0.12 M output, 0.50 M input, 22 M cache reads;
- main session: 50 tool calls; tokens: 0.05 M output, 0.64 M input, 31 M cache
  reads;
- model calls: 171, all to `claude-opus-5-5` (51 by the main session, 120 by the
  sub-agents).
