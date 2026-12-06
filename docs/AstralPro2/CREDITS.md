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
  program are lean4-wastral's; this repository states them as hypotheses and will require those
  repositories once published.
- Review: no person has reviewed the formalization. Independent agents, other than the writers,
  checked the statements against the paper before the proofs, and the audit report's findings,
  readings and account of the literature against the sources.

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

The figures leave out the time that the other sessions of the ASTRAL family spent on coordination,
and the exploration of follow-up work after the report.
