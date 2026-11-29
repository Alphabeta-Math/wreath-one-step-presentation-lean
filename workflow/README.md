# Native Lean workflow configuration

The canonical driver in `../workflow-engines/tools/lean-workflow/` owns the
Steps 2–4 transitions, dependency gates, translation reviews, proof compilation
and allowed-axiom checks. This run completed those steps for all 24 planned
items, including final verification of the proof graph.

The initial Step 3 round used three independent GPT-6.1 Sol/high reviewers per
statement. The owner subsequently changed the workflow default to **two**
independent translation reviewers (workflow commit `9dae34a3dc`). The completed
three-review evidence and original run inputs remain preserved; see
[the review index](../TRANSLATION_REVIEW.md).

The project-local `codex-router.py`, selected through `CODEX_BIN`, chooses
GPT-6.1 Sol/high for endpoint-review requests. Other roles use GPT-6.2 Sol/high.
Every invocation retains 500,000-token automatic compaction. Commands and
outputs pass through the wrapper, which bounds executing workers to five.
Model invocation metadata is recorded locally in `.lake/agent-models.jsonl`;
the completed translation-round snapshot is published under `evidence/`.

The run finished with four proof teams, a global five-agent execution cap and
one compilation slot. The initial two-team setting was increased as checked
suppliers made independent work ready. `deferCloseout: true` leaves native
Step 5 separate from the requested Steps 2–4, so the saved state's `complete`
flag remains false while its proof graph is verified.

The Lake manifest pins the owner's machinery and compatible Mathlib. Local
ignored package links reuse the exact existing sources and checked artifacts;
a clean checkout can fetch the same public dependencies. The combined-import
check used the cached artifacts and the shared compiler slot, with no upstream
rebuild. See [the verification report](../VERIFICATION.md) for exact receipts.
