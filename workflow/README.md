# Native Lean workflow configuration

The unmodified driver in `../workflow-engines/tools/lean-workflow/` owns the
Steps 2–4 transitions, dependency gates, translations, three independent
endpoint reviews, proof compilation and allowed-axiom checks.

The owner explicitly selected GPT-6.1 Sol at high reasoning effort for all
three independent Step-3 reviewers. The project-local `codex-router.py`, used
through the driver's supported `CODEX_BIN` setting, selects that model for
endpoint-review requests. Other roles retain the driver's GPT-6.2 Sol/high
configuration. Every invocation retains 500,000-token automatic compaction.
The wrapper passes through the actual command and output and bounds executing
workers to five. It does not supply answers or change gate decisions.
Model invocation metadata is recorded locally in `.lake/agent-models.jsonl`.

Two proof teams are configured, sharing a global five-agent execution cap. `deferCloseout: true` keeps Step 5 separate from
the owner's requested Steps 2–4. No completed Step 4 or accepted endpoint is
asserted merely by initializing the repository.

The Lake manifest pins the owner's machinery and compatible Mathlib. Local
ignored package links reuse the exact existing checked sources and cached
artifacts; a clean checkout can fetch the same public dependencies normally.
