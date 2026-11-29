# Source-scoped one-step submission

`Statement.lean` formalizes the Complex one-step question in Im–Oguz, arXiv:2106.07776v2, §4.3, p.17, with a separate n=0 quadratic boundary. Exactly one intended `sorry` is the statement placeholder. It compiled on Lean4.33.1 / Mathlib0df444a360eaa60ab8c11dca51a86af692955474.

`NativeProof.lean` has identical definitions and complete main type, with the placeholder replaced by existing native proofs. It compiled on Lean4.36.0-rc2 / Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9 and audits to propext, Classical.choice, Quot.sound only. The logs are retained here. The native proof has not been exported to the site's older pin; a statement PR is not a site-accepted proof PR.

[Two independent endpoint reviews](../docs/reviews/abstract-20261130) accepted the exact statement and both article abstracts. The broad catalogue entry also asks for the full category, so the draft requests catalogue scope review/splitting before merge. It does not claim to close that full entry or earn accepted-proof credit. The arbitrary-coefficient-ring kernel/regularity theorem in the English and native development is an extension beyond the Complex source-scoped statement.

The Complex specialization overlaps classical wreath-product Jucys–Murphy theory. See [prior art and exact kernel](../sources/prior-art-and-kernel.md) and the reviewer reports for original-source reading limits and confirmed source corrections.
