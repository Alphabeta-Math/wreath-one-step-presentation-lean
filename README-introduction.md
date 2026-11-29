By **Ian Xiao (Alphabeta-Math)**. Native Lean workflow Steps 2–4 for the one-step generator algebra explicitly discussed in Im–Oğuz, arXiv:2106.07776v2, §4.3 p.17. This is a different question from the completed mixed-Hom vector-space result.

The main target is an exact coefficient-ring kernel and regularity criterion for the cubic presentation. The complex spectral identity overlaps with established wreath-product Jucys–Murphy theory; it is not presented as a new spectral theorem. All 24 planned statements passed three independent GPT-6.1 Sol/high translation reviews; the [review index](TRANSLATION_REVIEW.md) links the 72 matching accept decisions.

[English proof (LaTeX)](english/wreath-one-step-presentation.tex) · [PDF](english/wreath-one-step-presentation.pdf) · [Prior-art boundary and source corrections](sources/prior-art-and-kernel.md)

Codex is used for ideation and Lean formalization. The work uses machinery that I developed in [*Bimodule String Diagrams and the Generalized Mackey Decomposition*](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean). I take full responsibility for the correctness of the proofs and their formalization.

Status: native Steps 2–4 are complete. All 24 supporting Lean items compiled and passed their axiom checks; the continuing coordinator verified the final proof graph, and all modules import together. [Verification report](VERIFICATION.md) · [Exact receipts](evidence/final-step4-verification.json). Step 5 repository closeout remains deferred in the saved native state.
