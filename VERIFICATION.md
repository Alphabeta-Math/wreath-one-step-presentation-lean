# Verification report

The one-step wreath-algebra proof has completed native Lean workflow Steps 2–4. All 24 supporting definitions and theorems compiled; every axiom audit is contained in `{propext, Classical.choice, Quot.sound}`. The continuing coordinator verified the complete proof graph. All 24 modules also passed a combined import check.

The result gives the exact kernel over arbitrary nonzero commutative coefficient rings, the cubic presentation precisely when multiplication by |H| is injective, left and right coefficient-module bases, powers, integral and field specializations, the trivial-group boundary, and the diagram interpretation.

- [Exact compiler/source/artifact receipts](evidence/final-step4-verification.json)
- [Final proof graph](proof-graph.json)
- [Statement-review index](TRANSLATION_REVIEW.md): 72 matching accept decisions for the 24 initial statements.
- [Combined import check](evidence/aggregate-import-check.json)
- [English proof PDF](english/wreath-one-step-presentation.pdf) and [LaTeX](english/wreath-one-step-presentation.tex).

The initial statements each received three independent GPT-6.1 Sol/high reviews. The owner later changed the workflow default to **two** translation reviewers; the historical three-review evidence is preserved. The driver change is local workflow commit `9dae34a3dc`; its TypeScript typecheck and regression suite passed. The generated-provenance wording was corrected separately in `b021f496f0` and checked again.

The saved native state deliberately has `deferCloseout: true`: Step 5 repository closeout has not run. Its `complete: false` is therefore distinct from the completed and verified Step 4 proof graph. This report asserts the actual individual compilation/axiom checks and combined import check, rather than an additional Lake rebuild. A clean checkout can fetch the pinned dependencies and run `lake exe cache get`, then `lake -j1 build`; rebuild the English PDF with `bash scripts/build-english.sh`.

The published mathematical sections are byte-for-byte unchanged from the reviewed English source at commit `a8b0f80b5ff6f2b396350995639dec4b47042dcb`. The verification-status paragraph, precise versioned citation, and independently reviewed abstract changed; the [editorial diff](evidence/english-final-editorial-diff.patch) and [current hashes](sources/english-current-sha256.json) retain that comparison. Ian Xiao’s authorship, Codex disclosure and responsibility statement remain in the article.

## Source and prior-art comparison

Im–Oguz, [arXiv:2106.07776v2, §4.3, p.17](https://arxiv.org/pdf/2106.07776v2#page=17), poses the one-step generator-relation and power question. Existing complex wreath-product Jucys–Murphy results overlap the complex specialization. This project focuses on the arbitrary-coefficient-ring kernel and sharp regularity criterion. The inspected sources, precise overlap and reading limits are retained in [the source report](sources/prior-art-and-kernel.md).

The version-bound source corrections used in interpreting that question are:

1. **Printed spanning set (§4.3, p.17).** Under the printed complex-linear interpretation, the right-branch group together with z does not span the generated algebra. For H=C2={1,a}, z=t+(a,a)t and z²=2(1+(a,a)); the latter has even support outside the right-branch span. Use the actual generated-subalgebra definition later on the same page.
2. **Printed tensor factorization (same page).** For H=C2, first-branch conjugation has four even singleton orbits and two odd orbits, so the induction endomorphism space has dimension six. The actual generated D also has dimension six: 1, β(a), z, zβ(a), z² and z²β(a) are independent and span those orbit sums. The source’s printed complex tensor product with Z(C[C2]), of dimension two, would have dimension twelve. The current proof uses the generated algebra without that factorization.
3. **Restriction-bimodule index (§4, p.13).** With the source’s n(k)m notation for C[A_k], the printed restriction bimodule is indexed n−1(n−1)n. It should be {}_{A_{n−1}}C[A_n]_{A_n}. The printed smaller group algebra is not closed under regular right multiplication by A_n; already restriction of the regular C[A1]-module to A0 has dimension two, whereas the printed C[A0] has dimension one. The [source-reading record](evidence/source-reading-notes.json) retains the precise transcription and correction.

The same reading record preserves a dismissed concern about implicit conjugation transport in the source’s generic Mackey formula (9): no mathematical defect is asserted merely from the omitted notation, and that formula is not a logical supplier here. The current proof uses explicitly typed conjugation embeddings in the pinned owner library.

The cited repository version of Ian Xiao’s paper numbers the orbit-basis theorem Proposition 3.3 (p.10); its revised paper numbers the same assertion Proposition 3.7 (p.16). The final bibliography links the exact repository paper used for the proposition number.
