# Real-rootedness of a descent polynomial of restricted lattice words

### A proof of Shankar's Conjecture 9.1

*Mathematical research manuscript · 8 December 2026 · CloudNya*

**[Read the complete paper in your browser](paper/README.md)** · [LaTeX source](paper/main.tex) · **[Read the paper (PDF)](paper/paper.pdf)** · [Manuscript build evidence](records/attributed-manuscript/) · [Original verification evidence](records/standalone-verification/)

## Abstract

We give an elementary proof of Conjecture 9.1 in [Umesh Shankar's preprint on pattern avoidance in canon permutations](https://arxiv.org/abs/2608.30002v2). A binomial coefficient formula for the descent distribution is obtained by a reflection argument. A differential identity with an auxiliary polynomial, whose zeros are controlled by Rolle's theorem, then proves real-rootedness. For $k\geq3$ the zeros are simple and negative. Only three nontrivial small cases require direct rational evaluations; no computer-assisted root counting is needed. The original conjecture, coefficient formula, and simple negative root count are formalized in Lean 4.

## Main result

Let $\mathcal W_k$ be the set of regular three-letter lattice words containing $k$ copies of each letter and avoiding 231. By Shankar's characterization, every 1 precedes every 3. Put

$$
B_k(x)=\sum_{w\in\mathcal W_k}x^{\operatorname{des}(w)}.
$$

**Theorem.** For every $k\geq1$, $B_k$ has only real zeros. For $k\geq3$, it has degree $k$ and $k$ distinct negative zeros.

**Coefficient formula.** With out-of-range binomial coefficients interpreted as zero,

$$
[x^d]B_k(x)=\binom{2k-2}{d}\binom{k}{d}-2\binom{2k-2}{d-1}\binom{k}{d+1}+\binom{2k-2}{d-2}\binom{k}{d+2}.
$$

The manuscript credits Shankar's conjecture, characterization and previous unrefined enumeration (Theorem 6.2). The new argument addresses the descent-refined formula and real-rootedness. Priority remains provisional.

## Research contributions and verification

CloudNya is the sole named author and archive creator, and has confirmed reading the manuscript and accepting responsibility for the research record. OpenAI ChatGPT developed the proof, designed and executed the verification strategy, and prepared the manuscript, formalization and computational diagnostics. CloudNya confirms a separate-context blind review by Google Gemini without access to the preceding ChatGPT research conversation. This AI review is distinct from the documented Lean verification and does not constitute independent human peer review. See the [full contribution statement](AI-DISCLOSURE.md).

## Formal verification and supplementary materials

The extended audit [passed on the integrated main revision](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893180993) `300448d`, with all eleven final axiom reports and optional diagnostics checked. See the [final integrated verification record](records/2026-12-08-final-integrated-verification.md). It additionally verifies relative-order avoidance, splitting over the reals, and strict interlacing for k >= 6. The optional finite native-computation diagnostic is isolated in `ShankarDiagnostics` and is not a proof dependency.

The [standalone verification run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47880274807) passed all 12 Lean module jobs and the manuscript/diagnostics job. The literal-paper theorem and strengthened conclusions depend only on the standard axioms. The finite diagnostics do not substitute for the proof.

| Material | Location |
|---|---|
| Complete analytic proof | [Paper](paper/README.md) |
| Lean formalization | [lean/](lean/) |
| Exact finite diagnostics | [tools/](tools/) |
| Reproduction instructions | [REPRODUCE.md](REPRODUCE.md) |
| Formal statement audit | [Verification record](records/2026-12-08-statement-audit.md) |
| Source provenance and transfer | [HANDOFF.md](HANDOFF.md) |
| Independent review and priority | [REVIEW.md](REVIEW.md), [PRIORITY_AUDIT.md](PRIORITY_AUDIT.md) |
| Research contributions and blind review | [AI-DISCLOSURE.md](AI-DISCLOSURE.md) |
| Current evidence | [STATUS.md](STATUS.md) |

The review manuscript remains the primary presentation. The executable Lean and Python supplement can be archived as research software alongside the full manuscript. [Archive preparation](archive/README.md) and the [Zenodo metadata draft](.zenodo.json) are separate from the mathematical paper. No DOI, formal submission, author endorsement, or first-proof determination is claimed. The AI-assisted research nature is disclosed; the sole named author and archive creator is CloudNya, who has confirmed reading the manuscript and accepting responsibility for the research record and public attribution. See the [contribution disclosure](AI-DISCLOSURE.md). The research package is available under [Apache-2.0](LICENSE), to the extent of the rights held or authorized by CloudNya; see [NOTICE](NOTICE). Zenodo deposit eligibility and acceptance are not asserted.

This project was transferred from the [original source revision in CloudNyaa/MATH](https://github.com/CloudNyaa/MATH/tree/6817d29ad87a68e9e4b3b37446a4491068d6d949/math.CO/shankar-real-rootedness). Historical source links may require access to the internal research repository; the standalone paper, source files, proof and independent CI evidence remain available here. The original scientific inventory and the reviewed source revisions are recorded in ARTIFACTS.json. The review remediation isolates finite native computation and exports additional theorem interfaces without changing the manuscript's mathematical argument. The checked PDF is permanently tracked in this repository; its SHA-256 and attributed-manuscript build logs are preserved alongside the historical verification records.
