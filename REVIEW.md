# Open review questions

For current project status see [STATUS.md](STATUS.md).

Status dated 2026-12-08: complete original-conjecture and strengthened-theorem formalization passed; a separate-context Gemini blind review is confirmed by CloudNya; independent human review and priority remain pending. The public repository is a research record, not an arXiv submission.

## Mathematical review

- [x] Context-independent AI review: CloudNya confirms a completed Google Gemini blind review in a separate context without access to the preceding ChatGPT research conversation. The [maintainer-supplied review summary](records/2026-12-08-gemini-pre-release-review.md) records Gemini's findings and reported reproduction. It does not establish independent human review or independently verify Gemini's local execution.

- [x] Candidate proof written with an explicit word definition.
- [x] Direct enumeration for k=1..6 and two independent dynamic programs for k=1..40 compared with the coefficient formula.
- [x] Exact rational Sturm checks and integer sign certificates for k=3..11.
- [x] Exact small-case rational evaluations for the revised proof (k=3,4,5).
- [x] Model-assisted source comparison: Theorem 3.4(iv), Eq. (6.9) and Conjecture 9.1 were rechecked against the accessible arXiv v2 HTML in the [workspace audit](records/2026-12-07-workspace-audit.md). Independent human confirmation remains pending.
- [x] Explicitly acknowledge Shankar's earlier unrefined enumeration and reflection method in Theorem 6.2 in the revised manuscript.
- [ ] Obtain independent human expert review of the reflection bijection (including r=k), coefficient extraction, Leibniz identity, differential elimination, Vieta bound and intermediate-value argument.
- [ ] Check for published, preprint and equivalent prior proofs. In particular, obtain the full text of [the 30 November 2026 related preprint](https://doi.org/10.20944/preprints202611.3101.v1); its overlap is not established.
- [ ] Seek critical review by the conjecture's author or another combinatorialist. No such review is represented as completed.
- [x] Complete Lean proof from the original word definition, with no unproved axiom or native computation dependency in the final theorem; [verification](records/2026-12-08-statement-audit.md).
- [x] Direct formal equivalence to literal 231 avoidance, exact coefficient formula, degree and distinct negative roots.
- [x] Separate exact finite literal-pattern audit and rational sign checks.
- [x] Earlier three-party manuscript PDF rendered and visually inspected on all five pages.
- [x] Integrated manuscript rebuilt successfully, with tracked bytes matching the recorded SHA-256; [build evidence](records/attributed-manuscript/).
- [x] Export relative-order avoidance, real splitting, and strict interlacing; isolate native computation; [extended branch replay](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47890045169).

## Reporting a finding

Use the [reviewer guide](https://github.com/CloudNyaa/MATH/blob/6817d29ad87a68e9e4b3b37446a4491068d6d949/REVIEWER_GUIDE.md) and [contribution guidance](https://github.com/CloudNyaa/MATH/blob/6817d29ad87a68e9e4b3b37446a4491068d6d949/CONTRIBUTING.md). Identify the exact source version, claim and proof step, and distinguish a counterexample or demonstrated gap from an unresolved question. Independent review may remain pending while the formally verified result is publicly available.

Contribution information is recorded separately in [AI-DISCLOSURE.md](AI-DISCLOSURE.md); the current evidence and publication state are in [STATUS.md](STATUS.md).
