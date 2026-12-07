# Research contributions and verification statement

## Research responsibilities

**CloudNya — Research direction, authorship and accountability.** CloudNya initiated and directed the research project, provided the research environment, organized the verification and blind-review process, read the manuscript, and confirmed responsibility for the research record and its public attribution. CloudNya is the sole named author and archive creator.

**OpenAI ChatGPT — Proof development, verification design and execution.** ChatGPT developed the mathematical argument, designed the verification strategy, prepared the manuscript, implemented the Lean 4 formalization and exact computational diagnostics, and carried out the verification and internal consistency checks. The formal verification was executed on GitHub Actions; the [statement audit](records/2026-12-08-statement-audit.md) and [standalone verification run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47880274807) document the actual checks.

**Google Gemini — Context-independent blind review.** CloudNya confirms that Gemini completed a blind review in a separate context without access to the preceding ChatGPT research conversation. This review constitutes an additional AI-assisted assessment distinct from the proof-development context. The maintainer supplied a [summary of the review findings](records/2026-12-08-gemini-pre-release-review.md), in which Gemini reported no mathematical error or formalization gap and a local Windows reproduction. The full transcript, exact reviewed revision and independent local execution logs have not been supplied. The reported reproduction has not been independently verified here, and the AI review is not human peer review.

## Prior work and scope

Umesh Shankar posed Conjecture 9.1, identified the avoidance class and established the unrefined counting result using ballot decomposition and reflection. These contributions are explicitly credited in the manuscript, including Theorem 6.2. The present research concerns the descent-refined coefficient formula, all-k real-rootedness argument and their formal verification.

Neither ChatGPT nor Gemini is listed as an author or archive creator. The research process is not represented as an independently human-derived proof. Formal verification, context-independent AI review and independent human expert review are distinct forms of assessment. The first has documented machine-checking evidence; the second is confirmed by CloudNya; independent human expert review and historical priority remain open. The approved licence is Apache-2.0; see LICENSE and NOTICE for scope and prior-work attribution. No journal acceptance, formal submission, or DOI registration is claimed.
