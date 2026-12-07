# Pre-release review — 8 December 2026

## Context-independent AI review

CloudNya supplied the following substantive findings from a separate-context review performed by Google Gemini. The reviewer reported finding no mathematical error or formalization gap, checked correspondence to the original arXiv v2 statement and the trust-axiom boundary, and reported a local Windows reproduction. This is a maintainer-supplied review summary; the full transcript, exact reviewed commit, local environment logs and the reviewer's IndependentAudit.lean file have not been supplied. It is not an independently verified human peer review.

The five recommendations were:

1. Move the finite native_decide table check into an optional diagnostic module, outside the main proof dependency tree.
2. Update historical module headers that still describe proof obligations as unfinished.
3. Export relative-order 231 avoidance and polynomial splitting over the reals directly in Lean.
4. Export strict interlacing for k >= 6 as a separate theorem.
5. Document the legacy Windows path-length limit when extracting Mathlib caches.

## Primary source and existing proof

The [arXiv abstract](https://arxiv.org/abs/2608.30002) and [v2 HTML](https://arxiv.org/html/2608.30002v2) were checked again. The cited version is dated September 1, 2026, and the arXiv DOI is [10.48550/arXiv.2608.30002](https://doi.org/10.48550/arXiv.2608.30002). Equation (6.9) and Conjecture 9.1 match the target; the original paper reports a finite test through k=25. Its own AI usage declaration is separate from this project's contribution disclosure.

The main-branch contribution-statement revision at `429af3994ba3e07f2bb6b4bff907e9a892fcf8f5` passed all 12 existing Lean module checks and the manuscript/diagnostics job (13/13) in [standalone CI](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47886871995). The [attributed manuscript build](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47886871918) completed successfully; the updated PDF was committed at `963f4c94de1250d3149d6e470e74b4a24781b024`.

## Remediation

All five recommendations have corresponding source or documentation changes on [the dedicated review branch](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/tree/review/gemini-pre-release). Its [first verification run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47889350813) passed the source-inventory and diagnostic-isolation check. The first run failed during elaboration of the newly exported interlacing statement because `Fin.snoc` lacked an explicit codomain; this failure did not affect the main branch. The interval codomain was corrected to `Fin (k+1) → ℝ` in the branch, and the source inventory was updated at `084b664a1cba38991180595bd66dde626311e6b3`. The [corrected replay](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47890045169) subsequently passed all checks. The actual axiom reports were inspected, and the revised sources were integrated by pull request #1 without reverting the main-only files. The [final integrated verification record](2026-12-08-final-integrated-verification.md) supersedes the earlier pending status and records the successful main replay, rebuilt PDF and checksum.

## Release boundary

Human peer review and historical priority remain unresolved. Zenodo software metadata is prepared but the applicable licence has not been chosen, and policy eligibility and actual deposit acceptance are not established. The deposit must not be represented as published before an actual DOI is issued. Zenodo may apply its default licence when a GitHub release lacks an explicit one; select the applicable licence deliberately before creating a release. See the [release checklist](../archive/RELEASE-CHECKLIST.md).
