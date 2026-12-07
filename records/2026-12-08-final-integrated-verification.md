# Final integrated verification — 8 December 2026

## Merge and preservation

[Pull request #1](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/pull/1) merged the verified review branch into main without force-pushing or replacing main's tree. Pre-merge main: `88da816f6016d17ad43afd9aa08d0495c758f9d1`; merge commit: `300448def2e0fd066ca794e5b5368883a0aa3249`. A file-by-file comparison confirmed that all ten main-only files (including the prior PDF, six build records, contribution disclosure, review record and release checklist) were unchanged by the merge. The previous PDF blob `0e190b61073c7273f0a044dd1fc206cd1dc8e1f7` remains in history. The two additional module-header edits were documentation only. The optional further auxiliary-root Nodup conjunct was not added; the existing interlacing theorem was retained.

## Verified integrated scientific source

- [Extended main-branch audit](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893180993): passed, including 21/21 inventoried source files, proof-module isolation, full Lean build, audit declarations, optional finite diagnostic and Python exact diagnostics. Source revision: `300448def2e0fd066ca794e5b5368883a0aa3249`.
- [Independent module matrix](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893181127): all twelve Lean module jobs passed. At recording, 12/13 jobs had passed; Build review manuscript and run exact finite diagnostics: in_progress. The manuscript build and finite diagnostics were independently successful in the dedicated workflows above and below.
- Pinned environment: Lean 4.19.0, Mathlib v4.19.0.

Actual final audit output (from job 146888609761):

~~~text
'ShankarAudit.paperValid_iff_sourceValid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paperPolynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_simple_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.pattern231_iff_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.avoids231_iff_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.realRooted_iff_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_strict_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The optional `ShankarDiagnostics` module separately passed its finite check; `Shankar.smallTables` depends on `Lean.ofReduceBool` in addition to the standard axioms. No main proof module imports this diagnostic. The distinction between finite native computation and the general theorem is maintained.

## Rebuilt manuscript

[Manuscript build](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893181130): successful two-pass LaTeX compilation, English-text audit and CloudNya attribution check. The final PDF was generated from `300448def2e0fd066ca794e5b5368883a0aa3249` and committed at `f1c57448bedbace4140beb4ea05e2e92ad9b4443`. The PDF has five A4 pages, 220299 bytes, and its repository bytes were independently checked against the build checksum:

~~~text
92aa47e84756d30da8869cc1f4282052a35c4a2bb5de488fc5692b4c9ef4e776  paper.pdf
~~~

The manuscript and its online rendering now list the five additional audit interfaces and describe diagnostic isolation. The final rebuild was checked for successful compilation, page count, attribution and checksum, not a new visual page-by-page inspection.

## Release boundary

The five Gemini review recommendations and the four integration follow-up items are addressed at the verified source revision. The supplementary AI review remains a maintainer-supplied review, not human peer review. Historical priority, licence selection, deposit eligibility and actual DOI issuance are distinct outstanding matters. No release or DOI has been created by this integration.
