# Current status — Shankar real-rootedness

Updated 2026-12-08. **Complete Lean proof of the original conjecture and its main manuscript strengthening.** See [current audit](records/2026-12-08-statement-audit.md), [earlier successful original proof](records/2026-12-07-lean-original-conjecture.md), and [artifact inventory](ARTIFACTS.json).

## Mathematical result

Target: Umesh Shankar, [arXiv:2608.30002v2](https://arxiv.org/html/2608.30002v2), Conjecture 9.1 and Eq. (6.9). For every positive integer k the descent polynomial of regular three-letter lattice words avoiding 231 has only real roots. For k>=3 it has degree k and exactly k distinct negative roots. The exact binomial coefficient formula and degree for k>=2 are also formally established. The proof derives the coefficients from the word definition rather than assuming the formula.

## Evidence dimensions

| Dimension | State |
|---|---|
| Statement correspondence | Original v2 definitions and theorem statements re-read; literal pattern equivalence proved by ShankarAudit.paperValid_iff_sourceValid |
| Mathematical argument | Analytic manuscript revised to acknowledge Shankar's earlier unrefined enumeration and ballot reflection; no independent human referee |
| Finite checks | Earlier enumeration/DP/Sturm diagnostics passed. New direct multiset enumeration and literal pattern tests passed for k=1..5, including exact rational signs |
| Lean | [Original run 26](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) and [standalone run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47880274807) passed all 12 module checks. Final original and literal-paper theorems, coefficient formula, exact degree and distinct negative roots depend only on propext, Classical.choice and Quot.sound |
| Priority | Provisional; no earlier matching proof identified, but competing full texts unavailable. See [priority audit](PRIORITY_AUDIT.md) |
| Separate-context AI review | CloudNya confirms a completed blind review by Google Gemini without access to the preceding ChatGPT research conversation; [summary of review findings](records/2026-12-08-gemini-pre-release-review.md) supplied; exact reviewed revision and original local logs not supplied | 
| Independent human review | Pending; no original-author confirmation or independent kernel replay claimed |
| Manuscript | Revised source compiled successfully in the standalone repository; [attributed PDF](paper/paper.pdf) and [permanent build logs](records/attributed-manuscript/). The preceding three-party manuscript was visually inspected on all five pages. The integrated manuscript was rebuilt successfully from revision `300448d`; its five-page PDF, English-text and attribution checks and actual repository SHA-256 match passed. The final rebuild has not received a new page-by-page visual inspection. [Browser-readable paper](paper/README.md) added; mathematical content unchanged |
| Public release | Independent public repository; revised Lean files and manuscript recorded in ARTIFACTS.json; diagnostic isolated, mathematical proof scope retained and strengthened audit interfaces verified. Prepared v1.0.0 for release; verify the actual GitHub publication and Zenodo record separately. No project DOI, formal submission or acceptance recorded |
| Attribution / licence | CloudNya (public research name); Apache-2.0 approved; see LICENSE and NOTICE. Deposit eligibility and acceptance are not asserted |

## Next actions

1. Obtain competing full texts and seek critical mathematical review, including from the original conjecture's author.
2. The maintainer approved Apache-2.0 and release of the package; see LICENSE and NOTICE for the scope of the grant. The exact manuscript PDF and build evidence are tracked.
3. Verify Zenodo deposit processing and the version DOI under its applicable policies. See [separate software archive preparation](archive/README.md). No release or DOI is implied by this update.

The strict-interlacing theorem for k >= 6 is exported as `ShankarAudit.paper_strict_interlacing`. Relative-order avoidance and real splitting are also exported. All eleven audited declarations passed in [the final integrated main replay](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893180993), including the full Lean build, source inventory, proof-module isolation and separate finite diagnostics. See the [final verification record](records/2026-12-08-final-integrated-verification.md). Earlier CI attempts are preserved in [CI history](records/2026-12-07-ci-history.md) and the original theorem replay record, not as current pending proof obligations. See [review questions](REVIEW.md) and [reproduction commands](REPRODUCE.md).
