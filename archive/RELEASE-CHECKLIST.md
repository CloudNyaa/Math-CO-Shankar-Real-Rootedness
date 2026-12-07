# Research software archive — proposed v1.0.0

This is a release-preparation checklist, not a published release or DOI.

## Scientific payload

- [x] Complete mathematical manuscript with abstract, theorem statements, proofs and bibliography.
- [x] Canonical TeX source, GitHub-readable manuscript and attribution to the conjecture's original author.
- [x] Original source history retained; all 21 current scientific source files matched their revised Git blob identifiers and byte counts in the final integrated audit. The generated PDF checksum is recorded separately in ARTIFACTS.json.
- [x] All 12 Lean jobs and the manuscript/finite diagnostics job passed in the independent repository: [run 47880274807](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47880274807).
- [x] ChatGPT verification design and execution, and CloudNya-confirmed separate-context Gemini blind review, disclosed. Independent human review and historical priority remain open.
- [x] Original unassigned manuscript PDF and verification evidence preserved at commit `0bd0472d3c05248b207128ad8136399a59fff922`.
- [x] Earlier attribution-only manuscript build and verification: commit `b525715039a5cd0fb001c096f75e95055a0959be`; [build and checksum](../records/attributed-manuscript/). English-text scan and scientific source integrity checks passed for that revision.
- [x] Rebuilt the manuscript PDF with the updated three-party research contribution statement at commit `963f4c94de1250d3149d6e470e74b4a24781b024`; independently compiled review artifact from the same TeX revision was rendered and visually inspected on all five pages.
- [x] Complete all five Gemini recommendations and integrate via pull request #1, preserving all main-only manuscript and review records.
- [x] All twelve proof modules and the eleven audited declarations passed the final integrated replay, with native computation confined to the optional diagnostic. Exact Python checks passed.
- [x] Rebuild the synchronized manuscript with five additional theorem declarations; confirm five pages, CloudNya attribution, English text audit and exact PDF checksum. See [final integrated verification](../records/2026-12-08-final-integrated-verification.md).
- [ ] New page-by-page visual inspection of the final rebuilt PDF (preceding manuscript was inspected).

## Deposit metadata and release

- [x] Root .zenodo.json draft: resource type Software; manuscript title; abstract, keywords, proposed version, language and related work.
- [x] Citation File Format template with original preprint reference.
- [x] Sole manuscript author and software archive creator: CloudNya, as directed by the maintainer. CloudNya has confirmed reading the manuscript and accepting responsibility for the research record and its public attribution. Root metadata and CITATION.cff use the same name. The [contribution disclosure](../AI-DISCLOSURE.md) distinguishes research direction from AI-generated mathematics.
- [x] CloudNya approved Apache-2.0 and authorized release. LICENSE, NOTICE, .zenodo.json and CITATION.cff record the applicable terms and scope; third-party rights are not relicensed.
- [ ] Confirm Zenodo policy eligibility for this AI-assisted research methodology. No assertion of acceptance.
- [ ] Create a fixed GitHub release or equivalent manually uploaded research software deposit, verify that the PDF and all source files are included, then publish.
- [ ] Verify the published version-specific DOI and actual archived files, then cite this fixed version in academic correspondence.

CloudNya authorized publication of v1.0.0. Actual Zenodo eligibility, processing, and DOI issuance remain to be checked; the AI research method is fully disclosed. No communication to the original author has been sent.
