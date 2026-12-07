# Mathematical and priority audit — 2026-12-07

## Result and limits

The theorem in the present manuscript matches the original conjecture. A further internal mathematical review found no fatal gap. Exact numerical and symbolic checks passed. A targeted literature search found no confirmed earlier proof of this particular real-rootedness conjecture. This is a provisional priority assessment, not a claim to be the first author or a substitute for independent expert review.

## Primary source now inspected

Umesh Shankar, [Avoiding patterns with three distinct letters in Canon permutations, arXiv:2608.30002v2](https://arxiv.org/pdf/2608.30002v2), 26 pages.

The PDF was successfully retrieved through the arXiv++ Combinatorics index. The following printed pages were inspected, including rendered page images:
- p. 4: the regular lattice-word definition and prefix inequalities (2.1).
- p. 9: Theorem 3.4(iv), the equivalence between the relevant avoidance class and the condition that every 1 precedes every 3.
- p. 16: Theorem 6.2 gives the unrefined cardinality and already uses a ballot decomposition at the last 1 and reflection. These are prior work, not new contributions of this project.
- p. 18: Eq. (6.9) defines the descent polynomial, lists the first four polynomials, and reports testing through k=25.
- p. 25: Conjecture 9.1 explicitly asks for real-rootedness for every k>=1.

The present paper gives a descent-refined coefficient formula, a differential identity and a general real-rootedness proof, not merely a repetition of the known unrefined count. In the final manuscript the relationship to Shankar's Theorem 6.2 should be explicitly acknowledged. The earlier repository note about unsuccessful PDF retrieval describes a past session, not the current status.

## Internal mathematical checks

The source blob identifiers in REPRODUCIBILITY.md were confirmed again. Running tools/verify.py with assertions enabled succeeded. A separate test re-enumerated the reflection construction for every 1<=r<=k<=10 and admissible d, including the boundary r=k. It checked that the images of all 101,763 bad pairs were unique, exactly the proposed target sets, and that the inverse reconstructed the source. Symbolic expansion in SymPy checked the quadratic coefficient relation, the differential elimination, and the Vieta sum of inverse squared roots. Exact fractions confirmed all printed evaluations in the manuscript.

The analytic arguments (including prefix-swap reversibility, coefficient extraction, Rolle's theorem, the root bound for k>=6 and sign alternation) were reread. The computer checks complement rather than replace them. This remains a model-assisted internal audit, not independent human peer review or a Lean certificate.

## Literature and competing results

| Source | What is established by the current search | Remaining uncertainty |
|---|---|---|
| [Shankar's original paper](https://arxiv.org/abs/2608.30002) | The v2 PDF states the conjecture and only finite verification; the latest version found in the index is v2, dated September 1, 2026. | A later solution outside the indexed material cannot be excluded. |
| [Alexandersson and Jal, Rook matroids and log-concavity of P-Eulerian polynomials](https://arxiv.org/abs/2410.00127) | Width-two naturally labeled posets have ultra-log-concave P-Eulerian polynomials, not universal real-rootedness; counterexamples to the latter are known. | A narrower existing theorem may still imply this particular result. |
| [Beck and Deligeorgaki, Canon Permutation Posets](https://arxiv.org/abs/2410.03245) | General canon-poset framework and product structure; unrestricted descent polynomials are not the same as the present restricted polynomial. | No matching proof identified. |
| [Borie and Falque, Product-Coproduct Prographs and Triangulations of the Sphere](https://arxiv.org/abs/2202.05757) | Earlier interpretation of the unrefined counting sequence, already acknowledged by Shankar. | No matching descent-polynomial real-rootedness result located. |
| [Bhattacharjee, v1 (November 30)](https://www.preprints.org/manuscript/202611.3101/v1); [v2 (December 4)](https://www.preprints.org/manuscript/202611.3101/v2) | The v1 abstract mentions canon permutations but does not identify the exact results; the v2 abstract does not mention that topic. The real-rootedness mentioned in v1 concerns signed Eulerian polynomials, a different object. | Full text of both versions unavailable in the current session; the v1 canon-permutation result must still be checked. |
| [Li, Rigidity, Descents, and Wilf Classification in Pattern-Avoiding Canon Permutations](https://crabresearch.com/research/canon-permutation-rigidity-descents?lang=en) ([DOI](https://doi.org/10.5281/zenodo.22088093)) | Public project page identifies the targeted conjectures as Laudone 6.1, 6.2, 6.3 and 6.6, rather than Shankar 9.1. First public date is August 25. It also develops descent formulas, so overlap with intermediate results is possible. | The Zenodo manuscript and formal package were not accessible in the current session. |
| [Shankar, Multivariate stability of powered triangular recurrences and parametrised Eulerian polynomials](https://arxiv.org/abs/2609.15651) | The abstract concerns different Eulerian, Stirling and Lah polynomial families. | Full text not checked for an implication of the present theorem. |

Searches used the original title and arXiv identifier; author, conjecture number and real-rootedness; 231-avoiding lattice words and descent polynomials; canon permutations and real-rootedness; known related work and equivalences; and the names and identifiers of competing preprints. Coverage is not exhaustive, and absence from search results is not proof of novelty.

## Next decisive steps

Obtain the full competing preprints and check their exact theorem statements and coefficient formulas. Ask Shankar whether Conjecture 9.1 remains open, whether the attached proof is mathematically correct, and whether he knows of any equivalent earlier result. Keep the manuscript's candidate status until these questions and human authorship/review are resolved.

No first-proof, acceptance, endorsement, or full Lean verification claim is made.

## Workspace audit follow-up — 2026-12-07

The original v2 HTML was accessible and Theorem 3.4(iv), Theorem 6.2, Eq. (6.9) and Conjecture 9.1 were rechecked, as recorded in the [workspace audit](records/2026-12-07-workspace-audit.md). The November 30 preprint DOI was inaccessible in this audit. This update is not a new exhaustive priority search. Current evidence and release state are maintained in [STATUS.md](STATUS.md).


## 2026-12-08 follow-up

The arXiv [abstract](https://arxiv.org/abs/2608.30002) and [v2 HTML](https://arxiv.org/html/2608.30002v2) were re-read. Theorems 3.2(iv), 3.4(iv), 6.2, Eq. (6.9) and Conjecture 9.1 confirm the target and prior unrefined count. The manuscript explicitly credits that prior work. The result has passed full Lean verification, including literal 231-avoidance statement audit; see [actual results](records/2026-12-08-statement-audit.md). Earlier pending-verification descriptions above are historical.

Searches using arXiv:2608.30002, Shankar Conjecture 9.1, restricted 231-avoiding lattice words, canon permutation descent real-rootedness, relevant titles/DOIs, and real-rootedness/formalization indexes (including SymCat and targeted Zenodo/Hexagon queries) located no confirmed earlier proof of this exact conjecture. This is a bounded search, not a first-proof determination.

| Competing or related result | Evidence and limit |
|---|---|
| [Bhattacharjee v1](https://www.preprints.org/manuscript/202611.3101/v1), posted 2026-11-30 | Abstract mentions canon-permutation results but identifies the real-rootedness result as signed Eulerian polynomials. Exact canon-permutation theorem unavailable in abstract. DOI/download route inaccessible; full text not inspected. |
| [Bhattacharjee v2](https://www.preprints.org/manuscript/202611.3101/v2), posted 2026-12-04 | Revised abstract covers parity families, excedances and other topics; no explicit claim of Shankar 9.1. Full text unavailable. Do not infer absence of overlap. |
| [Li's related work](https://crabresearch.com/research/canon-permutation-rigidity-descents?lang=en), public page states first public 2026-08-25, DOI 10.5281/zenodo.22088093 | Targets Laudone's conjectures and develops descent enumerations; no stated real-rootedness proof of this exact class in accessible description. Zenodo landing page, DOI and record API inaccessible; theorem-level overlap unresolved. |
| [Shankar's triangular-recurrence paper](https://arxiv.org/html/2609.15651) | Accessible HTML describes other Eulerian-type families; searches for canon and the target arXiv identifier found no match. Indirect implication not rigorously excluded. |
| [SymCat real-rootedness survey](https://www.symmetricfunctions.com/realRootedWords.htm) | Unrestricted canon permutations have a different generating polynomial. Results on ordinary permutations or big descents do not identify the same object. |

No earlier matching proof was confirmed. The inaccessible competing full texts are a concrete blocker to definitive novelty assessment. Seek theorem-level comparison and critical review by the conjecture's author before asserting first proof. No external correspondence, formal submission, acceptance, DOI or licence decision was made.
