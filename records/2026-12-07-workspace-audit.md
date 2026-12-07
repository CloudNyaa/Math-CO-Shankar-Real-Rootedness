# Workspace audit — 2026-12-07

Scope: repository organisation, target correspondence and internal computational replay at revision `17317916d57a27fc2f8635c6e27131c98ba51f31`. This is not independent human peer review.

## Original problem rechecked

The accessible original v2 HTML at https://arxiv.org/html/2608.30002v2 was read. Theorem 3.4(iv) identifies the relevant avoidance class by the condition that every 1 precedes every 3. Eq. (6.9) defines B_k(x) by descents on that class. Conjecture 9.1 asks for real-rootedness for every k ≥ 1. The stated first four polynomials agree with the manuscript. Theorem 6.2 already establishes the unrefined count and a final-1 ballot/reflection decomposition. It should be explicitly acknowledged in the final paper; the proposed increment is the descent refinement and all-k real-rootedness proof, not the unrefined count.

This supersedes the older record's lack of source access, not its historical facts. The [priority audit](../PRIORITY_AUDIT.md) records prior searches and unresolved competing sources. The November 30 preprint DOI could not be opened in this session; no new priority conclusion is made.

## Actual computation

All three Python scripts were recovered from repository text and their Git blob hashes were checked exactly against the inspected tree, before execution. Python 3.13.5, assertions enabled, CPU only.

~~~text
$ python tools/verify.py
Direct enumeration (k=1..6), DP and coefficient identities (k=1..40): PASS
k=1: constant; k=2: (1+x)^2
Sturm variation differences at -infinity and 0: 3,4,5,6,7,8,9,10,11
All finite exceptional cases certified by exact rational arithmetic.
Direct legal-prefix DP and total counts, k=1..40: PASS
k=1,2: PASS
Exact sign certificates: k=3..11, k distinct negative roots in each case
Manuscript rational evaluations k=3: PASS
Manuscript rational evaluations k=4: PASS
Manuscript rational evaluations k=5: PASS
All computational checks passed. This is not a Lean proof.
elapsed=1.12 s, maxrss=114580 KiB, exit=0
~~~

The two lines summarising Sturm and sign results above are a compact record of the per-k outputs; the rest are the key actual output lines. A separate symbolic polynomial expansion in SymPy rechecked three identities used in the paper: the quadratic in d obtained from the binomial ratios, the eliminated derivative coefficient L_k, and the Vieta inverse-square sum formula. All matched. The root-bound and sign-alternation argument were inspected algebraically; this is not an independent full referee report or a formal proof.

## Limitations and next actions

No Lean code, machine proof of the universal statement or fresh PDF build was performed in this audit. The previous [reproduction record](../REPRODUCIBILITY.md) records successful TeX builds; no PDF is tracked in the inspected tree. The manuscript and code were not changed. Review reflection bijection, coefficient extraction and the all-k proof independently, explicitly credit prior enumeration, check competing preprint full texts, and pursue Lean from the word definition. Author and licence remain undecided; no external feedback or publication approval is claimed.
