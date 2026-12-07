# Reproduction record — 2026-12-07

The repository sources were fetched back through GitHub and their Git blob identifiers compared with the local sources used in the checks:

| File | Git blob SHA-1 |
|---|---|
| paper/main.tex | 1e8554d660ae1939ba0c2f898e39773cb863e9 |
| tools/check.py | d228c25abc7bc05a8aa04f62a08f54edf5f095e5 |
| tools/audit.py | 3cd57966993dfdba6cb33f89435aac3abc85b4cf |
| tools/verify.py | fe9698c7519e04aa52071dd09a2883214674ce56 |

The matching local sources were executed using `python tools/verify.py` with assertions enabled. Result: PASS.

- Direct enumeration for k=1..6.
- Gap-DP, direct legal-prefix DP, total counts and coefficient checks for k=1..40.
- Exact rational Sturm counts for k=3..11: exactly k distinct negative roots in each case.
- Independent integer sign certificates for k=3..11.
- Exact comparison with every printed rational value for k=3,4,5 in the manuscript.
- Two successful local pdflatex runs of the identical paper/main.tex, producing a four-page PDF.

The mathematical argument for k>=6 is analytic. These computations check the stated finite cases and provide diagnostics for the formula; they are not an all-k machine-checked proof. The full original paper was not retrievable via the web during this repository setup; the statement reference must still be independently checked against its source. No independent human review, Lean verification or exhaustive priority search is claimed.

## Later workspace audit — 2026-12-07

The earlier inability to retrieve the original full text describes that session. The [latest audit](records/2026-12-07-workspace-audit.md) rechecked the original v2 HTML and replayed the exact matching Python scripts. It did not repeat the TeX build or perform Lean verification. See [STATUS.md](STATUS.md) for the current handoff and [REPRODUCE.md](REPRODUCE.md) for commands.
