# Reproduction

Work from this project directory. CPU only; Python 3.9+ standard library, and Lean 4.19.0 with Mathlib v4.19.0 as pinned in lean/. Retain the exact dependency manifest.

## Full formal proof

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true "$PWD/ShankarBridge.lean"
lake env lean -DwarningAsError=true "$PWD/ShankarAudit.lean"
~~~

Expected: original conjecture, literal 231-avoidance equivalence, coefficient formula, degree, distinct negative roots, all with the standard three axioms. The [actual full verification run](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) and [audit record](records/2026-12-08-statement-audit.md) identify the source revision and proof dependencies.

## Supplementary finite checks

From the project directory, with assertions enabled:

~~~sh
python3 tools/verify.py
python3 tools/verify_literal_231.py
~~~

The first checks the earlier enumeration/DP/Sturm and sign diagnostics; the second independently enumerates all multiset words for k=1..5 and directly tests 231 avoidance and exact rational values. These finite tests are not the universal proof.

## Build revised manuscript

~~~sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

The main-branch Research review workflow also compiles manuscripts. An earlier draft PDF build is not validation of this revised source. No compiled PDF is tracked here. Inspect the current build artifact.
