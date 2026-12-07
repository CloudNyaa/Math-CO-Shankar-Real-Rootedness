# Real-rootedness of restricted lattice-word descent polynomials

**Status: complete Lean proof of Shankar's Conjecture 9.1; independent review and priority verification pending.** This project concerns Umesh Shankar, [Avoiding patterns with three distinct letters in Canon Permutations](https://arxiv.org/abs/2608.30002v2).

For k >= 1, let W_k be the regular three-letter lattice words with k copies of each letter avoiding 231, equivalently with all 1s preceding all 3s. Let B_k(x) be the sum of x^des(w) over W_k. We prove that B_k has only real zeros, and for k >= 3 it has degree k and k distinct negative zeros. We also obtain an explicit binomial coefficient formula.

## Standalone archive

This repository preserves the result from [CloudNyaa/MATH at the source revision](https://github.com/CloudNyaa/MATH/tree/6817d29ad87a68e9e4b3b37446a4491068d6d949/math.CO/shankar-real-rootedness). The original Lean run is retained as verification evidence, not represented as a new standalone replay. See [handoff](HANDOFF.md) for the precise provenance, remaining review and release requirements.

## Materials

- [Paper source](paper/main.tex): analytic argument, exact sign certificates and formal-verification disclosure.
- [Lean proof](lean/): 12 modules, pinned Lean/Mathlib. The original theorem is `ShankarBridge.original_conjecture`; `ShankarAudit.paper_conjecture` is stated directly on 231-avoiding lattice words.
- [Verification record](records/2026-12-08-statement-audit.md) and [original theorem replay](records/2026-12-07-lean-original-conjecture.md): source revision, actual CI checks and axiom outputs.
- [Computation](tools/verify.py) and [literal-pattern audit](tools/verify_literal_231.py): supplementary exact finite checks.
- [Status](STATUS.md), [inventory](ARTIFACTS.json), [reproduction](REPRODUCE.md), [priority audit](PRIORITY_AUDIT.md), [review](REVIEW.md), and [contribution disclosure](AI-DISCLOSURE.md).

## Reproduce

From this project directory:

~~~sh
python3 tools/verify.py
python3 tools/verify_literal_231.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true "$PWD/ShankarAudit.lean"
~~~

The [verified run](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) passed 12/12 modules. Final theorems depend only on the standard classical axioms; finite native diagnostics are not dependencies of the proof. The manuscript and formalization were generated with substantial AI contribution; final author and licence terms remain unassigned. No priority, independent human review, formal submission, DOI or acceptance is claimed.
