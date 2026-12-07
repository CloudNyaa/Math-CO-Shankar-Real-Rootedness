# Shankar Conjecture 9.1 — verified proof and statement audit

Verified source: `d6f6abe032ad31a4120049ad36227cd5927ce239`. [Full CI replay](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) passed all 12 modules; [actual final audit](https://github.com/CloudNyaa/MATH/actions/runs/47870815024/job/146809455214) and [complete evidence](../records/2026-12-08-statement-audit.md) document the theorem scope.

| Module | Role |
|---|---|
| ShankarWords | Original word predicate, enumeration and descent-polynomial transport |
| ShankarGaps | Reversible middle-letter gap encoding |
| ShankarHalves | Exact decomposition, reconstruction, uniqueness, descent preservation |
| ShankarRunCoordinates | Reversible ordered run-endpoint representation |
| ShankarReflection | First-crossing reflection and binomial count |
| ShankarBallotEnds | Forced endpoint and ordered coordinate count |
| ShankarConvolution | Generating-series extraction and convolution |
| ShankarRoots | Auxiliary polynomial, Rolle chain, exact root criterion |
| ShankarCoefficients | Explicit coefficient formula and differential identities |
| ShankarAnalytic | All-k real-rootedness and exact negative root count |
| ShankarBridge | Original coefficient equality and unconditional conjecture |
| ShankarAudit | Literal 231 avoidance, statement equivalence, exact degree and distinct negative roots |

The extended audit [passed on integrated main](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47893180993) at revision `300448def2e0fd066ca794e5b5368883a0aa3249`. See [final integrated verification](../records/2026-12-08-final-integrated-verification.md). In addition to the original results, it exports relative-order avoidance, the nonzero-polynomial real-rootedness/splitting equivalence, real splitting of the paper polynomial, and strict interlacing for k >= 6.

The optional `ShankarDiagnostics` module contains the finite native-computation check; no proof module imports it.

## Replay

From this directory, retain lean-toolchain and lake-manifest.json:

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true "$PWD/ShankarBridge.lean"
lake env lean -DwarningAsError=true "$PWD/ShankarAudit.lean"
~~~

Expected audit output:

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

No sorryAx, no Lean.ofReduceBool in the final theorems. The isolated finite smallTables diagnostic uses native_decide and may depend on Lean.ofReduceBool; that diagnostic is outside the proof dependency tree. No independently implemented kernel replay is claimed. See [status](../STATUS.md) for review and publication limits.
