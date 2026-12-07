# Complete Lean proof of Shankar Conjecture 9.1

Verified source commit: `7b4855457863500d1a5d4c21e6aa0f68df69e81a` on `research/shankar-lean`.

[Research run 23](https://github.com/CloudNyaa/MATH/actions/runs/47868025347) completed successfully: 11 of 11 jobs passed. The final [ShankarBridge job](https://github.com/CloudNyaa/MATH/actions/runs/47868025347/job/146799547739) checked the unconditional original theorem, after building its imported dependencies. The pinned environment is Lean 4.19.0, Mathlib v4.19.0, with the existing Lake dependency lock; each job runs its source with `lake env lean -DwarningAsError=true "$PWD/$MODULE.lean"`.

## Statement correspondence

The source is Umesh Shankar, [Avoiding patterns with three distinct letters in Canon Permutations, arXiv:2608.30002v2 (1 September 2026)](https://arxiv.org/html/2608.30002v2), specifically Theorem 3.4(iv), Eq. (6.9), and Conjecture 9.1. These were re-read during this development. The original conjecture asks for real-rootedness of the descent polynomial for every positive integer k. The source predicate in ShankarWords.lean encodes exactly k copies of each of three ordered letters, the two lattice prefix inequalities, and the restriction that no largest letter precedes a later smallest letter. The paper's Theorem 3.4(iv) identifies this restriction with the avoidance class in Eq. (6.9).

The original source statement was not modified in this round. In particular the final theorem proves the original proposition, not just the explicit coefficient polynomial or a conditional statement:

~~~lean
def RealRooted (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0

def OriginalConjecture : Prop :=
  ∀ k : ℕ, 0 < k → RealRooted (sourcePolynomial k)

theorem original_conjecture : Shankar.OriginalConjecture := by
  intro k hk
  unfold Shankar.RealRooted
  rw [sourcePolynomial_eq_explicit k hk]
  exact ShankarAnalytic.explicitB_real_rooted k hk
~~~

The equality sourcePolynomial_eq_explicit is itself checked from the original finite-word definition via weight-preserving bijections, finite sums, reflection count, and generating-series extraction; it is not an additional hypothesis.

## Actual final axiom output

~~~text
'ShankarBridge.half_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarBridge.halfPolynomial_eq_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarBridge.pairs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarBridge.sourcePolynomial_eq_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarBridge.original_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The final theorem has no sorryAx or Lean.ofReduceBool dependency. The only reported dependencies are the usual Lean classical axioms propext, Classical.choice and Quot.sound. The separate finite smallTables diagnostic still uses native_decide, but the original conjecture theorem does not depend on it.

## Full replay

- ShankarAnalytic: PASS
- ShankarBallotEnds: PASS
- ShankarBridge: PASS
- ShankarCoefficients: PASS
- ShankarConvolution: PASS
- ShankarGaps: PASS
- ShankarHalves: PASS
- ShankarReflection: PASS
- ShankarRoots: PASS
- ShankarRunCoordinates: PASS
- ShankarWords: PASS

Newly completed stages:

- [Run 17](https://github.com/CloudNyaa/MATH/actions/runs/47863493630): ShankarConvolution and ShankarGaps passed and their actual axiom outputs were inspected.
- [Run 18](https://github.com/CloudNyaa/MATH/actions/runs/47865080008): new ShankarHalves failed on path typing, boundary simplification, and list concatenation. Those were corrected.
- [Run 20](https://github.com/CloudNyaa/MATH/actions/runs/47866100819/job/146792807323): ShankarHalves passed with verified word decomposition, legal reconstruction, exact descent weights and uniqueness.
- [Run 21](https://github.com/CloudNyaa/MATH/actions/runs/47866819630): remaining run-coordinate proof diagnostics involved simplification and a zero scalar multiple. Bridge dependency build did not pass at this revision.
- [Run 22](https://github.com/CloudNyaa/MATH/actions/runs/47867322222/job/146797056544): ShankarRunCoordinates passed: legal run extraction/recovery, ordered endpoint membership/surjectivity and injectivity. The final Bridge job failed on a substituted variable, lint, and a pair projection. Those three issues were corrected.
- [Run 23](https://github.com/CloudNyaa/MATH/actions/runs/47868025347): complete unconditional theorem and all independent module jobs passed; actual final axiom output inspected.

## Exact verified Lean source inventory

| File | Git blob SHA-1 | Bytes |
| --- | --- | ---: |
| ShankarAnalytic.lean | `96502290798b66c0e792f60fc263535843112b43` | 17179 |
| ShankarBallotEnds.lean | `9a5a281c5a5b0d606b3ca8eb8f46c76b2ff1d6e4` | 7875 |
| ShankarBridge.lean | `cab9ff95c7d132278b7fa54693be5de31076b4b2` | 12243 |
| ShankarCoefficients.lean | `29010720a9600459b04deba77b59281ce03dd385` | 10222 |
| ShankarConvolution.lean | `91f2e1c3703cd99029310cbfa3a933afd4ff5b5f` | 8430 |
| ShankarGaps.lean | `d7a1c8a13f2b6cf81c74f24cf11e085b2ffa54f0` | 7611 |
| ShankarHalves.lean | `5e29cca77e3078e99cf7594aea1031124a770093` | 18237 |
| ShankarReflection.lean | `126ebb5e98954ad3869385da955358b5f359af2c` | 11040 |
| ShankarRoots.lean | `8dc779132419124805bc380b1cb9d7afa7bc26a9` | 19109 |
| ShankarRunCoordinates.lean | `2100ed3a9f0864801a7ac864843045d588c39724` | 14714 |
| ShankarWords.lean | `02637e1ed8f212c1718a4b70418b77267fee0c11` | 15334 |
| lake-manifest.json | `f26afea8a8babe7de93d77c0296c9e4f69ef5ed3` | 3115 |
| lakefile.toml | `77291ae03c80af17a430b036f1b5092660897887` | 820 |
| lean-toolchain | `7aca1d8a939cc24c413eddd793671cdce7070b74` | 25 |

## Scope and remaining publication work

This is a complete formal proof of Conjecture 9.1. It is not a priority ruling, independent human peer review, or a DOI/publication record. The stronger manuscript claim about the exact degree and distinct negative roots for every k≥3 is not yet exported as a separate final source-polynomial theorem; the analytic module exports distinct negative roots for k≥6 and handles k=3,4,5 by exact sign certificates. The original conjecture requires only real-rootedness and is fully proved.

The existing manuscript and prior Python evidence have not been modified in this proof-development round. Update the manuscript's review-status wording and align any stronger claim with the formal theorem before an eventual approved release. Preserve attribution to Shankar's earlier unrefined count and resolve originality, actual author/creator, licence and venue eligibility before publication. No merge into main, Zenodo deposit, DOI registration, or arXiv submission was performed.
