# Statement and strengthened-theorem audit — 2026-12-08

## Primary source and statement correspondence

Re-read Umesh Shankar, [arXiv:2608.30002v2](https://arxiv.org/html/2608.30002v2) (first submitted 2026-08-30; v2 2026-09-01, still the latest on the [abstract page](https://arxiv.org/abs/2608.30002) at this audit). The lattice-word definition, Theorems 3.2(iv), 3.4(iv), 6.2, Eq. (6.9), and Conjecture 9.1 were checked. The conjecture is the real-rootedness of the 231-avoiding regular three-letter lattice-word descent polynomial for every positive k. The paper reports computations through k=25, not an all-k solution. The unrefined enumeration and ballot-reflection argument in Theorem 6.2 are prior work; the revised manuscript credits these explicitly.

The original successful [run 23](https://github.com/CloudNyaa/MATH/actions/runs/47868025347) was re-read; all eleven jobs and the actual final axiom output were confirmed. Its [archived record](2026-12-07-lean-original-conjecture.md) fixes the previous proof revision. The new ShankarAudit.lean module explicitly defines the literal 231 occurrence with three increasing indices and letters 2,3,1, encoded by 1,2,0 in Fin 3. It proves equivalence with the original restricted-word predicate using the lattice-prefix inequalities. The source word counts and descent statistic are unchanged. This is a separate formal statement comparison, not an independently reimplemented Lean kernel or independent human review.

## Full current proof and added manuscript conclusions

Verified source: `d6f6abe032ad31a4120049ad36227cd5927ce239`. [Run 26](https://github.com/CloudNyaa/MATH/actions/runs/47870815024) completed successfully, 12/12 jobs. [Audit job](https://github.com/CloudNyaa/MATH/actions/runs/47870815024/job/146809455214) checked all imported modules and the new statement audit. [Bridge job](https://github.com/CloudNyaa/MATH/actions/runs/47870815024/job/146809455477) rechecked the original unconditional theorem. Lean 4.19.0 and Mathlib v4.19.0 remain pinned by the exact lockfile.

Actual new audit output:

~~~text
'ShankarAudit.paperValid_iff_sourceValid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paperPolynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_simple_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShankarAudit.paper_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The real-rootedness theorem is on the literal paper polynomial; paper_coeff covers all natural d, with coefficients zero above k. paper_simple_negative establishes degree k, k real roots with multiplicity, no duplicate roots, negativity and no nonreal complex roots for every k>=3. paper_degree covers k>=2, and paper_small_one/paper_small_two establish the exceptional polynomials. The auxiliary strict-interlacing observation is not separately exported as a Lean theorem.

Run 25 (https://github.com/CloudNyaa/MATH/actions/runs/47870041149) had 11 successful modules and one audit failure at simplification of natDegree(1+X) for k=2. Its other five audit statements already reported the standard three axioms. The correction invoked Mathlib's polynomial-degree lemma; run 26 confirmed all six reports without sorryAx. No change to the original conjecture or combinatorial definition was made. The separate finite smallTables theorem uses native_decide; final results do not. A source scan found no explicit sorry/admit, custom axiom or unsafe declaration in code; actual axiom reports, rather than a text scan, establish the theorem dependencies.

## Independent finite check

The new [literal-pattern diagnostic](../tools/verify_literal_231.py) was executed in a separate Python process, without the existing legal-prefix enumerator. It enumerates all multiset permutations, tests lattice conditions and actual occurrence triples separately, checks equivalence to the order restriction and compares every coefficient with the formula. Exact rational sign certificates also passed.

Script SHA-256: `4fbc685f92f49aeccd7e87a48c6f7557f05a4138ae03cf498c4c9ce0e196a4e7`.

~~~text
k=1: all=6, lattice=1, valid=1, coefficients=[1, 0]
k=2: all=90, lattice=5, valid=4, coefficients=[1, 2, 1]
k=3: all=1680, lattice=42, valid=21, coefficients=[1, 6, 10, 4]
k=4: all=34650, lattice=462, valid=121, coefficients=[1, 12, 43, 50, 15]
k=5: all=756756, lattice=6006, valid=728, coefficients=[1, 20, 125, 288, 238, 56]
k=3: exact sign samples = ['1', '-1/27', '1', '-3']
k=4: exact sign samples = ['1', '-9/256', '7/16', '-3', '217']
k=5: exact sign samples = ['1', '-35/1944', '64/243', '-5/8', '173', '-1040']
Literal 231 and exact sign diagnostic passed (finite cases only).
~~~

## Priority and integration

See [priority audit](../PRIORITY_AUDIT.md). No earlier proof of the exact conjecture was identified in the bounded search. Full texts of Bhattacharjee's v1/v2 and Li's related Zenodo work were not retrievable; overlap cannot be ruled out. No first-proof, authorship eligibility, acceptance, DOI or independent human review claim is made.

The exact verified Lean blobs and lockfiles are selectively transferred from the research branch. Main's public structure, unrelated projects, contribution guidance and prior records are retained. Old internal workspace instructions and unrelated branch changes are not restored. The revised manuscript gives prior-work credit and states the machine-verified scope. No formal submission or Zenodo operation was performed.
