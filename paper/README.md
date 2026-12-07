# Real-rootedness of a descent polynomial of restricted lattice words

### A proof of Shankar's Conjecture 9.1

*Review draft — CloudNya · 8 December 2026*

[Canonical LaTeX source](main.tex) · **[Typeset PDF](paper.pdf)** · [Build evidence](../records/attributed-manuscript/) · [Repository](../README.md)

> This is a browser-readable rendering of the review manuscript. The canonical mathematical source is `main.tex`; see the linked PDF for typeset equations and numbering. The exact compiled PDF is preserved in this repository.

## Abstract

We give an elementary proof of Conjecture 9.1 in Shankar's preprint on pattern avoidance in canon permutations. A binomial coefficient formula for the descent distribution is obtained by a reflection argument. A differential identity with an auxiliary polynomial, whose zeros are controlled by Rolle's theorem, then proves real-rootedness. For $k\geq3$ the zeros are simple and negative. Only three nontrivial small cases require direct rational evaluations; no computer-assisted root counting is needed. The original conjecture, coefficient formula, and simple negative root count are formalized in Lean 4.

**Research contributions and verification.** OpenAI ChatGPT developed the mathematical argument, designed and executed the verification strategy, and prepared the manuscript, Lean formalization and computational diagnostics. CloudNya organized the research, read the manuscript and accepts responsibility as its sole named author. CloudNya also confirms a blind review by Google Gemini in a separate context without access to the preceding ChatGPT research conversation. This is an additional AI review, not independent human peer review. The principal results passed Lean 4.19.0 verification. Historical priority and independent human expert review remain open.

## Statement and coefficient formula
For an integer $k\geq1$, let $\mathcal W_k$ consist of words with $k$ copies each of $1,2,3$, such that every prefix has at least as many $1$'s as $2$'s and at least as many $2$'s as $3$'s, and every $1$ precedes every $3$. Define $\operatorname{des}(w)=\#\{i:w_i>w_{i+1}\}$ and

$$

 \mathsf{B}_k(x)=\sum_{w\in\mathcal W_k}x^{\operatorname{des}(w)}.

$$

This is the polynomial of [Shankar, Eq. (6.9), Conjecture 9.1](https://arxiv.org/abs/2608.30002v2), by the characterization in its Theorems 3.2(iv) and 3.4(iv). Shankar's Theorem 6.2 already gives the unrefined count $\mathsf{B}_k(1)$ via a cut at the final $1$ and ballot reflection. Our argument uses a descent-refined version of that approach, followed by a differential and root-location argument. We do not claim the unrefined enumeration or the reflection principle as new.

**Theorem 1.** 
For every $k\geq1$, $\mathsf{B}_k$ has only real zeros. For $k\geq3$, it has degree $k$ and $k$ distinct negative zeros.

**Lemma 2.** 
With out-of-range binomial coefficients taken as zero, for $k\geq1$ and $0\leq d\leq k$,

$$
[x^d]\mathsf{B}_k(x)=\binom{2k-2}{d}\binom{k}{d}-2\binom{2k-2}{d-1}\binom{k}{d+1}+\binom{2k-2}{d-2}\binom{k}{d+2}. \tag{1}
$$

The degree is at most $k$, with equality for $k\geq2$.

*Proof.* 
Cut a word immediately after its last $1$ and immediately before its first $3$. The middle consists only of $2$'s. If the left and right segments contain $r$ and $s$ copies of $2$, respectively, then $r+s\leq k$. The left is a binary ballot word ending in $1$, and reversing the right and replacing $3$ by $1$ turns it into a binary ballot word ending in $1$ as well. The ballot conditions on the right are equivalent to the reversed conditions because the total numbers of $2$'s and $3$'s in the entire word are both $k$. This transformation preserves descents, and none occurs across the cuts. Conversely, any such two ballot words with $r+s\leq k$ reconstruct a unique valid word by inserting $k-r-s$ copies of $2$ between the corresponding segments. Let $P_{k,r}$ be the descent polynomial of binary ballot words with $k$ copies of $1$ and $r$ copies of $2$, ending in $1$. Thus

$$
\mathsf{B}_k=\sum_{r+s\leq k}P_{k,r}P_{k,s}. \tag{2}
$$

Here $P_{k,0}=1$. For $1\leq r\leq k$, a word with $d\geq1$ descents has exactly $d$ maximal runs of $2$'s. Let $a_i$ be the number of $1$'s preceding run $i$, and $b_i$ the number of $2$'s up through that run. Then the words correspond bijectively to pairs

$$

1\leq a_1<\cdots<a_d\leq k-1,\qquad 1\leq b_1<\cdots<b_d=r,
\qquad b_i\leq a_i.

$$

Indeed, the differences of the successive $a_i$ and $b_i$ determine the lengths of the runs, with a final nonempty run of $1$'s. The inequalities are precisely the ballot condition at the end of each run of $2$'s.

View the sequences as subsets $A\subseteq[k-1]$ and $B\subseteq[r]$ of size $d$, where $r\in B$. The inequalities are equivalent to $|A\cap[t]|\leq|B\cap[t]|$ at every integer $t\geq0$. In a bad pair let $t$ be the first index at which the left count exceeds the right. Necessarily $t<r$, and the difference is one. Exchange membership of $A$ and $B$ on $[t]$. This produces $A'\subseteq[k-1]$ of size $d-1$ and $B'\subseteq[r]$ of size $d+1$, with $r\in B'$. The inverse exchanges membership up to the first index at which the count of $B'$ exceeds that of $A'$; such an index occurs before $r$, since at $r-1$ the former count is $d$ and the latter is at most $d-1$. Consequently,

$$
\begin{aligned}
[x^d]P_{k,r}&=\binom{k-1}{d}\binom{r-1}{d-1}-\binom{k-1}{d-1}\binom{r-1}{d}\\
&=\frac{k-r}{k}\binom{k}{d}\binom{r-1}{d-1}.
\end{aligned}\tag{3}
$$

For $r>0$ the constant coefficient is zero. The formula includes $r=k$, when no such ballot word exists.

Set $A_k(z,x)=\sum_{r=0}^k P_{k,r}(x)z^r$ and $y=z/(1-z)$. The identity $[z^r]y^d=\binom{r-1}{d-1}$ for $r,d\geq1$, combined with (3), gives the formal power series congruence

$$
\begin{aligned}
A_k(z,x)&\equiv (1-k^{-1}z\partial_z)(1+xy)^k\\
&=(1+xy)^{k-1}(1-xy^2)\pmod{z^{k+1}},
\end{aligned}
$$

where $z\partial_z y=y(1+y)$. By (2) and $[z^k]y^j/(1-z)=\binom{k}{j}$ for all $j\geq0$,

$$
\mathsf{B}_k(x)=[y^k](1+y)^k(1+xy)^{2k-2}(1-xy^2)^2. \tag{4}
$$

Expanding the last factor, the term contributing to $x^d$ with its $i$th power of $xy^2$ has $y$-degree $d+i$, where $0\leq i\leq2$. This yields (1), and terms with $d>k$ vanish. The leading coefficient for $k\geq2$ is $\binom{2k-2}{k}>0$; the constant coefficient is one.

$\square$

## An auxiliary polynomial and a differential identity
Define

$$

H_k(x)=\sum_{d=0}^k h_dx^d,\qquad h_d=\binom{2k}{d}\binom{k+2}{d+2}.

$$

**Lemma 3.** 
$H_k$ has $k$ distinct negative zeros, denoted $r_1<\cdots<r_k<0$.

*Proof.* 
By Leibniz's rule,

$$

\frac1{k!}\frac{\mathrm{d}^k}{\mathrm{d} t^k}\big[t^{k+2}(1+t)^{2k}\big]
=t^2(1+t)^{2k}H_k\!\left(\frac{t}{1+t}\right).

$$

For $0\leq j\leq k$, the $j$th derivative retains zeros at $-1$ and $0$. Inductively, Rolle's theorem gives at least $j$ distinct zeros in $(-1,0)$: between successive interior zeros of the preceding derivative and between the outermost such zeros and the two endpoints. For $j=k$ the map $t\mapsto t/(1+t)$ sends the $k$ interior zeros to distinct negative zeros of $H_k$. Its degree is $k$, so these exhaust its zeros.

$\square$

Put $\theta=x\frac{\mathrm{d}}{\mathrm{d} x}$ and define

$$

 a=k^2-k+4,\quad b=3k^2-13k+2,\quad c=8k^2-4k,\quad D=2k(2k-1)(k+1)(k+2).

$$

For $k\geq2$ and $0\leq d\leq k$, multiply (1) by $D/h_d$. The resulting three terms combine as

$$
\begin{aligned}
&(2k-d)(2k-d-1)(d+2)(d+1)\\
&\quad-2d(2k-d)(d+2)(k-d)+d(d-1)(k-d)(k-d-1)\\
&\quad=ad^2+bd+c.
\end{aligned}
$$

The identity follows by expanding; binomial ratios at the boundary indices agree by the zero convention. Since $\theta x^d=dx^d$, it gives

$$
D\mathsf{B}_k=(a\theta^2+b\theta+c)H_k. \tag{5}
$$

Also $d(d+2)h_d=(2k-d+1)(k-d+1)h_{d-1}$ for $1\leq d\leq k$, so

$$

\theta(\theta+2)H_k=x(\theta-2k)(\theta-k)H_k.

$$

The identity holds also at degrees $0$ and $k+1$, where both corresponding coefficients vanish. Eliminating $\theta^2 H_k$ from (5) gives

$$
D(1-x)\mathsf{B}_k(x)=[c+(2ak^2-c)x]H_k(x)+L_k(x)xH_k'(x), \tag{6}
$$

where

$$
L_k(x)=k^2-11k-6-(3k^3-k+2)x. \tag{7}
$$

## Proof of real-rootedness
By Vieta's identities applied to $H_k(x)/H_k(0)=\prod_i(1-x/r_i)$,

$$
\begin{aligned}
\sum_i\frac{1}{r_i^2}&=\left(\frac{h_1}{h_0}\right)^2-2\frac{h_2}{h_0}\\
&=\frac{k^2(2k^2+9k-3)}{18}.
\end{aligned}
$$

For $k\geq6$, this is at most $7k^4/36<16k^4/81$. Thus $r_i<-9/(4k^2)$ for every $i$. Also $k^2-11k-6\geq-6k$. From (7),

$$

L_k(r_i)>-6k+\frac{9(3k^3-k+2)}{4k^2}
=\frac{3k}{4}-\frac{9}{4k}+\frac{9}{2k^2}>0.

$$

At $x=r_i$, equation (6) reduces to

$$

D(1-r_i)\mathsf{B}_k(r_i)=L_k(r_i)r_iH_k'(r_i).

$$

Since $D>0$, $r_i<0$ and $L_k(r_i)>0$, the sign of $\mathsf{B}_k(r_i)$ is opposite to that of $H_k'(r_i)$. The latter signs alternate because all zeros of $H_k$ are simple; the leading coefficient is positive, so $H_k'(r_k)>0$. Hence $\mathsf{B}_k$ has a zero in each interval $(r_i,r_{i+1})$ and one in $(r_k,0)$, using $\mathsf{B}_k(0)=1$. These are $k$ distinct negative zeros, and the degree of $\mathsf{B}_k$ is $k$. This proves Theorem 1 for all $k\geq6$, and in fact establishes strict alternation of its zeros with those of $H_k$ in this range.

For $k=1,2$, the polynomials are $1$ and $(1+x)^2$, respectively. For $k=3,4,5$, formula (1) gives

$$
\begin{aligned}
\mathsf{B}_3&=1+6x+10x^2+4x^3,\\
\mathsf{B}_4&=1+12x+43x^2+50x^3+15x^4,\\
\mathsf{B}_5&=1+20x+125x^2+288x^3+238x^4+56x^5.
\end{aligned}
$$

The following exact rational values alternate in sign at the strictly decreasing arguments displayed. They certify respectively three, four, and five distinct negative zeros by the intermediate value theorem.
| $k$ | Arguments | Values of $\mathsf{B}_k$ |
|---:|---|---|
| 3 | $0,-1/3,-1,-2$ | $1,-1/27,1,-3$ |
| 4 | $0,-1/4,-1/2,-1,-3$ | $1,-9/256,7/16,-3,217$ |
| 5 | $0,-1/6,-1/3,-1/2,-2,-3$ | $1,-35/1944,64/243,-5/8,173,-1040$ |

This completes the proof of Theorem 1.

## Formal verification
The companion Lean development uses the literal $231$-avoidance condition (three increasing positions with letters $2,3,1$), checked against the restricted-word representation. It proves the original real-rootedness statement and the stronger degree and root-count conclusions from the word definition, not by assuming the coefficient formula. The principal declarations are

- `ShankarBridge.original_conjecture`;
- `ShankarAudit.paper_conjecture`;
- `ShankarAudit.paper_coeff`;
- `ShankarAudit.paper_simple_negative`;
- `ShankarAudit.paper_degree`;
- `ShankarAudit.pattern231_iff_order`;
- `ShankarAudit.avoids231_iff_order`;
- `ShankarAudit.realRooted_iff_splits`;
- `ShankarAudit.paper_splits`;
- `ShankarAudit.paper_strict_interlacing`.

For $k\geq3$ the formalized result includes the degree, the number of real roots counted with multiplicity, their distinctness and negativity, and the absence of nonreal complex roots.

The original twelve-module proof and the extended audit passed on Lean 4.19.0 and Mathlib v4.19.0; see [the extended verification run](https://github.com/CloudNyaa/Math-CO-Shankar-Real-Rootedness/actions/runs/47890045169) at source revision `084b664`. The audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The relative-order $231$ condition is formally equivalent to the literal encoding. For nonzero real polynomials the complex-zero criterion is equivalent to splitting over $\mathbb R$; the paper polynomial splits for every positive $k$. For $k\geq6$, the exported strict-interlacing theorem certifies a zero in each successive gap between ordered auxiliary roots, including the last gap to zero, with exactly $k$ distinct zeros. Native computation is confined to the optional `ShankarDiagnostics` module, outside the main proof dependency tree. Formal verification does not establish historical priority or replace independent human mathematical review.

## References

[1] U. Shankar, *Avoiding patterns with three distinct letters in Canon Permutations*, arXiv:2608.30002v2 (2026). [Original preprint](https://arxiv.org/abs/2608.30002v2).
