# Moving prime support of four reduced corner gaps

Let \(g\) be a sorted positive primitive additive grid of integral roots,
\(a=g_{00}\), and \(Z=g_{22}\). For the four roots \(z_i\) along the
physical corner cross, write \(z_i/a=n_i/d_i>1\) in lowest terms. Put
\[
 c_i=n_i^3-d_i^3=\frac{z_i^3-a^3}{\gcd(z_i,a)^3},\qquad
 S_i=\{p:p\mid c_i\},\qquad S=\bigcup_i S_i .
\]
These supports need no primes from the numerator or denominator of
\(z_i/a\). All statements below use the original physical cross.
[Exact Eisenstein factorization](../lean/WholeSquareXiaoHesseNumerator.lean)

## Effective bounds with the actual varying support

In \(K=\mathbf Q(\zeta_3)\), put \(L_j=n-\zeta_3^j d\) for a reduced
ratio \(q=n/d>1\). The Eisenstein factors satisfy
\[
 L_0L_1L_2=n^3-d^3,\qquad
 x=-\zeta_3 L_1/L_0,\quad \bar x=-\zeta_3^2 L_2/L_0,\quad x+\bar x=1 .
\]
Both terms are units outside the places over the rational support of
the reduced gap. From \(r=L_1/L_0\) one recovers
\(d/n=(r-1)/(r-\zeta_3)\). The homogeneous coordinates
\([r-1:r-\zeta_3]\) increase the bound for the logarithmic height by at
most \(\log 2\). At each finite place the coefficients are integral,
and at the infinite place the triangle inequality gives the factor 2.
Multiplying \(r\) by a root of unity preserves height. Thus any
height bound \(E(S_i)\) for \(x\) gives \(h(q_i)\le E(S_i)+\log 2\).
[Factorization and linear relation](../lean/WholeSquareXiaoHesseNumerator.lean)

For a rational support \(T\), use all prime ideals of \(K\) above it.
Let \(\tau\) be the number of these ideals, \(P\) their largest norm,
and \(P_*\) their third largest norm counted by ideals, or 1 for
\(\tau\le2\). Set \(\log^* v=\max(1,\log v)\) and
\[
 {\cal R}=\prod_{\mathfrak p}\log N\mathfrak p
   = \prod_{p\ \mathrm{inert}}(2\log p)
     \prod_{p\ \mathrm{split}}(\log p)^2
     \prod_{p=3}\log p .
\]
The field has class number one and unit rank zero, so \({\cal R}\)
is the exact regulator. A generator of a prime ideal has height
\(\tfrac12\log N\mathfrak p\), making the generator-height product
\(\Theta=2^{-\tau}{\cal R}\). The coefficients of the equation
are 1. For \(\tau>0\) the following explicit estimates can be
minimized separately for each \(S_i\):
\[
\begin{aligned}
 F_{\rm GY}(T)&=16^{4\tau+12}2^{\tau+20}\,\frac{P}{\log P}\,{\cal R},\\
 F_1(T)&=(\tau+1)^5(16e)^{4\tau+7}2^{2\tau+7}\,
 \frac{P_*}{\log^*P_*}
 \left(1+\frac{\log^*\log P}{\log^*P_*}\right){\cal R},\\
 F_2(T)&=16c(\tau+1)\,\frac{P_*}{\log^*P_*}\,\Theta\,
            \max\bigl(\log(c(\tau+1)P_*),\log^*\Theta\bigr),\\
 c&=2(\tau+1)\log^*(2\tau)(32e)^{3\tau+5}.
\end{aligned}
\]
These are respectively Győry–Yu Theorem 2 and Győry Theorems 1 and 2.
One can also include Le Fourn's two bounds. For at most two finite
places the bound has the form \(c(2,\tau+1){\cal R}\log^*{\cal R}\,\pi/2\),
with his explicitly cited constant. For the empty support the terms
are roots of unity and the height bound is zero. Taking \(E\) to be the minimum of the applicable
bounds preserves the height estimate. In particular a bound on the
third largest ideal norm alone leaves the regulator in the estimate.
[Győry, formulas (2.2), (2.4), (2.6) and Lemma 1](https://arxiv.org/abs/1901.11289) · [Le Fourn, Theorem 1.4](https://arxiv.org/abs/1812.06306)

## The threshold with the common denominator

Primitivity gives \(a=\operatorname{lcm}_i d_i\). Put
\(O=(\prod_i d_i)/a\ge1\). By additivity at the far corner,
\[
 Z^3+a^3=g_{02}^3+g_{20}^3,\qquad
 Z O < 2^{1/3}\prod_i H(q_i),\quad H(q_i)=\max(n_i,d_i).
\]
In fact \(Z<2^{1/3}a\max(q_1,q_3)\), with \(q_1=g_{02}/a\)
and \(q_3=g_{20}/a\) at zero-based indices. Multiplying by \(O\)
uses each denominator exactly once and \(\max(q_1,q_3)\le\prod q_i\). In particular
\(v_p(O)=\sum_i v_p(d_i)-\max_i v_p(d_i)\), and \(p\in S_i\) implies
\(p\nmid d_i\) by coprimality. A prime occurring in at least three
of the gap supports therefore contributes zero to the overlap.
This gives a bound for the common denominator and four ratios
together, retaining their actual overlap. Consequently
\[
 \log Z+\log O<\tfrac{13}{3}\log 2+\sum_i E(S_i).
\]
The precise sufficient budget is any fixed \(\epsilon>0\) and \(B\)
such that \(\sum_i E(S_i)-\log O\le(1-\epsilon)\log Z+B\).
Then \(Z<\exp((B+(13/3)\log 2)/\epsilon)\). An estimate at
coefficient one alone gives no height cutoff. This implication
applies across the original Hesse branches, including \(t=1\).
[Common denominator and overlap](../lean/WholeSquareFibreJointBudget.lean) · [Logarithmic cutoff](../lean/WholeSquareMovingGapSupport.lean)

## A bound in terms of just the product of rational prime logarithms

Write \(W(T)=\prod_{p\in T}\max(1,\log p)\). A uniform constant cap
\(W(S)\le W_0\) gives \(p\le\exp(W_0)\) for every \(p\in S\).
With the untruncated product \(\prod\log p\), replace \(W_0\) by
\(W_0/\log 2\). Conversely a bound on the largest prime immediately
bounds \(W\). Thus a constant log-product cap permits finitely many
supports and gives effective height. It is also possible to let
the bound grow with the grid.

In fact for every fixed \(0<\eta<1\), the class satisfying
\[
 \max_i W(S_i)\le\tfrac12(1-\eta)^2(\log\log Z)^2
 \tag{1}
\]
has an effective height cutoff. This is a sufficient threshold for
this method. A cap on the union product implies it, and the per-gap
minimum and actual denominator overlap can improve it. To see the coefficient, let \(L=\log P_*\).
Three ideals with norm at least \(P_*\) either lie over two rational
primes, one split, or over three distinct rational primes. In the first
case their rational logarithms are at least \(L,L/2\). In the second
case they are each at least \(L/2\). Hence
\[
 L\le \max(\sqrt{2W},\,2W^{1/3}),\qquad \log P\le 2W .
\]
The maximum is \(\sqrt{2W}\) for \(W\ge8\). The remaining factors in
\(F_1\) cost only a fixed power of \(W\). Explicitly, let
\[
 a_0=\log\log3,\quad
 A=3+\frac{10/3+8\log(16e)+5\log2}{a_0},\qquad
 C=2\cdot 3^5(16e)^{15}2^{12}.
\]
Indeed \(s=|T|\le 1+\log W/a_0\),
\(\tau\le2s\), \({\cal R}\le 2^s W^2\), and
\((\tau+1)^5\le 3^5 W^{10/(3a_0)}\).
Also \(1+\log^*\log P\le2W\). Substituting these into \(F_1\)
gives \(E(T)\le C W^A\exp(\max(\sqrt{2W},2W^{1/3}))\).
For \(u=\log\log Z\ge1\), (1) now implies
\[
 \sum_i E(S_i)\le 4Ce^4(1+u)^{2A}e^{(1-\eta)u}.
\]
Choose an explicit \(U\ge1\) with \(U+1\ge 2A/\eta\) and
\(4Ce^4(1+U)^{2A}e^{-\eta U}\le 1/2\). The expression decreases
from \(U\) onwards and one can find such a \(U\) by a finite search.
Then \(u\ge U\) would give \(\sum_i E(S_i)\le\tfrac12\log Z\),
and the joint cutoff gives \(Z<2^{26/3}\).
Thus \(\max(\exp(\exp U),2^{26/3})\) bounds the whole slice.
In an unbounded family of full grids the support necessarily exceeds
(1) from some height onward, for every fixed \(\eta>0\).
[Checked single-, two- and three-prime product comparisons](../lean/WholeSquareMovingGapSupport.lean)

## Counting and the limits of the current arithmetic

For a fixed \(T\) the pairs \((x,\bar x)\) lie in the graph of
conjugation on the \(S\)-unit group of \(K\), a group of rank \(\tau\).
Beukers–Schlickewei gives at most \(2^{8(\tau+1)}\) such pairs.
The linear-fractional inverse gives the same count for the ratios.
The four ratios determine the primitive grid, so for a given union
\(S\) there are at most \(2^{32(\tau+1)}\) grids. A bound on \(|S|\)
therefore gives a uniform count **per support**.
[Beukers–Schlickewei, Theorem 1.1](https://doi.org/10.4064/aa-78-2-189-199) · [Checked counting transfer](../lean/WholeSquareMovingGapSupport.lean)

Even four simultaneous ratios with common denominator one can have
bounded support cardinality and unbounded heights. Take \(q_i=n^i\)
for \(1\le i\le4\) and let \(n=M m\), with \(M\) divisible by all
primes \(\le36\). Each \(n^{3i}-1\) divides \(n^{36}-1\).
The fundamental lemma of the sieve gives arbitrarily large \(m\)
for which \((Mm)^{36}-1\) has no prime divisor below \(m^\theta\),
for a fixed sufficiently small \(\theta>0\). The small primes
dividing \(M\) have no roots in this polynomial congruence. At every
other prime there are at most 36 roots. The squarefree moduli
counts have error \(O(\rho(d))\) for \(\rho(d)\) multiplicative,
so the total error to level \(X^{1/2}\) in \(1\le m\le X\) is
\(O(X^{1/2}(\log X)^{35})\), negligible for the lower sieve.
Use a sifting bound \(X^\theta\) at that level. The total number
of prime factors, including multiplicity, is bounded because
\((Mm)^{36}-1\le M^{36}m^{36}\). These are four corner ratios
without the four remaining cube equations. The example isolates
the limit of the support count and common-denominator inputs.
[Fundamental lemma of the sieve, Lemma 17](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

The singleton support case has a separate exclusion for actual grids.
Each positive reduced gap exceeds one. If all four are powers of the
same prime, Bugeaud–Shorey's uniqueness for primitive positive pairs
forces their ratios to coincide. On either physical axis the two
ratios are strictly ordered. This uses the special prime-power
classification and does not provide a general rank-only height bound.
[Uniqueness for primitive prime-power gaps](prime_power_gaps_exclusion.md)

For a single reduced pair the prime cost is \(p<3n_i^2\),
by \((n_i-d_i)(n_i^2+n_i d_i+d_i^2)\). The total radical
divides \(\prod_i c_i<Z^{12}\), which gives a sum-of-logs cap
\(12\log Z\). Neither bound gives the scale of (1). For example,
even a single large split prime in the numerical budget carries
two equal ideal norms and its regulator already includes
\((\log p)^2\). This tests the inequalities and does not assert
that this singleton occurs on a full grid. The existing determinant
cancellation controls captured valuations and gives a lower
height bound for the remainder. It supplies no upper bound for
the third ideal norm or the regulator of these four actual reduced
gaps. Even if the third ideal norm were bounded, the factor
\({\cal R}(1+\log^*\log P)\) remains in \(F_1\). With such a bound
on the third norm, \({\cal R}=o(\log Z/\log\log Z)\) on each gap
would suffice because \(P\le9Z^4\), and the number of smaller ideals
would also be bounded. The branching orders describe how a prime can enter a gap,
with \(3\) the only ramified rational prime of \(K\). They give no
uniform restriction on which split primes occur. Deriving (1), or
the exact overlap-adjusted budget, from the full grid remains open.
[Prime cost in Lean](../lean/WholeSquareMovingGapSupport.lean) · [Determinant cancellation and remainder](WholeSquareAffineMinorResidual.md)

## Two reduced gaps on a common axis

A common constant cap \(P_0\) on the largest prime of just the
two corner gaps in the first physical row, or of just the two
in the first column, suffices for qualitative finiteness of
primitive grids. The choice may vary with the grid. The effective
unit estimate over the fixed places above \(p\le P_0\) gives a
computable finite menu for the two ratios. For each pair \(b,c\)
in the row menu, normalize the first row to \(1,b,c\). Each row
offset \(T\) then has \(T+1,T+b^3,T+c^3\) all cubes. Their
weighted product is a cube, giving the existing genus-two fibre
\[
 Y^3=(T+1)(T+b^3)(T+c^3)^2 .
\]
It has three distinct finite branch values and ramification at
infinity when \(1<b<c\). Faltings gives a finite set of offsets
for each row. This is enough for the finite union over menus,
and primitive normalization is injective. For a first column,
transpose. The effective part stops at the two ratio menus.
The supplied genus-two finiteness theorem gives existence of a
height bound without a computed cutoff. A perpendicular choice
of two gaps fixes a rectangle, leaving two free offsets, so this
one-row mechanism requires a same-axis pair.
[Existing genus-two fibre and normalization](../lean/WholeSquareProjectiveUniform.lean) · [Finite-menu transfer on either axis](../lean/WholeSquareMovingGapSupport.lean)

## Lean scope

The kernel checks the overlap-adjusted cutoff, the prime-logarithm
comparisons including the third-norm threshold, the constant-product
cutoff, the count transfer over a fixed support, and the same-axis
finite-menu transfer. The number-field unit-equation bounds, the
polynomial estimate for their constants, the sieve, and the genus-two
rational-point finiteness input are supplied by the written argument.
[Pinned audit](../evidence/WholeSquareMovingGapSupport.kernel.log)
