# Rank-zero exclusion in the signed Heron family

Order the nonzero signed sixth-power-free integers \(d\) by \(|d|\). The
classes forbidden by rank zero on \(E_{16d}:y^2=x^3+16d\) have lower
density **greater than 22.1%** in this family. They have lower density
greater than 21.7% among all signed nonzero integers. This uses the
Bhargava–Elkies–Shnidman (BES) Selmer average in the relevant local families
and an actual mark on the dual curve for every physical grid. The
incoming report's global transfer gives the weaker valid bound \(>4.6\%\).
[BES, Theorems 2, 5 and 7, Proposition 28](https://arxiv.org/abs/1610.05759) · [Published paper](https://doi.org/10.1112/jlms.12271) · [Incoming report, §3](../reviewed/vectors/ranksieve/REPORT.md)

## What ordering by the coefficient changes

Let \(d=2^e n\) with \(0\le e<6\) and \(n\) odd and signed. The signed
sixth-power-free coefficient \(k=\operatorname{sf}_6(16d)\) is
\(2^j n\) with \(j=(e+4)\bmod6\). Thus \(16d=k\) for \(e<2\), and
\(16d=2^6k\) for \(e\ge2\). The inverse sends \(k\) to \(k/16\) if \(j\ge4\)
and to \(4k\) otherwise. This preserves the elliptic curves and their
3-isogenies up to rational isomorphism. It changes their order by size.

For any class property \(\mathcal A\), let \(N_j(Y)\) count its sixth-free
coefficients \(k\) of digit \(j\) with \(|k|\le Y\). The count in Heron
ordering is exactly
\[
 \sum_{j=0}^3 N_j(X/4)+\sum_{j=4}^5N_j(16X).
\]
If the relative densities \(\delta_j\) in the individual coefficient
bands exist, the coefficient-ordered density is \(\sum_j w_j\delta_j\),
where \(w_j=2^{5-j}/63\). The Heron-ordered density is
\(\sum_j w_{(j+2)\bmod6}\delta_j\). Equality holds precisely when the
weighted difference vanishes. For example, the property \(j=0\) has
weight \(32/63\) in the ordinary order and \(8/63\) in the Heron order.

BES Theorem 7 counts all integral \(k\) and its proof identifies a
subset of lower density at least \(199/1000\) on which both isogeny
Selmer groups are trivial. Signed sixth-free integers have density
\(1/\zeta(6)\), by the usual Möbius count. Removing the non-sixth-free
coefficients costs at most \(1-1/\zeta(6)\). The inverse transport takes
all the remaining \(|k|\le X/4\) into \(|d|\le X\). Counting in the
sixth-free \(d\) denominator gives the report's lower bound
\[
 \frac{1-(801/1000)\zeta(6)}4 > \frac{23}{500}.
\]
For the strict inequality one may bound \(\zeta(6)\) above by
\(1+2^{-6}+3^{-6}+\int_3^\infty t^{-6}dt<509/500\).
[BES, proof of Theorem 7](https://arxiv.org/html/1610.05759#S8.SS2)

## Apply the Selmer average after the local change of family

Write \(m_p=\log_3 c_p(\phi_k)\) for the local exponents of the
3-isogeny \(E_k\to E_{-27k}\). BES gives \(m_\infty=-1\) for positive
\(d\) and \(0\) for negative \(d\). At each finite prime \(p\) the
conditional sixth-free mass of valuation \(i=0,\ldots,5\) is
\[
 \frac{(1-p^{-1})p^{-i}}{1-p^{-6}},
\]
with uniform unit residues within each valuation. These factors
are independent for finite sets of places and for the sign. This
follows from the Chinese remainder theorem and the sixth-free
sieve. An infinite exclusion of active primes has a well-defined
density by truncation, since its tail requires divisibility by
\(p^2\), and
\(\sum_{p>M} 2\lfloor X/p^2\rfloor\le 2X\sum_{n>M}n^{-2}\).
[BES, Remarks 3 and 41 and Proposition 28](https://arxiv.org/html/1610.05759)

- At \(2\), Proposition 28 permits a nontrivial ratio only at
  \(v_2(k)=0,2\), corresponding to \(e=2,4\). The odd unit part is
  unchanged. Of its four residues modulo eight, 1 gives the split
  case, 5 the unramified quadratic case and 3, 7 the ramified cases.
  Thus \(m_2=0\) has mass \(58/63\), and \(m_2=\pm1\) each has mass
  \(5/126\).
- At \(3\), multiplication by 16 preserves the valuation and the
  uniform unit law. Reduction at 2 merely removes a sixth power
  and hence leaves the ratio at 3 unchanged. Valuations \(0\)
  through \(5\) have respective weights
  \((243,81,27,9,3,1)/364\). The cases in Proposition 28 give
  \(m_3=-1,0,1,2\) of masses \((27,441,259,1)/728\).
  In units of \(1/728\), the \(+1\) contributions at valuations
  \(0,1,3,4,5\) are \(162,81,12,3,1\), respectively.
- At \(p\ge5\), a nontrivial ratio requires \(p\equiv2\bmod3\) and
  \(v_p(k)=2,4\). Each sign of the ratio exponent has half of the
  active mass
  \[
    q_p=\frac{p^{-2}+p^{-4}}{1+p^{-1}+p^{-2}+p^{-3}+p^{-4}+p^{-5}}.
  \]
  The quadratic character is determined by the unit residue and
  has equally many values of either sign. Here \(q_5=65/1953\).

Keep the primes \(2,3,5\) in the balance calculation. Require
\(m_p=0\) for every \(p\ge11\). The cost of this last condition among
sixth-free keys is less than \(1/40\), since the candidate primes
are a subset of \(11,17,23,\ldots\), and for
\(f(t)=t^{-2}+t^{-4}\),
\[
 \sum_{j\ge0}f(11+6j)\le f(11)+\tfrac16\int_{11}^\infty f(t)dt <\tfrac1{40}.
\]
The tail condition is independent of the retained places. Put
 \(\lambda=m_\infty+m_3\). The probabilities of \(|\lambda|=0,1,2\)
are \(25/52,1/2,1/52\). After adding \(m_2\), put
\[
 B_0=\frac{58}{63}\frac{25}{52}+\frac{5}{126}\frac12,\qquad
 B_1=\frac{58}{63}\frac12+\frac{5}{126}
        \left(2\frac{25}{52}+\frac1{52}\right).
\]
These are respectively the mass of zero and the combined mass
at \(\pm1\). Adding \(m_5\) gives the zero mass
\[
 B=\left(1-\frac{65}{1953}\right)B_0+\frac{65}{3906}B_1 .
\]
Thus the retained family of neutral total ratio has mass at least
\((39/40)B\) in Heron ordering.

For clarity, split the retained family by sign, by the valuation
at \(2\), and by each of \(m_2,m_3,m_5\). Each resulting nonempty
coefficient family in \(k\), with the inactive tail and the
sixth-free restriction, is acceptable in the sense of BES. Its
conditions at large primes include every residue with \(p^2\nmid k\).
Each family is contained in \(T_0\) and the proportionality of
\(|d|\) to \(|k|\) is fixed on it. Thus BES Theorem 5(iv) gives a
first isogeny Selmer average of 2 in each piece even when ordered
by \(|d|\). Any nontrivial group has at least three elements,
giving a lower density of at least \(1/2\) with trivial first group.
The two Selmer groups have equal size on \(T_0\) off the cases of
rational 3-torsion, which have density zero. Indeed rational
3-torsion on either model forces \(k\) or \(-3k\) to be a square,
by the 3-division polynomial. Outside this sparse exception, the
two trivial groups imply rank zero by the isogeny descent
sequence. This yields the explicit lower bound
\[
 \underline\delta_{\mathrm{sf}_6}(\text{excluded})
 \ \ge\ \frac{39}{80}B\ >\ \frac{221}{1000}.
\]
With the ambient signed-integer denominator the bound is
greater than \((221/1000)/\zeta(6)>217/1000\).
[Acceptable families and the stratified average](https://arxiv.org/html/1610.05759#S7.SS4) · [Triviality from the average and the rank-zero argument](https://arxiv.org/html/1610.05759#S8.SS2)

## Exclusion of an actual grid

For a physical square write \(D=dv^6\) with \(v>0\). Select the first
row pair and take \(a,b,c\) to be its three columnwise root
products. Its normalized dual mark has
\[
 X=12H/v^2,\qquad Y=-36N/v^3,\qquad Y^2=X^3-432d .
\]
The signed representative and scale come from the physical grid
model. Positivity gives
\(X>0,\ 3X^3<4Y^2,\ 8Y^2<9X^3\). The equation is nonsingular by
the existing Fermat argument.
[Signed physical model](WholeSquareHeronGlobalMenu.md) · [Dual mark and window](WholeSquareHeronTransversalIsogeny.md)

Here are the external group-law inputs to the torsion exclusion.
Good primes \(p\equiv2\bmod3\) give \(\#E(\mathbb F_p)=p+1\) on
either short Mordell model, by bijectivity of cubing. Prime-to-\(p\)
torsion injects under reduction. Primes \(5\bmod12\), \(2\bmod9\),
and \(1\bmod\ell,\ 2\bmod3\) for \(\ell>3\) then bound the torsion
orders by divisors of six, using Dirichlet. Order two forces \(Y=0\).
Order three on \(Y^2=X^3+b\) requires \(X=0\) or \(X^3=-4b\).
An order-six point makes \(t=X([3]P)\) satisfy \(t^3=-b\), while
\(q=X([2]P)\) must be zero or satisfy \(q^3=-4b\). The nonzero case
requires \((q/t)^3=4\), impossible over \(\mathbb Q\). In the
zero case the doubling law and \(X\ne0\) give \(X^3=8b\).
The strict window excludes all these alternatives. Hence the
dual model has a nontorsion rational mark and \(E_{16d}\) has
positive rank by the rational isogeny.
[Reduction, division polynomials and the group law, Silverman III and VII](https://doi.org/10.1007/978-0-387-09494-6)

## Consequences for class counts and heights

The upper density of the occurring classes is less than \(77.9\%\)
among sixth-free \(d\). For the saturated rank-zero test on raw
integers \(D\), the excluded count is
\(\sum_{v\ge1}E(X/v^6)\), where \(E(Y)\) counts the excluded signed
sixth-free keys up to \(Y\). The terms are disjoint by sixth-power
extraction. Taking any fixed number of terms first and then using
\(\sum_v v^{-6}=\zeta(6)\) gives the same lower bound \(>22.1\%\)
among all raw nonzero integers ordered by \(|D|\). If the class
density has a limit, the raw saturated density has the same limit
by the summable tail bound. These are counts of **parameters**.

For grids the relevant weight of each class is its primitive
fibre size. The written fixed-twist bound \(C^{1+r(d)}\) is an
upper bound for that weight. A rank lower bound filters classes,
while average rank alone gives no uniform bound on the mean of
these exponentials or on the largest occurring class. A locally or
analytically certified upper bound \(r(d)\le1\) would exclude a
class if a universal physical lower bound of at least two were
proved. The side report's rank-two test on \(D\equiv6\bmod9\)
only constrains the residual scale in a rank-one class:
for \(d\equiv6\bmod9\) with \(-3d\) nonsquare, it forces \(3\mid v\).
In that test the three positive paired root products are all \(1\bmod3\),
so \(N=s_1^3-s_1s_2-s_3\equiv17\equiv2\bmod3\). The report's residue
\(16\bmod3\) is a slip and the nonvanishing used in the test still holds.
BES's exact rank-one proportion uses its stated Tate–Shafarevich
hypothesis, while its 3-Selmer rank-one bound gives rank **at most**
one without that hypothesis. Neither supplies a height or
denominator bound for the normalized marks.
[Uniform fixed-twist count](WholeSquareHeronFixedTwist.md) · [BES, Theorem 8 and its proof](https://arxiv.org/html/1610.05759#S8.SS2) · [Incoming report, §1](../reviewed/vectors/ranksieve/REPORT.md)

Lean checks the digit rotation, the cutoff bands, the rational
mass arithmetic and the numerical inequalities. It constructs the
normalized dual mark from a physical square and excludes the
explicit torsion coordinate alternatives. The density sieve,
BES averages and local ratios, the torsion-order and group-law
inputs, and the rank transfer under isogeny are external written
arguments. [Lean](../lean/WholeSquareHeronRankDensity.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronRankDensity.kernel.log)
