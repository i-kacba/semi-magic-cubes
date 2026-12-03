# Resultant of the ordinary parity cubics

Let \(E_i,O_i\) be the ordinary sums of the three even and the three odd
transversals of the root grid. The two monic cubics have the same quadratic
coefficient because each parity partitions the nine cells.
The ordinary pencil already gives the difference of the
cubics and its evaluation at each even root. The Hesse phase resultant
uses products of roots on each transversal and an Eisenstein norm.
[Ordinary pencil](../lean/WholeSquareOrdinaryTransversals.lean) · [Hesse comparison](WholeSquareHessePhaseResultant.md)

## Factorization and content

Write \(a,b,c,d\) for the adjacent mixed root differences in row order,
\(S=a+b+c+d\), \(K=ad-bc\), and \(B=bcS\). With the sign convention
\(\mathcal R=\prod_{i,j}(O_j-E_i)\), the nine factors form the table
\[
  \begin{pmatrix}
  d & a & S\\
  -(a+c)&-(c+d)&b\\
  -(a+b)&-(b+d)&c
  \end{pmatrix}.
\]
Thus
\[
 \mathcal R
 =\prod_i\bigl(K(O_2-E_i)+B\bigr)
 =adS\, b(a+c)(c+d)\, c(a+b)(b+d).
\]
The three factors grouped by \(i\) are the three cubic evaluations of the
linear difference between the parity cubics. With \(3r=\sum g_{ij}\),
let \(x_i=E_i-r\) and \(A=K(O_2-r)+B\). The expression in the centered
symmetric coefficients is
\[
 \mathcal R=A^3+AK^2\sum_{i<j}x_ix_j-K^3x_0x_1x_2.
\]
Every factor of the physical product has absolute value at most \(S<Z\)
on the sorted positive locus, so \(0<\mathcal R<Z^9\). The cancellation
of the leading powers in the polynomial variable gives a resultant of
total degree nine in the roots. [Factorization and height](../lean/WholeSquareOrdinaryResultantBudget.lean)

If \(K=hk\), \(B=hb_0\) and \(\gcd(k,b_0)=1\), the common pencil content
contributes the factor \(h^3\) in
\(\mathcal R=h^3\prod_i(k(O_2-E_i)+b_0)\). A prime of \(k\) is absent
from that last product. The common divisor of all nine individual
differences is the gcd of \(a,b,c,d\), which is a separate content. If
all six sums agree modulo \(q\), then \(q^2\mid K\) and \(q\mid D\).
Indeed the mixed matrix has all entries divisible by \(q\), while the
root array is additive modulo \(q\) and has determinant zero there.
For \(q=p^s\), if \(v_p(\Delta)\le6s\) and \(v_p(J)\ge6s\), those
determinant credits already make \(v_p(N_1)=0\). The latter step bound
holds on a binary phase modulo \(p^s\). [Content credits](../lean/WholeSquareOrdinaryResultantBudget.lean) · [Binary step count](../lean/WholeSquareBinaryReadouts.lean)

## Local obstructions

For any \(s>0\), use the same integer cube values
\(1+13^s(3i+j)\) in two exact \(\mathbb Z_{13}\) grids. One grid reduces
to the binary permutation pattern with 3 on the diagonal and 1
off it. Its even counts of phase 3 are \((3,0,0)\), and its odd counts
are \((1,1,1)\). The second grid reduces to
\[
 \begin{pmatrix}1&1&1\\1&3&3^2\\1&3^2&3\end{pmatrix}
 \pmod{13}.
\]
In each grid all nine cross-parity differences, \(K\), and \(D\) are
units. The six gap valuations sum to \(6s\) and the weight
\((KD)^2J\) has valuation \(6s\), leaving the full \(6s\) numerator
deficiency. The three-phase frame also has both centered parity
products units. These constructions use the unit-derivative Hensel
theorem in the local field. For the binary permutation profile the odd
parity is constant modulo the phase power, which is the branch treated
by the previous energy carrier. The raw resultant and its primitive
quotient can have valuation zero on that branch. [Local unit models](../lean/WholeSquareOrdinaryResultantBudget.lean) · [Binary alternatives](../lean/WholeSquareBinaryReadouts.lean)

For the binary profiles with a cross-parity match of depth \(s\), the
same \(p^s\) divides a factor of \(\mathcal R\). The data request up to
\(3s\) in a squared carrier when \(v_p(\Delta)=v_p(J)=6s\) and \(K,D\)
are units. Multiplying all comparisons gives a degree-nine integer.
The local unit examples also show the limited coverage of common
content, the primitive linear slope, and the two centered products.
The earlier nonunit control at 31 also has every cross difference and
both determinants units. For a unit single collision of depth \(s\)
in the cubic carrier family, at most one ordinary root step shares
the phase across the colliding pair. Only that step can have positive
depth, at most \(s\), so the remaining local requirement in a squared
carrier is at least \(\lceil s/2\rceil\).
The full-rank evaluation certificate for that family is the prior
obstruction for a fixed degree-at-most-three polynomial of the roots.
[Nonunit control](../lean/WholeSquareOrdinaryTransversalsLocal.lean) · [Single-collision certificate and hypotheses](WholeSquareCubicCarrier.md)

## Sharp global criterion

For an actual sorted integer grid write
\[
 e_p=\max\{0,v_p(\Delta)-v_p(K)-v_p(D)-\lfloor v_p(J)/2\rfloor\}.
\]
Lean constructs \(H=\prod_p p^{e_p}\) and checks that
\(N_1\mid V^2\) if and only if \(H\mid V\) for nonzero integers \(V\).
This is a single divisor with the optimal exponents. For an existing
nonzero reading \(V\), the least positive supplementary multiplier is
\(H/\gcd(H,V)\), since \(N_1\mid(VW)^2\) is equivalent to that quotient
dividing \(W\). Multiplying all readings can include powers unnecessary
for that condition.

On the sorted locus \(H>4Z^4\). A uniform estimate \(H^n\le BZ^e\)
with positive integer \(n\) and \(e<4n\) would give
\(4^nZ^{4n-e}<B\). The upper estimate must include the profiles missed
by the ordinary resultant.

For partial coverage, put \(R=N_1/\gcd(N_1,V^2)\). The available
lower bound gives \(16Z^8<V^2R\). A joint estimate
\(V^2R\le BZ^e\) for a nonzero \(V\) and an integer \(0\le e<8\)
would give \(16Z^{8-e}<B\). This allows \(V\) to depend on the grid
and retains the exact cost of the missing prime powers.
A bound for this joint quantity on the full primitive rational locus
requires a global input beyond the local constructions and the
factorization. [Exact carrier and cutoff](../lean/WholeSquareOrdinaryResultantBudget.lean)
