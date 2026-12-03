# The exact six-gap numerator and its off-scale primes

Let \(g\) be a sorted positive primitive full grid. Use \(\Delta\)
for the product of the six axial cube gaps, \(J\) for the product
of the eighteen ordinary spacings, \(D=\det g\), and
\(K=\operatorname{minor}(g)\). These are positive integers. The
quotient under discussion is
\[
 N=\frac{\Delta^2}{\gcd(\Delta^2,3^{18}(KD)^2J)} .
\]
The two ordinary quartic estimates yield
\(3^{18}N>16Z^8\), where \(Z=g_{22}\). Hence a uniform
upper bound with exponent strictly below eight in \(Z\) would give a numerical height
cutoff. [Quartic comparison](WholeSquareQuarticCofactor.md)

## Exact reduction and the off-scale deficit

In the saturated Hesse branch the checked divisibilities are
\(t^6\mid\Delta,\ t\mid D,\ t^4\mid J\). Set
\(\delta=\Delta/t^6,\ D_0=D/t,\ J_0=J/t^4\).
The reduced numerator is exactly
\[
 N=\frac{t^6\delta^2}{\gcd(t^6\delta^2,3^{18}(KD_0)^2J_0)}.
\tag{1}
\]
At \(t=1\) these normalized quantities are the originals and (1)
holds without any Hesse hypothesis. In particular this covers
\(Q=1\) as well as a grid where no saturated scale has been removed.
For any prime \(p\),
\[
 \nu_p(N)=
 \big[6\nu_p(t)+2\nu_p(\delta)-18\nu_p(3)
       -2\nu_p(K)-2\nu_p(D_0)-\nu_p(J_0)\big]_+ .
\tag{2}
\]
Outside \(t\), the first term vanishes and the three normalized
valuations agree with the raw valuations. At \(t=1\) this applies
to every prime. [Full-grid cancellation and valuations](../lean/WholeSquareXiaoHesseNumerator.lean)

There is an alternative exact numerator that identifies the off-scale
source on the actual eighteen pairs. For each pair \(x<y\) on a
physical line, use \(g_x^2+g_xg_y+g_y^2\) as its quadratic factor.
Let \(R\) be the product of these eighteen factors. Each axial gap
is read on three parallel lines, so \(\Delta^3=JR\). Consequently
\[
 N=\operatorname{num}\!\left(\frac{R}{3^{18}(KD)^2\Delta}\right)
   =\frac{R}{\gcd(R,3^{18}(KD)^2\Delta)} .
\tag{3}
\]
Thus outside \(t\) the numerator is controlled by the exact deficit
\[
 [\nu_p(R)-\nu_p(\Delta)-2\nu_p(KD)-18\nu_p(3)]_+ .
\]
This makes the competing quadratic factors and determinant terms
explicit without a Hesse estimate.
[Arithmetic of the norm numerator](../lean/WholeSquareXiaoHesseNumerator.lean)

## Why reordering transversals gives the same Hesse quotient

A permutation of physical rows and columns sends the matching
\(\sigma\) to \(\kappa\sigma\rho^{-1}\). Its parity changes by
a single common sign. Two different matchings are disjoint
exactly when their relative permutation has no fixed point.
In size three this is a three-cycle. Hence every collection
of three disjoint transversals is one of the two parity triples.
Transposition sends \(\sigma\) to
\(\sigma^{-1}\), which preserves parity. Thus any relabeling
of the six original lines permutes the transversal score triples
or exchanges them. The products \(M\) of all nine roots and the
common cubed-score trace \(S\) are invariant. Dividing a triple
by any pivot score also preserves its homogeneous Hesse parameter
\(s=S/M\). The reduced denominator \(b\) is therefore fixed.

The stripped product \(P\) is invariant even when the frame
exchanges the two families and changes the order of stripping.
At a prime \(p\), at most one raw crossed row and at most one raw
crossed column can have all roots divisible by \(p\). If two
crossed rows vanished, then the common sum would vanish and the
column balances would force the third row to vanish too, against
primitivity. The column argument is identical. If either family
has no nonunit line, its content stays a unit in either order.
If both have a nonunit line, let \(a,b\) be the two minimum
off-intersection depths and \(c\) the depth at their intersection.
The two orders remove respectively
\[
 \min(a,c)+\min(b,c-\min(a,c))
 =\min(a+b,c)
 =\min(b,c)+\min(a,c-\min(b,c)).
\]
This is the depth of \(P\) in both cases. Permuting within a family
leaves each gcd product unchanged. Consequently \(B=M/P^3\) and
\(Q=P^3/\gcd(P^3,L)=b/\gcd(b,B)\) stay fixed as well. A second
choice of marking or a physical relabeling cannot supply
additional prime powers of \(Q\). A different arrangement or
new Hesse points would require an independent full-grid lift.
[Two stripping orders in Lean](../lean/WholeSquareXiaoHesseNumerator.lean) · [Hesse excess identity](WholeSquareXiaoHesseDenominator.md)

## A full local obstruction with smooth Hesse fibre

Take the following root residues modulo \(31\).
\[
 \begin{pmatrix}1&11&17\\25&24&22\\4&6&8\end{pmatrix}.
\]
The residues of the cubes in the first two rows are
\((1,29,15)\), and those in the third row are \((2,30,16)\).
All roots are units, and the roots on the first and second rows
in each column have different residues. Both \(K\) and \(D\) are
units. The common transversal sum is \(17^3\bmod31\),
and \(S^3-27M^3\) is a unit. Lean checks these residue facts.
[Residue certificate](../lean/WholeSquareXiaoHesseNumerator.lean)

For \(h=31^e,\ e\ge1\), write \(b=(1,29,15)\) and set the
exact cube values to
\[
 b_c+\mathbf1_{r=2}+h(\mathbf1_{r=1}-1/3).
\]
They are additive and all transversal sums are 46. The chosen root
residues lift by Hensel at every cell. Five axial gaps are units
and the gap between the first two rows has depth \(e\). Every
ordinary root spacing is a unit. Indeed the pair spanning the
colliding rows has different root residues in every column, and
all other pairs have different cube residues. Thus (2) gives
exactly \(2e\) for the local numerator valuation. Since 46 has a
unit cube root locally, dividing the roots by it gives common sum one.
To prescribe a sum \(kt^3\) for \(k\in\{1,2\}\), choose an integer
\(t\) whose residue cubes to \(46/k\) and add \((kt^3-46)/3\) to
each cube value before lifting. For \(k=2\) the residue condition follows
from \(4^3\equiv 2\pmod{31}\). The gap depths and all unit tests
persist. For the arithmetic normalization \(t=1\)
there is no cancellation at any prime. Both the Hesse denominator
and the discriminant are units at this whole local family.

The same obstruction occurs at arbitrarily new primes. Over the
splitting field of the cube roots of the six entries \(b_c,b_c+1\)
and of 46, choose the branches given by the residue control at 31.
All required differences of root residues, both determinants and
the Hesse discriminant are nonzero algebraic numbers because they
are nonzero at that reduction. Chebotarev gives arbitrarily large completely split primes.
Outside the finite set of primes
dividing their norms, every completely split prime supplies the
same control. At each such prime \(p\), replace \(h\) by \(p^e\) and
lift all nine roots. This argument concerns full local solutions,
including the ninth cube equation. It gives no global integral
grid or archimedean lower estimate on a particular global \(N\).
[Comparable all-gap local lifts](WholeSquareFaceNormChartMinimum.md#local-checks-at-full-depth)

## A different sufficient hypothesis on the actual grid

Fix a finite set of rational primes \(S_0\). At the original corner
\(a=g_{00}\), consider the four axial roots
\(z\in\{g_{01},g_{02},g_{10},g_{20}\}\). Write \(a/z=A/B\)
in lowest terms. A sufficient hypothesis is that the prime
support of each reduced cube gap
\[
                      B^3-A^3
        =\frac{z^3-a^3}{\gcd(z,a)^3}
\]
lies in \(S_0\). This places a joint support restriction on the
four gaps from a single physical cross.

To obtain an effective bound, let \(\zeta\) be a primitive cube
root of unity and put \(L_j=B-\zeta^j A\) for \(j=0,1,2\).
Their product is the reduced cube gap and
\(L_0+\zeta L_1+\zeta^2 L_2=0\). All three are units outside the
primes over \(S_0\) in the fixed field \(\mathbb Q(\zeta)\).
Dividing by \(L_0\) gives a two-variable unit equation with
right-hand side one. Its effective solution bounds the height
of \(r=L_1/L_0\), hence of \(A/B=(r-1)/(r-\zeta)\),
and gives a common height cap \(H\) for the four ratios \(z/a\).

In the scale that clears these four denominators, additivity makes
the remaining four cubes integral. Their roots are rational and hence
integral in that scale. Primitivity fixes the original
scale. The checked four-axis argument gives \(Z^3<2H^{12}\).
Using \(\Delta<Z^{18}\) and \(N\le\Delta^2\) gives
\[
                           N<(2H^{12})^{12}.
\]
This applies to both the saturated branch and \(t=1\), with no
Hesse input. The one-gap local family places a fresh prime on
the reduced gap from \(g_{00}\) to \(g_{10}\), because both roots
are units there. It therefore rules out obtaining the fixed
support from the available local Hesse or frame conditions.
Uniform support of these four actual reduced gaps, or a
different global restriction of comparable force, remains open.
[Effective unit equation bound](https://doi.org/10.4064/aa-74-1-67-80) · [Checked four-axis bound for the numerator](../lean/WholeSquareXiaoHesseNumerator.lean)
