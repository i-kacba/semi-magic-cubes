# Eighteen physical pairs, six gaps and the saturated scale

Work on a sorted primitive full grid in the branch \(Q=t^3>Z^3\),
where \(Q=b/\gcd(b,B)\) is the Hesse excess, \(Z=g_{22}\), and
\(L=kt^3\) for \(k=1\) or \(2\). Write \(a=g_{00}\),
\(W=Z^3-a^3\) for the full cube width, and \(\omega=Z-a\)
for the ordinary root width. Let \(d_x^3\) be the weight at the
physical cell \(x\). The \(d_x\) are pairwise coprime and multiply
to \(t\). [Saturation and exact coordinate reduction](WholeSquareXiaoHesseFermat.md)

## All eighteen pairs on physical lines

Write \(A_x\) for the product of the four physical arms of \(x\).
The exact coordinate gcd is
\[
 C_x=\gcd(t,g_x)=\prod_{y\notin\operatorname{arms}(x)}d_y,\qquad
 C_x A_x=t,\qquad \prod_x C_x=t^5.
\]
Every prime of an arm weight is a unit at \(x\) by the complementary
unit theorem. The other weights divide \(g_x\) by the incidence
charge. Thus \(A_x\) is the reduced denominator of \(g_x/t\).
For a pair \(p=\{x,y\}\) on a common line let \(L_p\) be the product
on the union of their arm sets. Pairwise coprimality makes it the
least common multiple of \(A_x,A_y\). Both scaled roots are integers,
so \(t\mid (g_y-g_x)L_p\). Counting each weight in all eighteen
unions gives
\[
 \prod_p L_p=t^{14}.
\]
The product of the complementary factors \(t/L_p\) is \(t^4\).
Each complementary factor divides the corresponding positive
ordinary difference. Hence \(t^4\mid J\), where \(J\) is the original
eighteen-step product. [Pair incidence and integer divisibility](../lean/WholeSquareXiaoHesseWidth.lean)

If \(6W<t^3\), then \(t^3\le kt^3\le3Z^3=3a^3+3W\)
gives \(t<2a\). For \(x<y\) on a line,
\(W\ge(g_y-g_x)g_y^2\) and \(t^2\le4g_y^2\).
Consequently \(t^3\le4W L_p\) for every pair. Multiplication and
cancellation give \(t^{20}\le(4W)^9\). The other range has
\(W\ge t^3/6>Z^3/6\) and \(W<Z^3\), and gives
\(t^{20}\le (t^3)^9\le(6W)^9\). Together the branches prove
\[
                         t^{20}\le(6W)^9 .
\]
[All-pair width theorem](../lean/WholeSquareXiaoHesseWidth.lean)

## A stronger separation from the ordinary determinant

Write \(D=\det g>0\) and \(\Delta\) for the product of the six
cube gaps. Every determinant monomial is a permutation transversal.
For each weight location \(x\), every transversal contains a cell
nonattacking with \(x\), whose root is divisible by \(d_x\).
Since the weights are coprime, \(t\) divides every monomial and
\(t\mid D\). Each axis gives \(t^3\) in its three gaps, so
\(t^6\mid\Delta\). [Determinant and gap divisibility](../lean/WholeSquareXiaoHesseWidth.lean)

The checked analytic estimate is \(729a^{15}D\le62\Delta\), and the
six-gap span bound is \(1024\Delta<W^6\). In the narrow range,
\(D\ge t\) and \(2a>t\), so
\[
                    729t^{16}<1984 W^6 .
\]
In the comparable range \(6W\ge t^3\) as above. In particular
\(t^{16}\le(6W)^6\) on the whole branch. The narrow estimate rules
out unbounded scales with \(W=O(t^{8/3-\varepsilon})\) for fixed
\(\varepsilon>0\), and bounds the positive integer \(D/t\) when
\(W\le C t^{8/3}\). It leaves widths between the \(t^{8/3}\) and
\(t^3\) scales. If keeping the outer widths \(V,H\) separately, the
arithmetic–geometric mean bound \(16\Delta\le V^3H^3\) also gives
a lower bound on their product at scales with \(a\) comparable to \(t\).
[Determinant estimate](../lean/RootDeterminantUpper.lean) · [Six-gap span](../lean/SixGapBounds.lean) · [Narrow theorem](../lean/WholeSquareXiaoHesseWidth.lean)

For the six original physical rows and columns, every prime of \(t\)
sees both a unit and a nonunit root on each line. At its weight
location the pivot and complementary rectangle are nonunits and
the four arms are units, giving the assertion on every line.
Thus both the gcd of roots and the gcd of ordinary differences
on each of these six lines are coprime to \(t\). The factor \(t^4\)
in their product of eighteen ordinary differences is recorded
on individual pairs. There is no common line factor at those primes.

## Comparison with the exact quotient of the six-gap square

Keep \(K=\operatorname{minor}(g)\), \(D=\det g\), and the original
eighteen-step product \(J\). Define
\[
 N=\frac{\Delta^2}{\gcd(\Delta^2,3^{18}(KD)^2J)}.
\]
The ordinary quartic estimates give
\(\Delta^2>16 Z^8 (KD)^2 J\), using the positive product
of the eighteen steps and \(4KD<g_{11}g_{12}^2g_{21}^2\).
Hence \(3^{18}N>16Z^8\).
[Quartic comparison](WholeSquareQuarticCofactor.md)

With the exact integral quotients
\(\delta=\Delta/t^6,\ D_0=D/t,\ J_0=J/t^4\), the common \(t^6\)
cancels from numerator and gcd:
\[
 N=\frac{t^6\delta^2}{\gcd(t^6\delta^2,3^{18}K^2D_0^2J_0)}.
\tag{1}
\]
In particular \(N\le\Delta^2/t^6<W^{12}/(2^{20}t^6)\).
In the narrow range there is also a lower bound involving \(W\).
The determinant estimate, \(K Z^4<\omega^6\), and \(J\le\omega^{18}\)
give
\[
 N>\frac{729^2a^{30}Z^8}{62^2\,3^{18}\omega^{30}}.
\]
Using \(W\ge a^2\omega\) and \(a>t/2\) yields
\[
 N W^{30}>\frac{729^2}{62^2\,3^{18}\,2^{98}}\,t^{98}.
\tag{2}
\]
Thus a uniform upper bound \(N\le Ct^8\) would force
\(W\gg_C t^3\) even in the narrow range. An upper bound
\(N\le Ct^{8-\varepsilon}\) would bound \(t\) outright, by
\(t^3\le3Z^3\) and the quartic floor.
[Mixed minor width](../lean/WholeSquareAffineMinorResidual.lean)

## The remaining global comparison

At width of order \(t^3\), the upper bound from (1) can be of order
\(t^{30}\) while the lower bound is of order \(t^8\). The incidence
scales provide the exact \(t^6\) cancellation. Closing with this
quotient would require the joint estimate
\[
 \gcd(t^6\delta^2,3^{18}K^2D_0^2J_0)
     \ \ge\ C^{-1}t^{\varepsilon-2}\delta^2
\]
on the actual normalized six gaps and eighteen steps. The six
primitive physical lines leave this estimate in their joint
residue relations and the determinant, beyond their individual
line contents.

The bounded \(D_0\) window gives another concrete global question.
Each transversal product, divided by \(t\), is
\(T_\sigma^3 B_\sigma\) in the exact arm normalization. Hence
\(D_0\) is the signed difference of the sums of these two triples.
They have the same product and the same sum of cubes. Since
\(x^3\equiv x\pmod 6\) for integral \(x\), their trace difference
satisfies \(6\mid D_0\). This written refinement gives
\(4374t^{16}<1984W^6\) in the narrow range. Controlling
the positive integer pairs of triples at a fixed trace difference
with the actual nine-cell incidence would address that window.
No uniform bound for the joint residue comparison or the
comparable-width branch is obtained here.
[Transversal product form](WholeSquareXiaoHessePrimePower.md)
