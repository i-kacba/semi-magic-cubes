# Denominator of the positive score-sum ratio

For positive cubed scores \(A,X,Z\) with \(X\ne Z\), write
\[
r(A,X,Z)=\frac{X(A+X)}{Z(A+Z)},\qquad d(A,X,Z)=\operatorname{den}r(A,X,Z).
\]
The physical parameter uses \(A=a^3,\ X=x^3,\ Z=z^3\) and \(A<X<Z\).
Its uniform denominator cap remains open. The estimates below describe
which separation and divisibility conditions a cap would require.
[Finiteness at fixed parameter](../lean/WholeSquareScoreSumRatio.lean)

## What changing the marking can achieve

The identity
\[
r-1=\frac{(X-Z)(A+X+Z)}{Z(A+Z)}
\]
and the rational inequality \(d\,|r-1|\ge1\) give
\[
Z\le3|X-Z|\,d
\]
uniformly for either orientation and any positive pivot. If \(X\le2Z\)
the ratio of the two sum factors is at most three. If \(X>2Z\), then
\(Z<|X-Z|\) and \(d\ge1\). On the physical orientation \(X<Z\) the
constant improves to two. In particular a cap \(d\le D\) in the physical
orientation would force \(Z-X\ge Z/(2D)\).

For a complete grid let \(m\) and \(Z_{\rm root}\) be the smallest and
largest roots. Every cubed score is between \(m^9\) and \(Z_{\rm root}^9\).
Thus for every nontrivial marking on the same grid, regardless of pivot
or orientation,
\[
 m^9\le 3(Z_{\rm root}^9-m^9)\,d .
\]
If one marking has \(d\le D\), it follows that
\((m/Z_{\rm root})^9\le3D/(1+3D)\). A bounded adaptive minimum therefore
requires uniform separation of the two extreme roots in relative terms.
[Full-grid estimate](../lean/WholeSquareScoreSumProfile.lean)

On reversal the reduced denominator is exactly the original numerator,
\(d(A,Z,X)=r(A,X,Z)d(A,X,Z)\). For \(X\le Z\),
\[
r(A,X,Z)-\left(\frac XZ\right)^2
=\frac{AX(Z-X)}{Z^2(A+Z)}\ge0.
\]
Consequently a cap on the reversed denominator along a sequence with
unbounded original denominator requires \(X/Z\to0\). Controlling the
reversed denominator gives a finite parameter menu if one also has a
positive lower bound on \(X/Z\). The direct finiteness criterion uses
the physical orientation \(0<r<1\). [Lean inequalities](../lean/WholeSquareScoreSumDenominator.lean)

## Both parities can have large denominators

On the existing fixed-offset table with row offsets \((0,10,35)\) and
column offsets \((0,2,7)\), add \(T\) to each cubed entry. Its six
transversal products of cube values share the leading two terms
\(T^3+54T^2\). For \(T\ge84\) they are distinct, each is at least \(T^3\),
and their total span is \(245T+2940\le280T\). Thus
\[
                T^2\le840\,d(A,X,Z)
\]
for any ordered selection of distinct scores \(X,Z\) and any positive
pivot \(A\). This includes both directions on both parities, and every
finite collection of such positive-sum markings. For positive integral
\(T\), the cells \(T,T+2\) cannot both have positive rational cube
roots. A rational cube root of an integer is integral, and distinct
positive integer cubes differ by at least seven. On the subsequence
\(T=n^3\), their root ratio is irrational as well, so no common rescaling
gives two rational roots. This control uses the full additive table
of rational cube values. [Previous fixed-offset control](WholeSquareParityDirectionHeight.md)
· [Lean table and denominator bound](../lean/WholeSquareScoreSumProfile.lean)

The same table has \(\Delta=612500\). The two earlier physical spectral
parameters have magnitude \(2450000/(225T+2100)^2\) and
\(2450000/(120T+2940)^2\). Their reduced numerators are nonzero, so each
denominator also satisfies \(T^2\le840d\). Thus the minimum over the new
parameter and both earlier physical spectral parameters grows on the
same table. [Integrated minimum on primitive grids](../lean/WholeSquareScoreSingleDenominator.lean)
· [Spectral bounds in Lean](../lean/WholeSquareScoreSumProfile.lean)

The profile obstruction also persists if all six root scores are
rational. Use two rational pairs \(w^3-b^3=v^3-d^3=7\) and put
\[
  U=(w/2)^3,\quad B=b^3,\quad W=(v/2)^3,\quad D=d^3.
\]
Take \(D<B<1\) close to one, with \(D>8B-7\) and
\(D>7B/(8-B)\). These inequalities are possible in every sufficiently
small interval below one. The gap-seven rational points are dense in
the real positive branch, by the existing elliptic group argument.
The Lean transfer states this density as the explicit input
\( \texttt{GapSevenDensity}\). [Gap-seven density input](single_gap_limits.md)

The six cubed scores in order are
\((UD,BW,D,B,W,U)\). This comes from six rational root products
\(((w/2)d,b(v/2),d,b,v/2,w/2)\). The determinant relation
\((1-U)(1-D)=(1-B)(1-W)\) gives the common trace, and the common
product follows directly. The second symmetric sum difference is
\((BW-UD)(1-U)(1-D)>0\). Every score lies in \((1-2\epsilon,1)\) if
\(B,D>1-\epsilon\). The denominator inequality therefore exceeds any
prescribed cutoff simultaneously on all nontrivial markings as
\(\epsilon\) tends to zero. The ratio is scale invariant, so one may
clear the six root-score denominators and divide by their common gcd.
These profiles still have to pass the simultaneous four-cube lift
before they give a grid with nine rational roots.
[Lean transfer](../lean/WholeSquareScoreSumProfile.lean)
· [Exact four-cube lift](WholeSquareFibreArithmetic.md)

## Exact cancellation on integral scores

For positive integer root scores \((a,x,z)\), divide by their common
gcd and then write the second and third normalized scores as \(gu,gv\).
The normalized pivot, still denoted by \(a\), is coprime to \(g\), and
\(u,v\) are coprime. Assume \(u<v\) and put
\[
L=a^3+g^3u^3,\qquad M=a^3+g^3v^3 .
\]
The common factor \(g^3\) in the original ratio cancels. There are exactly
three additional cancellation factors, and
\[
d=
\frac{v^3 M}{\gcd(u^3,M)\,\gcd(v^3,L)\,\gcd(L,v^3-u^3)} .
\]
Indeed \(\gcd(L,M)\) is coprime to \(uv\), since a prime common to
\(u,L,M\) would divide \(a,g\) or \(u,v\). It is also coprime to \(g\),
so its value is \(\gcd(L,v^3-u^3)\). The two cross cancellations are
coprime to each other and to this last factor.

The two positive integer factors of the reduced denominator are
\[
\frac{v^3}{\gcd(v^3,L)},\qquad
\frac{M}{\gcd(u^3,M)\gcd(L,v^3-u^3)} .
\]
A uniform cap requires simultaneous saturation in these two separate
terms. There is also unavoidable content. In raw units set
\(h=\gcd(a,x,z)\). The divisor
\(\{\gcd(a,z)/h\}^6\) survives in the denominator, since its normalized
base is coprime to both numerator factors. Likewise
\(\{\gcd(a,x)/h\}^6\) survives in the numerator. In the physical orientation
any cap \(d\le D\) therefore bounds both residual shared factors by
\(D^{1/6}\). The content tests apply to the shared grid cells in these
pairs, after their contribution to \(h\) is removed.
[Lean gcd and retained content](../lean/WholeSquareScoreSumDenominator.lean)

On full rational lifts, a sufficient next input would be a uniform
bound for the product of the two displayed saturation terms on a
usable marking in \(0<r<1\). Any such input must rule out the near-flat
profile regime or use the simultaneous four-cube lift there. Positivity,
the balance equations and even rational root scores alone allow that
regime. [Full rational lift criterion](WholeSquareFibreArithmetic.md)

The two pinned Lean 4.33.1 checks in the original environment printed 29 axiom reports
with only subsets of `propext`, `Classical.choice`, and
`Quot.sound`. The gap-seven density input is explicit in the
rational-profile theorem. [Arithmetic audit](../evidence/WholeSquareScoreSumDenominator.kernel.log)
· [Profile audit](../evidence/WholeSquareScoreSumProfile.kernel.log)
