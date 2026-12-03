# The selected crossing and the prescribed centre

Let \(g\) be a positive sorted primitive integer grid with additive
cubes. Write \(Z=g_{22}\), \(k=A_{\rm id}\), and \(d_i,e_j\) for the
full row and column contents. Set \(c_{ij}=g_{ij}/(d_i e_j)\). In the
transversal-width factorization, \(w_{ij}=o_i o'_j\) and
\(P=\prod_i o_i\prod_j o'_j\), so \(k=P c_{00}c_{11}c_{22}\).
Let \(H=g_{02}^3-g_{00}^3\), \(V=g_{20}^3-g_{00}^3\). On **every**
marking, with \(S=(d_i/o_i)(e_j/o'_j)\), the exact identity is
\[
                   (K_hK_vS^3)w_{ij}^3=HV.
\]
At the crossing chosen by one_crossing, the same indices retain
\(w_{ij}^3\le k\), the mixed-difference divisibility, the sixth-power
estimate and \(Z^4<kK_hK_vS^3\). In particular
\(HV/k\le K_hK_vS^3\le HV\) there. At fixed \(k\), changing the selected
marking cannot change the degree in \(Z\) of this factor. If both raw
spans have order \(Z^3\), the surviving factor has order \(Z^6\).
The height argument at this bounded score needs a uniform upper
bound \(HV\ll_k Z^3\) or an independent exclusion of the relevant
configurations.
[Selected inequality](../lean/WholeSquareSelectedCrossing.lean) ·
[Exact identity at the same crossing](../lean/WholeSquareCentreMinor.lean)

## Nine complementary faces

Delete row \(i\) and column \(j\), and denote the two retained row
indices by \(a<b\) and the two retained column indices by \(p<q\).
Define
\[
 D_{ij}=d_a d_b e_p e_q,\qquad A=c_{ap}c_{bq},\qquad B=c_{aq}c_{bp},
 \qquad X_{ij}=(B-A)(B^2+AB+A^2).
\]
Write \(V_i=g_{b0}^3-g_{a0}^3\) and \(H_j=g_{0q}^3-g_{0p}^3\).
Cubed additivity gives
\[
                 D_{ij}^3 X_{ij}=V_iH_j,\qquad
                 K_hK_vS^3=
                 \frac{D_{ij}^3 X_{ij}}{w_{ij}^3 (V_i/V)(H_j/H)}.
\]
The ratio of two fully weighted cube cofactors is exactly
\(V_iH_j/(V_\ell H_m)\). Their difference is
\(V_i(H_j-H_m)+H_m(V_i-V_\ell)\).
The middle marking \((1,1)\) uses both full spans. The four markings
with just one index equal to 1 use one full span and one adjacent
gap. Those five complementary faces omit the centre. The four
exterior markings retain it. On two of them, \((0,0)\) and \((2,2)\),
the diagonal product in the residual face is bounded by \(k\).
The other two multiply the bounded centre by an off-diagonal
residual, which has no cap from \(k\) alone.

In particular, after cancelling full scales on the two diagonal
exterior faces, put \(B_0=c_{01}c_{10}\), \(B_2=c_{12}c_{21}\).
Then
\[
 X_{22}-X_{00}=B_0^3-B_2^3+c_{11}^3(c_{22}^3-c_{00}^3).
\]
The last summand has absolute value at most \(k^3\), since both
\(c_{11}c_{22}\) and \(c_{00}c_{11}\) are at most \(k\). If
\[
 |X_{22}-X_{00}|+k^3 <3\min(B_0,B_2)^2+3\min(B_0,B_2)+1,
\]
the integer cube spacing forces \(B_0=B_2\). The exact gap ratio
compares \(X_{22},X_{00}\) with the moving factor
\((D_{00}/D_{22})^3\), so it supplies no such closeness. Even equality
would give a fixed ratio of the two adjacent transposition scores,
with no bound on their common magnitude from that equality.
[Face identity, ratio and cube spacing](../lean/WholeSquareCentreMinor.lean)

The chart overlap \(\Gamma_{ij}\) divides all four residuals, hence
\(\Gamma_{ij}^6\mid X_{ij}\). On the two diagonal exterior faces
\(\Gamma_{ij}\) is bounded by the corresponding diagonal residuals.
Removing it divides the same cube-gap product in the weighted identity.
The fixed target here is \(A_{\rm id}\), retaining the width product and
the chart overlaps before taking the further projective quotient.
[Residual chart overlap](WholeSquarePrimitiveTransversalCharts.md)

## One prescribed cube and one content check

Let \(M=g_{01}^3+g_{10}^3-g_{00}^3\). On the eight-cell perimeter,
its difference from \(g_{12}^3+g_{21}^3-g_{22}^3\) is the sum of
three perimeter defects. These are the horizontal middle-edge
translation defect, the vertical middle-edge translation defect,
and the corner rectangle defect. Thus the two centre equations
of the strip calculation are identical on an additive perimeter,
before any use of \(g_{11}\) or its integrality. In full-scale
coordinates they impose
\[
 (d_1e_1 c_{11})^3=M,\qquad c_{11}=k/(P c_{00}c_{22}).
\]
[Strip calculation](WholeSquarePolarDiagonal.md) ·
[Exact perimeter difference](../lean/WholeSquareCentreMinor.lean)

This can also be expressed without unknown line scales. Put \(N=g_{00}g_{22}\)
and let \(G_8\) be the gcd of the fourteen opposite products on the perimeter.
A positive completion adds only the four products of the centre \(z\)
with a corner. Thus
\[
 G=\gcd(G_8,z\,\gcd(g_{00},g_{02},g_{20},g_{22})),\qquad
                    N^3 M=k^3 G^6 .
\]
At prescribed \(k\), the quotient \(N^3 M/k^3\) must be a positive
integer sixth power. Its positive sixth root fixes the only possible
\(G\), which must pass the displayed gcd check for \(z=kG^2/N\).
Conversely, for an additive positive perimeter with \(M>0\), this
sixth-power equality gives \(z^3=M\). The rational \(z\) is integral
because its cube is integral. A matching gcd then gives the prescribed
score. The ordered and distinct conditions and primitivity can be
checked on the reconstructed array. The cube test and gcd consistency
are arithmetic conditions involving moving perimeter quantities.
[Exact content update and sixth power](../lean/WholeSquareCentreMinor.lean)

## The eight-cube perimeter and the real comparison

For the known rational perimeter with corners \(1,9;10,12\),
write \(U/d,V'/d\) for the two horizontal side roots and \(X/e,Y/e\)
for the vertical side roots, with reduced fractions. Let \(L=\operatorname{lcm}(d,e)\)
be the least clearing scale, \(a=L/d,\ b=L/e,\ q=\gcd(d,e)\), so
\(L=abq\). Four known opposite products already give
\[
     G_8\mid ab\,\gcd(U,V')\gcd(X,Y),\qquad G_8\le6ab=6L/q.
\]
The cubes of the two numerator gcds divide \(999\) and \(728\),
respectively. Thus those gcds are at most 3 and 2. At the forced
positive real centre \(z>L\), the real score \(12L^2z/G_8^2\)
is larger than \(Lq^2/3\), and any integral completion with score
\(k\) must satisfy \(Lq^2<3k\). This family has both raw spans
exactly proportional to \(Z^3\) with \(Z=12L\). The bounded-identity
constraint excludes its unbounded part even before testing the
centre cube.
[Perimeter and least clearing scale](WholeSquareOuterSlopeDenominators.md) ·
[Four-product bound and score inequality](../lean/WholeSquareCentrePerimeter.lean)

For the real equations alone, assigned positive integral strip
weights and a prescribed centre residual still allow cubic-order
spans. Take six pairwise coprime weights \(r_i,s_i\) of orders
\(n^{7},n^{3},n^{2}\) on each axis. These orders can be realized
with six polynomials \(p n^m+1\), one distinct prime \(p\) per
weight and \(m=7,3,2\) in order on each axis. Any two
polynomials have nonzero resultant, because a common root would give
equality of powers of two distinct primes. Taking \(n\) divisible
by the product of those resultants makes the weights pairwise
coprime. With \(R=\prod r_i,\ C=\prod s_i\), set \(z_i=RC/(r_i s_i)\)
and \(g_{ij}^3=\theta z_i^3+(1-\theta)z_j^3\) for a fixed irrational
\(\theta\in(1/4,3/4)\). These real roots are positive, ordered and
distinct, and have orders \(n^{10},n^{18},n^{20}\) on the diagonal.
All three diagonal residuals are 1 for the assigned row
and column scales \(R/r_i,C/s_j\). Both raw spans are fixed positive
multiples of \(Z^3-z_0^3\), hence have order \(Z^3\). The exponents
also satisfy the earlier real size inequality
\(g_{00}g_{11}Z(g_{12}g_{21})^4<(g_{01}g_{10})^6\) for large \(n\).

This written real comparison has irrational off-diagonal roots.
Its assigned scales therefore do not represent gcds of integer
lines. The exact integer problem retains the moving off-diagonal
residuals and strip weights, and the sixth-power and gcd
constraints. [Earlier real size test and its scope](WholeSquareIdentityBoundary.md)

[Lean 4.33.1 pins, source hashes and kernel axiom output](../evidence/WholeSquareCentreMinor.kernel.log)
