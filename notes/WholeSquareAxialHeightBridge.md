# Ratio height on the rational gap group

Let \(D\ne0\) and use the actual Mathlib group on the short Weierstrass model
\[
 E_D\colon Y^2=X^3-432D^2.
\]
Write \(C=36D\). The affine point \((X,Y)\) has \(X\ne0\) and decodes to \(x=(Y-C)/(6X)\), \(y=(Y+C)/(6X)\), with \(y^3-x^3=D\). Conversely an affine gap pair gives the point \(X=12D/(y-x)\), \(Y=36D(x+y)/(y-x)\). Its ratio is \([Y-C:Y+C]=[x:y]\). At the identity the ratio is \([1:1]\). The primitive representative uses the reduced numerator and denominator of the ratio when its second coordinate is nonzero and \((1,0)\) otherwise. Every integral representative is a nonzero integer multiple of this representative, by Bézout. [Coordinate and primitive-representative proofs](../lean/WholeSquareAxialHeightBridge.lean)

## Doubling and the limit

Put \(F(a,b)=a(a^3-2b^3)\). The actual group sum \(P+P\) has ratio \([F(b,a):F(a,b)]\) from a representative \([a:b]\) of \(P\). For affine \(Y\ne0\), the slope in Mathlib's group law is \(m=3X^2/(2Y)\), and \(Y(2P)=m(3X-m^2)-Y\). The two homogeneous forms at \((Y-C,Y+C)\) equal the coordinates at \(2P\) multiplied by \(-8Y^3\). For affine \(Y=0\) the group law gives the identity, and both forms are \(3C^4\). The identity itself gives two equal nonzero forms. This proves the formula without relying on equality of rational quotients across a pole. [Existing group law arithmetic](../lean/ExclusiveDiagonalReduction.lean) · [Duplication bridge](../lean/WholeSquareAxialHeightBridge.lean)

For \(H(P)=\max(|a|,|b|)\) in primitive coordinates, the checked duplication constants give
\[
 H(P)^4/6 \le H(2P)\le 3H(P)^4 .
\]
They apply to all points, including the identity. The normalized sequence
\[
 q(P)=\lim_{n\to\infty}4^{-n}\log H([2^n]P)
\]
exists unconditionally. Consecutive terms differ by at most \(4^{-n-1}\log6\), a summable geometric series. The limit satisfies \(q(2P)=4q(P)\) and
\[
 \log H(P)-\tfrac13\log6\le q(P)\le\log H(P)+\tfrac13\log3 .
\]
[Form constants and finite telescoping](../lean/WholeSquareAxialSecantHeight.lean) · [Group orbit and convergence](../lean/WholeSquareAxialHeightBridge.lean)

## Both height inputs on every positive edge

If \(D=d m^3\) for positive integers \(d,m\) with \(d\) cube-free, any nonidentity point gives \(b^3-a^3=d u^3\) with \(u\in\mathbb Q^\times\). The denominator of \(u^3=(b^3-a^3)/d\) divides \(d\). Since the reduced denominator is \(\operatorname{den}(u)^3\), cube-freeness forces \(u\in\mathbb Z\). Hence \(d\mid b^3-a^3\) and \(d\le 2H(P)^3\). This handles all signs and includes points whose affine gap coordinates have denominators. In particular
\[
 q(P)\ge \tfrac13(\log d-2\log2-\log3).
\]

A marked integral pair \(0<x<y\) has \(y^2<D\) by factoring \(y^3-x^3\). On the reduced twist \(E_d\) it gives the pair \((x/m,y/m)\). The original integral \((x,y)\) represents the same ratio, so \(H(P_{\rm mark})\le y\), even if neither divided coordinate is integral. Thus \(H(P_{\rm mark})^2<D\). Every positive integral edge, horizontal or vertical, satisfies this bound. The two window theorems compare \(q(P_{\rm mark})\) to \(5q(Q)/3\) for **each** nonidentity rational \(Q\) on the same reduced twist, using either the original gap \(D\) or the measured primitive \(H(P_{\rm mark})\). [Integral edge spacing](../lean/AxialGapSearch.lean) · [Both bounds and their window transfer](../lean/WholeSquareAxialHeightBridge.lean)

## Polarization and formal scope

The companion comparison identifies the normalized ratio limit with (q=3\widehat h), for the convention (\widehat h=\frac12\lim 4^{-n}h(X([2^n]P))). It uses the projective Möbius map ([Y-C:Y+C]) and the equation (Y^2=X^3-432D^2) to compare the two coordinate heights. [Projective comparison and abscissa limit](../lean/WholeSquareAxialPolarization.lean)

The bridge proves the transfer from a fixed-twist bounded upper parallelogram defect to the exact law for (q). The companion proof checks the symmetric abscissa map on the actual group and supplies this defect, including the identity and the two tangent cases. The resulting bilinear pairing and Gram form apply directly to the marked-point relation budget. [Polarization and formal scope](WholeSquareAxialPolarization.md) · [Original bridge audit](../evidence/WholeSquareAxialHeightBridge.kernel.log)
