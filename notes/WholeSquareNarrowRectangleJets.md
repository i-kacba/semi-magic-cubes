# Integral rectangle corrections near the constant grid

Let \(m=g_{00}\) be the least root, \(Z=g_{22}\) the greatest,
\(W=Z-m\), and \(H=Z^3-m^3\). For a completed rectangle at \(m\),
write its other roots as \(m+x,m+y,m+w\). Set
\(d=x+y-w\), \(P=xy\), and \(q=(m+x)^2+(m+y)^2-m^2-(m+w)^2\).
The exponent \(2/3\) for \(W\) in the earlier mixed determinant argument
comes from \(8957952m^{16}<5H^6\). The new estimate for \(8W\le m\) is

\[
  8957952m^{16}+180m^{10}H^2<5H^6.
\]

It increases the lower bound on the sixth power of the cube span across
the whole narrow range and keeps the exponent \(2/3\) for \(W\). In cube-span units
the extra term has size at least a constant times \(m^{46/3}\), using
the original bound on \(H^6\).
[Earlier estimate](WholeSquareNarrowSpan.md) · [Lean](../lean/WholeSquareNarrowRectangleJets.lean)

## The integer correction

Expanding the rectangle gives the exact quotient by \(3m\),

\[
 u=\frac{w^3-x^3-y^3}{3m}=md-2xy+2(x+y)d-d^2.
\]

Put \(b=2xy-d(x+y)\). The next correction to \(dw\) is

\[
 E=dw-2u=b-q,\qquad
 3E(b+q)=3d^2(x-y)^2+d^4.
\]

For a positive sorted rectangle, \(d\) is a positive multiple of six,
\(q>0\), and \(q,b\) are even. If \(4(x+y)\le m\), then
\(md<2xy\) and \(2b>3xy\). Thus \(E\) is positive and at least two.
Since \(b^2-q^2\ge 4b-4\), and \(xy\ge4\), the exact identity yields

\[
 15m^4 < 12m^2P(x-y)^2+16P^3.
\]

This holds for each completed rectangle at the least root, including
the three such rectangles when only the centre is omitted. In particular
\(4P^3\le3m^4\) forces \(m^2<4P(x-y)^2\).

## The joint loss

Write the two pairs of adjacent cube gaps as \((u,r)\), \((v,s)\), and let
\(U=u+r\), \(V=v+s\), and \(L=1024(urU)(vsV)\). The three squared
imbalances \((U-V)^2,(u-r)^2,(v-s)^2\) each subtract from the same
bound \(H^6\) on \(L\), with coefficient \(H^4\). Adding the three
inequalities and using \(2(u-v)=(U-V)+(u-r)-(v-s)\) gives

\[
 9L\le H^4(9H^2-4(u-v)^2).
\]

The full integer mixed determinant is positive and divisible by 36, so
\(8957952m^{16}<5L\). For the inner diagonal let \(x=g_{10}-m\) and
\(y=g_{01}-m\). Factoring \(u-v=g_{10}^3-g_{01}^3\) yields

\[
 8957952m^{16}< 5H^6-20m^4H^4(x-y)^2.
\]

The outer diagonal gives a separate bound with \(g_{20}-g_{02}\) and
\(5(H^2-9m^4(g_{20}-g_{02})^2)^3\) on the right.

To make the inner loss unconditional in the narrow range, first suppose
\(50000H^6\le10001\cdot8957952m^{16}\). The two within-axis bounds
then give \(100(u-r),100(v-s)\le H\), so \(100(u+v)\le51H\).
The first ordinary steps satisfy \(36m^4P\le(u+v)^2\). The numerical
shell bound consequently gives \(4P^3\le3m^4\), and the rectangle
correction forces \(9m^6<H^2(x-y)^2\). Substitution into the inner
diagonal bound gives the additional \(180m^{10}H^2\) term. Outside this
shell, \(8W\le m\) gives \(H\le m^3\), and the excess over the first
term already pays for the same correction.

## The eighth-root comparison

For the centre-missing chart all eight exterior roots determine
\(d_{22},d_{21},d_{12}\), where
\(d_{ij}=g_{i0}+g_{0j}-m-g_{ij}\). Write \(T=d_{22}\),
\(N=d_{21}d_{12}\), and \(B=T/\gcd(T,N)\). In a completion
\(Td_{11}-N\) is the same positive mixed determinant \(K\), and
\(\gcd(T,N)\) divides it. The bounds \(ZK<1460T^3\) and
\(ZT<2(g_{20}-m)(g_{02}-m)\) therefore give, when \(2Z\le3m\),

\[
 Z^3<5840 B\big((g_{20}-m)(g_{02}-m)\big)^2.
\]

This excludes a ninth integral root when the eight exterior roots
violate the strict inequality. A bounded \(B\) would improve the
width exponent to \(3/4\) in this branch. More generally
\(B\ll m^\eta\) for \(\eta<1/3\) would give exponent \((3-\eta)/4\).
The exact second correction needs only a completed rectangle. The
joint estimate needs the integral central mixed difference to make
\(K\) a positive multiple of 36. A uniform saving for \(B\), a larger
unconditional width exponent, and a constant relative gap remain open.
[Earlier shallow estimate](../lean/WholeSquareShallowMixed.lean) · [Kernel audit and source hash](../evidence/WholeSquareNarrowRectangleJets.kernel.log)
