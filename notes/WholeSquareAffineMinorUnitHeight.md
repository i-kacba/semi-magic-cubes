# The unit coefficient in the affine minor height bound

Let \(g\) be a sorted positive integral cube grid and write \(m=g_{00}\), \(Z=g_{22}\), \(W=Z-m=DN\) with \(D>0\). Let \(K\) be the positive adjacent mixed minor, \(S=g_{02}+g_{20}-m-Z\) the outer mixed difference, and \(\Delta\) the product of the six positive axial cube gaps. For every integer \(C>0\) such that \(D^6\mid CK\),
\[
 Z^4<CN^6.
\]
[Parametric Lean proof](../lean/WholeSquareAffineMinorUnitHeight.lean)

## Large relative width

When \(16m\le11Z\), we have \(5Z\le16W\). The exact outer rectangle inequality used in the normalized rectangle height proof is \(8ZS<5W^2\). Its proof uses order, positivity and the additive cube equation. Together with \(4K\le S^2\) and \(D^6\le CK\), this gives
\[
 256Z^2D^6\le256CZ^2K\le C(8ZS)^2<25CW^4.
\]
Multiply by \(W^2\) and use \(25Z^2\le256W^2\) to obtain \(Z^4D^6<CW^6\). [Rectangle proof](../lean/WholeSquareRectangleWidth.lean) · [Minor bound](../lean/WholeSquareWeightedSpan.lean)

## Small relative width

When \(11Z\le16m\), we have \(121(Z^2+Zm+m^2)\le553m^2\) and \((11Z)^4\le(16m)^4\). Thus
\[
 1024\cdot121^6\Delta
 \le (121(Z^3-m^3))^6\le (553m^2W)^6.
\]
The mixed-minor magnitude bound and \(D^6\le CK\) give \(243m^{16}D^6<5C\Delta\). Combining these estimates yields
\[
 1024\cdot243\cdot11^{16}m^{12}Z^4D^6
 < 5\cdot553^6\cdot16^4\,C m^{12} W^6.
\]
The integer coefficients on the two sides are \(11433763181412387965952\) and \(9371319027168093470720\), respectively. Canceling the positive factors proves the strict bound. [Gap-span estimate](../lean/SixGapBounds.lean) · [Minor magnitude](../lean/WholeSquareMixedMinor.lean)

## Primitive full grids

For any positive common divisor \(D\) of the root differences, the exact mixed-minor divisibility gives \(D^6\mid K\) on a primitive full grid. Taking \(C=1\) yields
\[
 Z^2<N^3=\frac{(Z-m)^3}{D^3}.
\]
This covers the strict chamber and both ties. A uniform bound on normalized width would still be needed to obtain an absolute height through this estimate. [Exact divisibility](../lean/WholeSquareAffineMinorExact.lean) · [Grid transfer](../lean/WholeSquareAffineMinorUnitGrid.lean) · [Parametric audit](../evidence/WholeSquareAffineMinorUnitHeight.kernel.log) · [Grid audit](../evidence/WholeSquareAffineMinorUnitGrid.kernel.log)
