# A height bound from the affine mixed-minor divisibility

Let \(g\) be a sorted positive integral cube grid, \(m=g_{00}\), \(Z=g_{22}\). Write \(Z-m=DN\) with \(D>0\). When the entire grid is written \(g_{ij}=m+Dh_{ij}\), this is \(N=h_{22}\) and \(h_{00}=0\). Let \(K\) be the positive determinant of the \(2\times2\) adjacent mixed-difference matrix, and let \(\Delta\) be the product of the six axial cube gaps. The archimedean estimate takes a supplied positive constant \(C\) and divisibility \(D^6\mid CK\). It yields
\[
 Z^4 < 38\,C\,N^6.
\]
In particular \(Z^2<7\,C\,N^3\) for integral \(C>0\). More precisely any nonnegative \(B\) with \(B^2\ge38C\) gives \(Z^2<BN^3\). [Lean](../lean/WholeSquareAffineMinorHeight.lean)

## The two height ranges

The six-gap span estimate gives \(1024\Delta\le(Z^3-m^3)^6\). If \(Z\le2m\), factoring the cube span gives \(Z^3-m^3=(Z-m)(Z^2+Zm+m^2)\le7m^2 DN\). The mixed-minor estimate is \(243m^{16}K<5\Delta\), and positivity and divisibility give \(D^6\le CK\). Therefore
\[
 1024\cdot243\,m^{16}D^6 < 5C(7m^2DN)^6.
\]
Cancel \(m^{12}D^6\), use \(Z^4\le16m^4\), and compare \(16\cdot5\cdot7^6<38\cdot1024\cdot243\). [Six-gap span estimate](../lean/SixGapBounds.lean) · [Mixed-minor estimate](../lean/WholeSquareMixedMinor.lean)

For \(Z>2m\), we have \(Z<2DN\). The sum of the four positive adjacent mixed differences is the outer mixed difference \(S=g_{02}+g_{20}-m-Z\), so \(S\le DN\). The product of two diagonal mixed differences is at most \(S^2/4\). In particular \(K\le S^2\le D^2N^2\). The divisibility then gives \(D^4\le CN^2\), so \(Z^4<16CN^6\). [Mixed-difference product bound](../lean/WholeSquareWeightedSpan.lean)

## Primitive full grids

The affine mixed-minor divisibility supplies \(D^6\mid 531441K\) on every primitive full grid for any positive common divisor of the root differences. Taking \(D\) to be their gcd and using \(38\cdot531441\le4494^2\) gives the unconditional bound
\[
 Z^2<4494N^3 .
\]
[Affine mixed-minor divisibility](../lean/WholeSquareAffineMinorCredit.lean)

Both arguments apply across the strict chamber and both ties. A supplied uniform bound on normalized width \(N\) would give an effective finite search over the integral entries. The inequalities establish the three-halves-power height bound as a function of \(N\). [Kernel replay](../evidence/WholeSquareAffineMinorHeight.kernel.log)
