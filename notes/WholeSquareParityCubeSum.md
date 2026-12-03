# Cube-sum restrictions on each non-tied parity

Use the Mordell chart \(Y^2=X^3+K^2\) of a distinct parity triple.
If the chosen reference cube is \(A\), put \(p=B-A,\ q=C-A\) for the
other two. The oriented invariant is \(J=\pm\Delta\), and the signed
Vandermonde in this order is \(V=pq(p-q)\). Thus \(D=JV=K/4\).
The earlier argument excludes a cube \(K\) using two distinct positive
Mordell abscissae. One positive abscissa suffices for the additional
exclusion \(K\ne4k^3\) and for the cube-sum construction below.
[Physical parity Mordell charts](../lean/WholeSquareParityMordell.lean)

## The second forbidden cube class

For \(X>0\), the existing Vélu map for \(Y^2=X^3+16D^2\) gives
\[
 U=\frac{X^3+64D^2}{X^2}>0,\qquad
 W=\frac{Y(X^3-128D^2)}{X^3},\qquad W^2=U^3-432D^2.
\]
Set
\[
 u=\frac{36D+W}{6U},\qquad
 v=\frac{36D-W}{6U}.
\]
The two exact identities are \(u^3+v^3=D\) and \(u+v=12D/U\).

If \(K=4k^3\), then \(k\ne0\) on a distinct parity. Scaling
\((X,Y)\) by \((k^2,k^3)\) normalizes \(D\) to \(1\) and keeps
\(X\) positive. Fermat's Last Theorem for exponent three forces
one of \(u,v\) to vanish. The other is \(1\), so \(U=12\).
Hence \(r=X/4\) satisfies \(r^3-3r^2+1=0\). Writing \(r=a/b\) in
lowest terms gives \(a^3-3a^2b+b^3=0\). Its only solution modulo
\(7\) is \((a,b)=(0,0)\), as the affine polynomial has no root and
the homogeneous point with \(b=0\) requires \(a=0\). This contradicts
coprimality. Consequently \(D\) is a noncube, so neither Vélu
summand can vanish on the original Mordell point.
[Vélu map](../lean/WholeSquareNonneutralControl.lean)
· [Modular exclusion and explicit cube sum](../lean/WholeSquareParityCubeSum.lean)

## Obtaining positive summands

For \(D>0\) the displayed Vélu summands are both positive exactly when
\[
 |W|<36D \quad\Longleftrightarrow\quad U^3<1728D^2.
\]
This sign restriction does not follow from \(X>0\). For example
\(D=7,\ X=8,\ Y=36\) gives \(u=-17/38\) and \(v=73/38\).

There is an elementary finite procedure that produces positive
summands for any positive noncube \(D\) once a signed representation
is known. A mixed pair can be written \((a,-ar)\) with \(a>0\),
\(0<r<1\). Its tangent produces the rational pair
\[
 P=\frac{ar(2-r^3)}{1+r^3},\qquad
 Q=\frac{a(1-2r^3)}{1+r^3},\qquad P^3+Q^3=D.
\]
Here \(P>0\). If \(Q=0\) then \(D\) is a cube, and if \(Q>0\)
we are done. Otherwise the new ratio is
\[
 r'=-Q/P=\frac{2r^3-1}{r(2-r^3)},\qquad
 r-r'=\frac{(1-r)(r^4+r^3+3r^2+r+1)}{r(2-r^3)}
       \ \ge\ \frac{1-r}{2}.
\]
As long as the signs remain mixed, \(r\le r_0<1\), so each step
decreases the ratio by at least the fixed positive
\((1-r_0)/2\). Thus a finite number of rational steps produces two
positive summands. This argument uses a decreasing numerical bound,
without elliptic rank or a real-density input. For negative \(D\),
negating the signed pair first gives the assertion for \(|D|\).
For positive noncubes, the positive and signed sum conditions are
therefore equivalent.
[Sign test and finite tangent argument](../lean/WholeSquareParityCubeSum.lean)

## Both parity charts and the ties

For every non-tied parity the construction gives two nonzero rational
cubes summing to the signed \(JV\), and two positive rational cubes
summing to \(|JV|\). The positive summands are unequal: equality
would give \(|JV|=2u^3\), hence \(K=(\pm2u)^3\), already excluded.
Swapping the two remaining reference scores changes the sign of
\(V\), so either parity can be oriented to have \(JV>0\). If both
parities have three distinct cubed scores, apply the construction
independently to both. On either tie the other parity has distinct
scores, by the no-double-tie theorem.

This supplies a per-parity restriction on the physical parameters.
A uniform classification of the varying values \(JV\) that would
exclude all full grids remains open.
[No double tie](../lean/WholeSquareBalancedTrace.lean)
· [Grid conclusions](../lean/WholeSquareParityCubeSum.lean)
· [Lean audit](../evidence/WholeSquareParityCubeSum.kernel.log)
