# Quadratic interpolation on six common-sum triples

The common-support condition prevents the six triples from projecting onto one conic in any pair of matched root coordinates. There is an explicit integer determinant whose only factor beyond coordinate Vandermondes is a signed mixed quadratic moment. This gives a test for a determinant argument and a precise conditional height cutoff.

## Matched coordinates

Use the unique intersections of the two three-line partitions. In row-major order write their nine roots as

\[
\begin{pmatrix}
x_0 & z_2 & y_1\\
y_2 & x_1 & z_0\\
z_1 & y_0 & x_2
\end{pmatrix}.
\]

The row triples, after ordering by coordinate name, are the even permutations of the level indices in \((x_i,y_j,z_k)\), and the column triples are the odd ones. Each root therefore occurs in the same coordinate in both degree-three zero cycles. In particular every sum of univariate functions of the three coordinates has the same value on the two cycles. The complete system is \(x_i^3+y_j^3+z_k^3=S\) for distinct \(i,j,k\). Subtracting two equations which exchange \(i,j\) and fix \(k\) gives \(y_i^3-x_i^3=V_{xy}\), independent of \(i\). Likewise for the other coordinate pairs. Each offset is nonzero for distinct roots, and one relabelling makes all three blocks increasingly ordered. This uses all six triples and no repeated root. [Trade reconstruction](../lean/WholeSquareTrades.lean) · [Matched model](../lean/WholeSquareMatchedProjection.lean)

## The projection determinant

Project to \(x,y\). The six points are \((x_i,y_j)\) for \(i\ne j\). Let \(D_{xy}\) be the determinant of their evaluation matrix for the basis \(1,x,x^2,y,y^2,xy\), listing first \((i,j)=(0,1),(1,2),(2,0)\), then \((0,2),(1,0),(2,1)\). Define

\[
V(x)=(x_1-x_0)(x_2-x_0)(x_2-x_1),\qquad
A_{xy}=(x_1-x_0)(y_2-y_0)-(x_2-x_0)(y_1-y_0).
\]

Subtract each of the first three rows from its matched row in the second block. The lower-left block becomes zero. The lower-right block has rows \((y_{i-1}-y_{i+1})(1,y_{i-1}+y_{i+1},x_i)\) with subscripts modulo three. Their product of prefactors is \(-V(y)\), and the determinant of the remaining block is \(A_{xy}\). Thus

\[
D_{xy}=-V(x)V(y)A_{xy}.
\]

The even-minus-odd mixed moment of the two cycles is \(A_{xy}\). The translated-cube secant inequality gives \(A_{xy}\ne0\), reversing the roles of the axes for a negative cube offset. The same applies to \(y,z\) and \(z,x\). This exhibits the missing rank in quadratic interpolation of the projected six points and excludes every conic in those coordinates, even over an extension field of characteristic zero. In a linear-sum grid, the matched blocks are ordinary translates and \(A_{xy}=0\). [Block determinant and quadratic kernel](../lean/WholeSquareMatchedProjection.lean) · [Secant inequality](../lean/WholeSquareSecantArea.lean)

## The arithmetic that would close this test

For \(U=x_2-x_0\) and \(V=y_2-y_0\), the strict bound \(0<|A_{xy}|<UV\) holds. The determinant itself satisfies \(|D_{xy}|<U^4V^4/16\) by the two Vandermonde bounds. Any integer divisor \(m\) of the normalized determinant \(D_{xy}/(V(x)V(y))\) consequently has \(m<UV<Z^2\) if \(m>0\), with \(Z\) the largest root. Thus a divisor reaching the span product in even one projection would be a contradiction. A uniform credit \(S\le C m\) in one of the three projections would imply \(Z<C\), using \(Z^3\le S\). More generally a uniform lower credit \(m\ge cS^{2/3+\epsilon}\) would imply \(S^\epsilon<1/c\). A determinant covering that instead forces these particular six points onto one common projected conic also contradicts the exact rank calculation.

The missing estimate is a bound involving the **matched** six points, after removing the Vandermonde factors. The mere integer divisibility of \(D_{xy}\) cannot credit the coordinate differences twice. The signed test is to take the three blocks from both partitions, form the three mixed moments, and account for the additional divisibility in one of them beyond its coordinate Vandermondes. No estimate at the required scale has been found. [Divisor and height cutoffs](../lean/WholeSquareMatchedProjection.lean)

## Why raw point counts do not close the problem

In the projective surface \(x^3+y^3+z^3=S w^3\), an integer triple has \(w=1\) and height at most \(S^{1/3}\). Classical determinant bounds count points in a prescribed height box, or cover them by auxiliary curves. This setup would further need a statement placing the six specified matched points jointly on one conic in a root coordinate projection, or yielding the normalized determinant credit above. Bounds on individual point counts do not impose this incidence. [Heath-Brown, *The density of rational points on curves and surfaces*](https://annals.math.princeton.edu/2002/155-2/p06) · [Earlier cubic-surface comparison](WholeSquareCrossedTaxicab.md)

There is an elementary count in the affine chart: for each \(x\), every unordered pair \(y,z>0\) contributes a positive divisor \(d=y+z\) of \(S-x^3\). The product \(yz=(d^3-(S-x^3))/(3d)\) recovers the unordered pair. This bounds the number of triples with specified least coordinate by \(\tau(S-x^3)\), hence the total by \(O_\epsilon(S^{1/3+\epsilon})\). The divisor function estimate is classical and still grows with \(S\).

Indeed no absolute bound on the number of disjoint representations is possible. Fix a rational sum with one positive distinct triple, for example \(S=36\) from \(1,2,3\). On a coordinate section retaining one root \(a\) of a known triple, the other pair is a positive nontorsion rational point of the elliptic curve \(u^3+v^3=S-a^3\). On the Mordell model, $X=12D/(u+v)$ and $Y=36D(u-v)/(u+v)$, where $D=S-a^3$. A positive distinct pair has $X>0$ and $0<|Y|<36D$. The good-prime argument restricts torsion orders to divisors of six. The 2-torsion has $Y=0$, the real affine 3-torsion has $|Y|=36D$, and rational 6-torsion would give a rational cube root of four. The real elliptic curve is connected, so the non-torsion point gives density in the positive real arc. A finite set of forbidden roots removes only finitely many pairs. First retain \(a\) and choose a new root \(b\) outside that set. Then retain \(b\) and choose its other roots outside the same set. This yields a whole new triple disjoint from any previously chosen finite support. Iteration gives arbitrarily many disjoint triples on the fixed rational surface. Clear all denominators together and divide by the common gcd of the roots; the resulting primitive union gives arbitrarily many disjoint integer triples at a varying common sum. With \(m\) disjoint triples the common integer sum is at least \((3m)^3\), since at least one of the \(3m\) positive distinct roots is at least \(3m\). The construction supplies one partition for the union of any three chosen triples. They show why even counting disjoint triples misses the requirement of a second partition of the *same* support. [Elliptic density](single_gap_limits.md) · [Supply implication in Lean](../lean/WholeSquareMatchedProjection.lean) · [Earlier support counts](WholeSquareTrades.md)
