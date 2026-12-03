# Ordered secants of the six gap cubics

Let \(g_{ij}>0\) be the nine distinct roots in sorted additive coordinates. Given two rows, write \(x_j,y_j\) for the corresponding roots. The three points \(P_j=(x_j,y_j)\) lie on \(y^3-x^3=D>0\). The origin is the flex at infinity and negation interchanges and negates the two affine coordinates. In increasing order of \(x_j\), a signed relation with coefficients \(\pm1\) requires \(P_0=P_1+P_2\). The chord through \(P_1,P_2\) must then contain \((-y_0,-x_0)\), an equation with integer residual
\[
 T=(x_2-x_1)(y_1+x_0)-(y_2-y_1)(x_1+y_0).
\]
Strict convexity of the positive branch rules out three equal signs. In a reflected secant, the reflected mark is necessarily the earliest one. Reversing all signs gives the other unit coefficient vector for the same relation.

For the actual rational point law, the homogeneous transformation is
\[
 [x:y:z]\longmapsto[12Dz:36D(x+y):y-x].
\]
Its determinant is $864D^2$. The affine chord determinant in Weierstrass coordinates, multiplied by the product of the three factors $y_j-x_j$, is therefore $864D^2$ times the Fermat chord determinant. On positive marks the Weierstrass abscissa is $12(x_j^2+x_jy_j+y_j^2)$ and increases strictly with $x_j$. Reflection $(x,y)\mapsto(-y,-x)$ fixes this abscissa and negates the Weierstrass ordinate. Thus all three abscissae remain pairwise distinct for every tested sign pattern. Mathlib's ordinary secant addition formula applies to the two summands, with neither a vertical line, tangency, nor an identity case. Conversely, if the third point lies on that secant, subtracting its curve equation from those of the first two points forces its abscissa to be the third root of the secant polynomial, since the abscissae are distinct.

The Lean theorem `signed_on_grid` applies this criterion to the actual marks $(x_j/m,y_j/m)$ on the curve with gap $d$ when $D=dm^3$. Their reflected secant residual is $T/m^2$, so the test uses the same integer $T$ whether or not the coordinates have denominators. `at_most_two_actual` counts the six curves with these actual marks and explicit unit coefficients. [Rational group law](../lean/WholeSquareAxialSecantActual.lean) · [Grid transfer](../lean/WholeSquareAxialSecantCount.lean) · [Group count](../lean/WholeSquareAxialSecantActualGrid.lean) · [Pinned audit](../evidence/WholeSquareAxialSecantActual.kernel.log)

## At most one secant on each axis

Write \(\delta_j=y_j-x_j\). The two drops \(\delta_0-\delta_1,\delta_1-\delta_2\) are positive. Expanding \(T=0\) gives
\[
 \frac{\delta_1-\delta_2}{\delta_0-\delta_1}
     =\frac{x_2-x_1}{x_1+y_0}.
\]
Write \(A,B\) for the two drops between rows \(0,1\), and \(C,D'\) for those between rows \(1,2\). The mixed-difference determinant gives \(AD'-BC>0\). Thus the left sides for the pairs \(01,02,12\) increase strictly through \(B/A,(B+D')/(A+C),D'/C\). On the right, the denominator increases strictly at both transitions. The positive numerator is constant at the first transition and decreases at the second. There can be at most one equality. Transpose the grid to bound the total by **two of the six axial triples**. This eliminates every proposed stratum with three or more secant triples for all heights and all gap factorizations. A transverse example attains two over the reals. [Mixed determinant](WholeSquareMixedMinor.md) · [Real example and rational lift](WholeSquareAxialSecantTransverse.md)

## When a nonsecant triple gives three independent points

Write \(D=d k^3\) with \(d>0\) cube-free. Fujita and Nara, Theorem 1.5, show that any two integral points on \(U^3+V^3=d\) distinct up to sign extend to a generator system. A physical twist has trivial rational torsion (see the lattice note). Thus if \(k\) divides both coordinates of all three marks, dependence puts them in a saturated rank-two plane. Each pair is a basis in that plane. Writing the third in either basis forces both coefficients to be units. A nonzero residual therefore proves marked rank three on that gap. If all six gaps satisfy this integrality test, **at least four labelled triples have marked rank three**. The six gap labels can include isomorphic elliptic curves. Remark 1.7 of the paper prints \((34,-13)\) in its example. The point on \(C_{3367}\) is \((34,-33)\), as `printed_example` verifies. [Fujita–Nara, Theorem 1.5](https://doi.org/10.4064/aa168-1-1) · [Dependence and signs](WholeSquareAxialSecantLattice.md)

For a rational ratio \([a:b]=[x:y]\) in primitive integer coordinates, put \(H=\max(|a|,|b|)\). The ratio under doubling is represented by \(b(b^3-2a^3),a(a^3-2b^3)\). Their common divisor divides \(3\), and the archimedean maximum before reduction lies between \(H^4/2\) and \(3H^4\). Consequently \(H^4/6\le H(2P)\le3H^4\). Telescoping shows that the normalized plane height \(q(P)=\lim_n4^{-n}\log H(2^nP)\) satisfies
\[
 \log H-\tfrac13\log6\le q(P)\le\log H+\tfrac13\log3 .
\]
This ratio map has degree three and the line cutting the pole divisor is linearly equivalent to three times the flex. Standard canonical-height theory identifies \(q\) with three times the usual Weierstrass canonical height. For any nonidentity rational point, \(b^3-a^3\ne0\) has cube class \(d\), hence \(d\mid |b^3-a^3|\le2H^3\). The squared systole is therefore at least \(\log(d/12)/3\). On each positive integral mark, \(H\le y\) and \(y^2<D\). The lattice test applies to the whole triple, including rational points with denominators on the minimal twist, whenever
\[
 3^3 12^5\max_j H(P_j)^9\le d^5,
 \qquad\text{in particular whenever}\qquad
 3^6 12^{10}D^9\le d^{10}.
\]
The printed height declarations check tangent substitution, cancellation, both height bounds for the rational duplication forms, the telescoping limit given convergence, and the threshold algebra. Identification with the Mordell--Weil height and the divisor argument are written steps. The six gaps need not obey these inequalities by any known global argument. [Height certificates](../lean/WholeSquareAxialSecantHeight.lean) · [Pinned audit](../evidence/WholeSquareAxialSecantHeight.kernel.log) · [Complement of the six windows](WholeSquareAxialWindowComplement.md)
