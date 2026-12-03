# Four outer ordinary slope denominators

For a sorted positive additive cube grid let \(N\) be the lcm of the four reduced ordinary slope denominators on the first and last rows and columns. The general upper bound for \(N\) remains open. There is an infinite family with eight integer roots and a missing middle cube on which \(N\) grows linearly with the primitive height, even allowing relabelling that keeps all four outer lines complete.

## Relabelling the triples

On an increasing triple, write the reduced slope as \(m/n\) with \(0<m<n\). The six reorderings give the three possible reduced denominators \(n,m,n-m\), each occurring twice. The numerator and denominator of the ratio of two differences are coprime after dividing by the gcd of all three differences. Changing the ordered extreme pair selects one of those three primitive differences. The positivity hypothesis \(0<s<1\) in the three-cubic argument requires the actual middle root as interpolant. The physical middle index is the same in all parallel lines, because additivity of the cubes preserves their ordering. Reversing either axis keeps the denominators, and transposition exchanges the two pairs. Common scaling leaves the slopes invariant. Thus the sorted chart has no choice that can lower \(N\). [Lean denominator of the reversed slope](../lean/WholeSquareOuterSlopeDenominators.lean)

Without enforcing the convex chart, the two selected row indices are the complement of the new middle row, and likewise for the columns. For each of the nine choices of middle row and column, the chosen pair of columns determines both horizontal distances, and the chosen pair of rows determines both vertical distances. Endpoint order does not affect the denominator. For an arbitrarily reordered reduced ratio $u/v$, the invariant primitive diameter is $\max(|u|,|v|,|u-v|)=n$. Thus making $v$ smaller on a line leaves the rational coefficient height $\max(|u|,|v|)$ at least $n/2$. The complex-fibre argument for the sorted chart uses convexity and so does not by itself apply to every one of these relabelled charts. [Corner fibre](WholeSquareOuterSlopeFibers.md)

These also exhaust the cell permutations that preserve the additive value space. The supports of its nonzero elements with exactly three cells are the six complete rows and columns. If there is a zero row, all columns have the same additive offset and each row is constant. Otherwise every row has one nonzero cell and two zero cells. Two rows share a zero column, so their row offsets coincide and each column is constant. A permutation preserving the space therefore preserves those six supports. Their disjointness graph consists of the row and column triples, so the permutation acts by axis permutations and possible transposition. The same support argument applies to a permutation followed by nonzero coordinate scalings. After undoing the permutation, diagonal scaling must send every row and column indicator to an element constant on that line. Its factors are therefore all equal.

## Least clearing factor and the resultant

Take the primitive integral representative of the corner quadruple. On a side whose corner span is \(W_i\) and whose reduced slope denominator is \(n_i\), the remaining side root in this normalization has denominator \(n_i/\gcd(n_i,W_i)\), by direct interpolation. Let \(L\) be the lcm of these four quotients and \(W\) the lcm of the four widths. Then \(L\mid N\mid LW\). The factor \(L\) is the scale from primitive corners to the primitive perimeter, since the four other roots together with the primitive corners are integral precisely when the scaling integer is a multiple of \(L\). If the ninth value is also a rational cube, its root is integral after the same scale: its cube is an integral sum and difference of three integral cubes. Thus the primitive full height is \(Z=LM\), where \(M\) is the largest primitive corner. This exact factorization still requires a uniform upper on the resulting denominator lcm. [LCM transfer](../lean/WholeSquareOuterSlopeDenominators.lean)

The previous resultant estimate can use the horizontal and vertical lcms \(N_h,N_v\) instead of the two products. Multiply the corresponding two cubics by \(N_h^3,N_v^3\). The same coefficient and multidegree bounds then give

\[
Z\le 2^{648}120!\,N(N_hN_v)^{27}.
\]

Here \(N_hN_v=N\gcd(N_h,N_v)\). In particular \(N\ll Z^\alpha\) with a uniform constant and \(\alpha<1/55\) would suffice on its own. This is a sufficient target from the external resultant argument. The denominator transfer itself provides no such upper estimate. [Resultant and coefficient bound](WholeSquareOuterSlopeFibers.md)

## Ordered integer controls with a missing middle cube

Fix the corner roots \((1,9;10,12)\), using \(1^3+12^3=9^3+10^3\). Take a fixed positive rational pair \(u,v\) with \(1<u<9\) and \(v^3-u^3=999\). Then \(10<v<12\). Choose infinitely many positive rational pairs \(x,y\) with \(2<x<8\) and \(y^3-x^3=728\). The positive pair on each curve is nontorsion, and the real elliptic curve is connected, so rational pairs are dense in these open intervals. The eight roots and missing value are

\[
\begin{pmatrix}
1 & u & 9\\
x & \sqrt[3]{x^3+u^3-1} & y\\
10 & v & 12
\end{pmatrix}.
\]

Both axes are strictly increasing in the real cube-root chart. All nine values are distinct after finitely many \(x\) are deleted, since the three middle-row cube values each equal \(x^3\) plus one of three distinct fixed constants. Only finitely many \(x\) have a rational centre. Indeed the translation curve for the fixed distinct cube values \(1,u^3,9^3\) is a smooth complete intersection of two cubics of genus ten. Thus Faltings leaves infinitely many ordered eight-cube grids whose middle value is positive and is a noncube. This uses the existing real density and fixed-translation results. [Positive pairs](single_gap_limits.md) · [Density and fixed translation](multiplicative_normalization.md)

Let \(L\) be the lcm of the denominators of \(u,v,x,y\). Scaling the eight roots by \(L\) gives a primitive integral perimeter, because one corner equals \(1\) before scaling and \(L\) is the least clearing scale. Its largest root is \(Z=12L\). The widths are \(8,2,9,3\), so the four ordinary slopes satisfy

\[
L\mid N\mid72L,\qquad Z/12\le N\le 6Z.
\]

For the same family, even arbitrary orderings with complete outer lines retain linear growth. Such an ordering must omit the row and column of the missing cell when choosing the two outer rows and columns. In particular it uses the line with roots \(1,x,10\). Write \(x=P/D\) in lowest terms. In the scaled triple \((D,P,10D)\) the gcd of the three differences divides \(9\), since it divides \(P-D\) and \(9D\) and \(\gcd(P,D)=1\). Every distance in that scaled triple is at least \(D\). It follows that every permutation of the left column gives a reduced denominator at least \(D/9\). The integer cube translation gives \(\operatorname{den}(y)=D\). With \(L_0=\operatorname{lcm}(\operatorname{den}(u),\operatorname{den}(v))\) fixed, \(L=\operatorname{lcm}(D,L_0)\le DL_0\). Therefore the permuted \(N\) always satisfies \(N\ge Z/(108L_0)\). As \(x\) is bounded and there are infinitely many distinct \(x\), these heights are unbounded. [Pinned arithmetic](../lean/WholeSquareOuterSlopeDenominators.lean)

The four individual denominators can also be made simultaneously larger than any specified constant. First vary the pair $u,v$ in a compact subinterval of the positive segment and choose it with sufficiently large denominator. The two denominators of the pair are equal by the integer cube translation. Then fix that pair and choose $x,y$ with arbitrarily large common denominator, with the same finite exclusions. Each middle-root denominator divides the corresponding slope denominator in the sorted chart. For arbitrary orderings, the three pairwise distances on each line stay bounded away from zero before scaling, and the difference gcd after scaling still divides the corresponding fixed integer width. This gives the same simultaneous unboundedness when all four outer lines are complete.

This rules out a uniform bound, and every uniform sublinear power bound, on \(N\) from the three perimeter cubic equations, positivity, order, and any such relabelling alone. The extra condition that the centre is a rational cube is essential for obtaining that estimate on full grids. No bound using that fourth condition has been established here.
