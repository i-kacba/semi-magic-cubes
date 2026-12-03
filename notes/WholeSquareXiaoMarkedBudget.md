# Height from the two residual lines at the largest root

In the crossed array write \(a_{ij}=U_i r_{ij}V_j\), set
\(P=\prod_i U_i\prod_j V_j\) and \(B=\prod_{ij}r_{ij}\), and let \(L\) be the common sum of individual cubes on a transversal. The crossed origin is the even diagonal. The largest root \(Z=g_{22}\) is at crossed index \((0,1)\). Put
\[
 t=r_{01},\quad x=r_{12}r_{20},\quad y=r_{10}r_{22},\quad
 T=t\max(x,y),\quad W=t^3(x^3+y^3),\quad
 A=\frac{P^3}{\gcd(P^3,L)}.
\]
The physical last row and last column have root products \(Ptx\) and \(Pty\). Thus \(T\) retains just one of these three-cell residual products.

## Largest-cell bound and exact minor

Additivity gives \(g_{20}^3+g_{02}^3=Z^3+g_{00}^3>Z^3\). The other two roots on the marked lines satisfy \(g_{21}\ge g_{20}\) and \(g_{12}\ge g_{02}\). Squaring the corner identity and using \((a+b)^2\le 2(a^2+b^2)\) gives
\[
 Z^9<2\big[(Zg_{20}g_{21})^3+(Zg_{02}g_{12})^3\big]=2P^3W.
\]
The two estimates on \(P^3\) have different uses.

- \(P^3\le LA\) by the definition of \(A\). The exact deficit \(A\) divides any \(k\) for which \(P^3\mid Lk\), so in particular it divides the earlier nine-minor charge \(K\). The marked inequality is \(Z^6<6AW\). The residual weight can use a single actual minor, because \(\mu_{01}=x^3-y^3\) and \(W=t^3(2\min(x,y)^3+|\mu_{01}|)\). This identity includes a zero marked minor. It leaves the global gcd in \(A\), so it supplies no divisibility of \(A\) by the marked minor alone. Using only \(A\le K\le B^{12}\) and \(W\le2B^3\) gives \(Z^6<12B^{15}\).
- Each scale family is pairwise coprime by primitivity and balance. Therefore \((\prod_i U_i)^3\mid L\) and \((\prod_j V_j)^3\mid L\) separately. Their product is at most \(L^2\), so \(Z^9<2L^2W\). Since \(L\le3Z^3\) and \(W\le2T^3\), this yields \(Z^3<36T^3\le36B^3\). In particular \(B^4\le CZ\) implies \(Z^3<119C\). Also \(B\) is at least a constant times \(Z\) throughout any unbounded-height family. [Marked bounds in Lean](../lean/WholeSquareXiaoMarkedBudget.lean)

## Axial gap from the two smaller lines

For each physical row and column let \(R_i\) and \(C_j\) be its residual root product. Its actual root product is \(PR_i\) or \(PC_j\) because a physical line meets each crossed row and column once. In particular \(R_0<R_1<R_2\), \(C_0<C_1<C_2\), and both products \(\prod_i R_i\), \(\prod_j C_j\) equal \(B\). Use
\[
 \rho=\min(R_1-R_0,C_1-C_0),\qquad J=A\rho^3.
\]
Both increments are positive and \(\rho^2<B\), for instance from \(\rho<R_1<R_2\) and \(1\le R_0\). If \(T=R_2\), then \(B/T=R_0R_1\ge\rho+1\), and if \(T=C_2\) the transposed argument applies. Thus \((\rho+1)T\le B\) on every grid. In particular \(2T\le B\), so the linear height bound uses a proper divisor consisting of three residual factors. Along any family with bounded \(B/Z\), the inequality \(Z^3<36T^3\) also bounds \(\rho\).

On adjacent lines, the three old positive cube values \(a,b,c\) all increase by the same gap \(h>0\). The product of the three roots is the geometric mean of the three cube values. Expanding \((a+h)(b+h)(c+h)\) and applying AM–GM to \(a,b,c\) and to \(ab,bc,ca\) shows that the geometric mean increases by at least \(h\). Applied on both axes at the lower end of the grid it gives \(H\le P\rho\), where \(H\) is `minGap`. Thus
\[
 H^3\le 3Z^3J,\qquad 200Z<J.
\]
The second inequality uses the existing bound \(600Z^4<H^3\). The first inequality controls the slope \(H/Z\) by one residual increment and the exact scale deficit. [Line gap in Lean](../lean/WholeSquareXiaoLineGap.lean)

The unconditional inequalities apply to all sorted positive primitive full grids, including ties in the two marked residual products. A uniform bound on \(J\) would give an absolute height. The marked minor identity leaves \(A\) as the exact common-sum deficit, while the line-gap estimate needs a bound on \(A\rho^3\). Neither supplies a uniform upper bound for that integer or an upper bound on the physical cofactor \(E\) when \(B\) grows. The excess \(A\) is the same integer as \(Q\) in the separate Hesse-denominator calculation. That calculation gives \(A^2\le Z^3\) when its support is carried at one crossing. On the slice \(T\le CZ\), this square bound gives \(Z^3<144C^6\) using \(Z^6<6AW\le12AT^3\). This closes the simultaneous linear-product and single-crossing slice. The two gaps are axial and \(L\) is the common sum of individual cubes. [Excess location](WholeSquareXiaoHesseDenominator.md#the-two-opposite-gaps-at-a-common-scale-prime)
