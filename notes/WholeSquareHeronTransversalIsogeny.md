# The six Heron transversal marks and the dual isogeny

Write \(m_{rc}=g_{rc}^3\) in the original semi-magic table, \(J\) for its common Heron invariant and \(D=-J\). The curves and isogeny directions used here are
\[
 E_D:y^2=x^3+16D,\qquad E'_D:Y^2=X^3-432D,\qquad
 \phi:E_D\longrightarrow E'_D,\quad \psi:E'_D\longrightarrow E_D.
\]
Use the Vélu orientation for \(\phi\) and its dual \(\psi\), so \(\psi\phi=[3]\). On \(X\ne0\),
\[
 \psi(X,Y)=
 \left(\frac{X^3-1728D}{9X^2},\frac{Y(X^3+3456D)}{27X^3}\right).
\]
This follows from Vélu on \(E'_D\) and the positive coordinate scaling \((x,y)\mapsto(x/9,y/27)\). The original rectangle convention is \(Z_{rc}=(4P_{rc},+4t_{rc})\), indexed here by **omitted** row and column. The six proposed coordinates are on \(E'_D\), and their dual images are the **negatives** of the corresponding sums in this convention. [Heron invariant and nonsingularity](WholeSquareUnitaryCubes.md) · [Nine trace signs and transpose](WholeSquareUnitaryMordellLedger.md) · [Vélu formula in Galbraith, Theorem 25.1.6](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf)

## Physical indexing

Let the side-group array in the additive layout be \(h_{ij}=g_{j-i,j+i}\), with indices in \(\mathbf Z/3\). All six permutations are \(\pi(i)=i+t\) (even) or \(\pi(i)=t-i\) (odd). A pair of opposite entries off such a transversal is \(h_{i,\pi(j)}h_{j,\pi(i)}\) for \(i\ne j\). In the even case this is
\[
 g_{t+(j-i),\,t+i+j}\,g_{t+(i-j),\,t+i+j}.
\]
It runs across the two original rows different from \(t\), and as \(\{i,j\}\) runs through the three pairs it reads every original column. The odd case gives
\[
 g_{t-i-j,\,t+i-j}\,g_{t-i-j,\,t+j-i},
\]
so the three pairs read every original row of the complementary two columns. Thus the six additive transversals select, in order, the three omitted rows and the three omitted columns of the original table. Permuting which axis is written first interchanges the parity labels. [Crossed indexing in the existing model](../lean/WholeSquareXiaoMatching.lean) · [Two opposite-product identities](../lean/WholeSquareHeronTransversalIsogeny.lean)

For a retained original row pair let its three column products be \(a,b,c\). Put \(A=a^3,B=b^3,C=c^3\). The three rectangle marks in this packet are
\[
 Z_{ab}=(4ab,4(A+B-C)),\quad
 Z_{ac}=(4ac,4(A+C-B)),\quad
 Z_{bc}=(4bc,4(B+C-A)).
\]
For a retained column pair the transposed trace formula gives the same convention. In either packet the common Heron identity is \(D=(A+B-C)^2-4AB\). These packets consist of three rectangles sharing an original row pair or column pair. Their indexing uses the additive-layout permutation, rather than a transversal in the rectangle-mark matrix. [Common invariant](../lean/WholeSquareUnitaryCubes.lean) · [Transposed trace](../lean/WholeSquareUnitaryMordellLedger.lean)

## Exact coordinates and the sign

With \(s_1=a+b+c\), \(s_2=ab+bc+ca\), \(s_3=abc\), write \(H=s_1^2-s_2\), \(N=s_1H-s_3\) and \(k=N/H\). The polynomial identity
\[
 D=4H^3-3N^2
\]
gives \(R=(12H,-36N)\in E'_D\). Positivity gives \(H>0\) and \(s_3>0\), and the \(J=0\) exclusion makes both curves smooth. Under the scaling from \(y^2=4x^3+D\) to \(E_D\) given by \((x,y)\mapsto(4x,4y)\), the point \(\psi(R)\) has unscaled coordinates
\[
 x_*=k^2-H,\qquad y_*=k(2k^2-3H).
\]
In the unscaled model define the parabola
\[
 q(x)=-N+\frac{2}{s_3}\bigl(-Hx^2+(Hs_2-s_1s_3)x\bigr).
\]
Its values at \(ab,ac,bc\) are the three oriented ordinates displayed above divided by four, and \(q(x_*)=y_*\). The exact intersection polynomial is
\[
 q(x)^2-4x^3-D
  =\frac{4H^2}{s_3^2}(x-ab)(x-ac)(x-bc)(x-x_*).
\]
The graph \(y=q(x)\) gives the finite intersection multiplicity because its coordinate ring on the curve is the quotient by this polynomial. The function \(y-q(x)\) has pole order four at the origin since \(H/s_3\ne0\). Its divisor therefore has the three trace points and \(\psi(R)\) as zeros, with the displayed multiplicities. Passing to the group by the principal divisor identity gives
\[
           \boxed{\ \psi(R)=-Z_{ab}-Z_{ac}-Z_{bc}\ }.
\]
In particular a packet with two equal products causes no exception. With the negative-trace convention for all nine \(Z\), or with the point \(-R=(12H,36N)\) and our convention for \(Z\), the sign on the right is positive. [Cleared factorization and dual coordinates](../lean/WholeSquareHeronTransversalIsogeny.lean)

## Exact parity and marked rank

The even packets sum the three rows of the rectangle matrix, and the odd packets sum its three columns. Hence
\[
     \psi\left(\sum_{\pi\ \mathrm{even}}R_\pi-\sum_{\pi\ \mathrm{odd}}R_\pi\right)=0.
\]
The kernel on \(E'_D\) consists of the origin and the two points with \(X=0\), \(Y^2=-432D\). In particular merely applying the dual map at one specialization would leave possible rational 3-torsion when \(-3D\) is a square.

Work first over the geometric value function field in the five original chart parameters. The existing discriminant specialization \(J=-4u^2+8u-1\) has simple zeros and proves that \(D\) is nonsquare there. The extension adjoining the nine cell cube roots has odd degree, so \(-3D\) stays nonsquare. Thus the generic kernel on rational points is trivial, and the parity relation is exact before applying the isogeny. All six coordinate sections and their sums are regular over the open locus \(D\ne0\), with sums interpreted in the projective elliptic scheme. Equality of sections on the geometric integral root cover extends to this open locus. In particular every positive rational physical specialization, including a split kernel specialization, satisfies
\[
                       \sum_{\pi\ \mathrm{even}} R_\pi
                         =\sum_{\pi\ \mathrm{odd}} R_\pi .
\]
This uses specialization of the identity on the common family. [Generic field and Kummer independence](WholeSquareUnitaryMordellLedger.md) · [Abstract parity transfer](../lean/WholeSquareHeronTransversalIsogeny.lean)

The six sections span **marked rank five generically**. The earlier character argument gives nine independent rectangle marks modulo torsion. A relation with row coefficients \(u_i\) and column coefficients \(v_j\) on their six line sums has coefficient \(u_i+v_j\) at each rectangle. Its kernel is \(u_i=k,\ v_j=-k\) for a single \(k\). An isogeny preserves rank and the parity identity removes this one relation exactly. The same coefficient argument works over the CM coefficient field using the geometric independence. This is a calculation of the marked subgroup, with possible further generators in the ambient group. Specialization can introduce other relations. [Nine independent characters](WholeSquareUnitaryMordellLedger.md) · [Coefficient kernel](../lean/WholeSquareHeronTransversalIsogeny.lean)

There is also a rational lower bound on rank for every physical specialization. The positivity identities give
\[
  H^3 < N^2 < \tfrac32 H^3,\qquad
  \tfrac34<\frac{Y(R)^2}{X(R)^3}<\tfrac98.
\]
For the lower inequality, \(N^2-H^3=H(Hs_2-2s_1s_3)+s_3^2\), and
\[
 Hs_2-2s_1s_3=(a^2+b^2+c^2)s_2+(ab)^2+(ac)^2+(bc)^2>0.
\]
For the upper one use \(0<N<s_1H\) and \(2s_1^2\le3H\). On a rational curve \(y^2=x^3+b\), good primes \(p\equiv2\bmod3\) have exactly \(p+1\) points by bijectivity of cubing. Prime-to-\(p\) torsion injects under reduction. By Dirichlet, primes \(5\bmod12\) and \(2\bmod9\) bound the rational torsion order at 2 and 3 by one factor each. For any other prime \(\ell\), take \(p\equiv1\bmod\ell\) and \(p\equiv2\bmod3\) to rule out \(\ell\)-torsion. Thus the possible orders divide six. The order-two and order-three cases are excluded by \(Y\ne0\), \(X>0\) and the division equation \(3X(X^3+4b)=0\), whose nonzero root has \(Y^2/X^3=3/4\). For order six the point \([3]R\) has abscissa \(t\) with \(t^3=-b\). If \([2]R\) has nonzero abscissa \(x_2\), then \((x_2/t)^3=4\), which is impossible over \(\mathbf Q\). If its abscissa is zero, the doubling formula gives \(X^3=8b\) and \(Y^2/X^3=9/8\). The strict window excludes this too. Hence every \(R_\pi\) is nontorsion, which gives rational rank at least one on both isogenous curves. [Algebraic window in Lean](../lean/WholeSquareHeronTransversalIsogeny.lean) · [Prime-to-(p) reduction, Silverman VII.3.1](https://doi.org/10.1007/978-0-387-09494-6)

## What would bound height

- For positive integer roots all six points are **affine integral on the raw model** \(E'_D\). Every root is a factor of a product in some packet, so with largest root \(Z\) one has \(12Z^2\le\max_\pi X(R_\pi)\). A finite effective list of **exact integers \(D\)** would give an effective bound on \(Z\) by the integral-point theorem for the fixed separable cubic \(X^3-432D\) at each level. The same reasoning applies to both signs of \(D\). The parity equality supplies no finite list of such integers. [Effective integral-point bound, Theorem 2.1](https://arxiv.org/abs/1301.7168)
- Every rational projective point admits integral homogeneous coordinates. For a fixed sextic twist write \(D=d u^6\) and rescale to \(E'_d\). The affine coordinates are \(12H/u^2\) and \(-36N/u^3\), so affine integrality requires the corresponding divisibilities by \(u^2,u^3\). An integral homogeneous representative gives no such divisibilities or denominator bound. Common dilation of the roots by \(r\) multiplies \(D,X,Y\) by \(r^{12},r^4,r^6\), respectively. Primitivity removes this common dilation of the roots, and recovery of a bound on the raw mark still needs control of the scale in the compatible physical family. [Earlier denominator analysis for the nine rectangle marks](WholeSquareUnitaryScale.md)
- A rational rank statement controls the dimension of a group modulo torsion. Even on a fixed curve, given one nontorsion \(P\), the two triples of multiples with coefficients \(n,n+1,n+5\) and \(n-1,n+3,n+4\) have equal sum and unbounded heights. This example uses the group relation only. An upper rank bound below five at a physical specialization would force an additional relation among the six marks but would need separate uniform control of its coefficients and specialization locus. The marked rank five at the generic point prevents any further fixed-coefficient identity on the whole family.

The missing input for the global height route is a uniform bound on the size of the **raw** integral marks on the moving \(E'_D\), or control of \(D\) sufficient to supply such a bound. The coordinate identities, intersection polynomial, parity transfer with injectivity explicit, coefficient kernel, torsion window and root-height inequality are checked in Lean. The isogeny and divisor interpretation, generic kernel and specialization, torsion order argument, and effective integral-point input are written. [Pinned kernel audit](../evidence/WholeSquareHeronTransversalIsogeny.kernel.log)
