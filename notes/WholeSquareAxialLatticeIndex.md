# Index of the saturated axial marked lattice

Sort the rows and columns of a full positive rational grid and clear denominators to get its primitive integral representative. For any one of its six labelled axial strips, let \(D=dm^3\) be the integral gap, with \(d\) the positive cube-free core. Write \(P_j\) for the actual rational marks on \(E_d:Y^2=X^3-432d^2\), \(q=3\widehat h\), \(L=\sum_j\mathbb ZP_j\), and \(\Lambda=\operatorname{Sat}_{E_d(\mathbb Q)}L\). The rank \(r\) of \(L\) is the rank of \(\Lambda\). Set
\[
h_j=q(P_j),\qquad M=\tfrac12\log D+\tfrac13\log3,\qquad
\ell_*=\tfrac13\max\{\log2,\log(d/8)\},\qquad T_*=\frac{M}{\ell_*}.
\]

The exact index \(I=[\Lambda:L]\) is positive. For any independent selection of \(r\) marks, with heights \(h_{j_i}\), one has
\[
I^2< C_r \prod_{i=1}^{r}\frac{h_{j_i}}{\ell_*}
       < C_r T_*^r,\qquad
(C_1,C_2,C_3)=(1,4/3,2).
\]
In rank one any mark may be selected. In rank two one can minimize over the independent pairs, and in rank three the selection is the entire triple. The floor is valid for points of the saturation with arbitrary rational denominators. In Lean, `primitive_all_strips` supplies the six cube-free models and the common-cap bounds with the actual marked ranks. If \(\log D\le\rho\log d\), then \(T_*\le6\rho+\log3/\log2\). [Actual index bounds](../lean/WholeSquareAxialLatticeIndex.lean) · [Sharper height floor](../lean/WholeSquareAxialLatticeFloor.lean)

## Reduction on the actual group

The primitive projective ratio determines the point on the fixed rational twist, so the ratio-height comparison makes canonical sublevel sets finite. For a saturation element \(V\) with \(nV=\sum a_iP_i\), reduce the integer coefficients modulo \(n\) and subtract the corresponding marked multiples from \(V\). The representative \(W\) has \(q(W)\le4\sum_i h_i\), by the parallelogram law and quadraticity. Bounded representatives and the three marks generate the saturation. The positive height floor makes it torsion-free, hence free over \(\mathbb Z\). The quotient by the marked span is finitely generated torsion, so the index is finite and the rank is preserved.

Minimize the sum of the basis heights, which is possible by finiteness of height sublevels, then sort the basis by height. Adding an integer combination of the other basis vectors to one vector preserves the basis. Minimality therefore gives every replacement inequality. In rank two this gives \(2|u|\le A\le B\) for diagonal entries \(A,B\) and off-diagonal entry \(u\). In rank three, with diagonal \(A\le B\le C\) and pairings \(u,v,w\) in order \(01,02,12\), it gives
\[
2|u|\le A,\quad 2|v|\le A,\quad 2|w|\le B,\qquad
2(|u|+|v|+|w|)\le A+B\quad\text{if }uvw<0.
\]
The last test replaces the third vector by itself plus the first two with the signs making each cross term negative. [Basis and reduction](../lean/WholeSquareAxialLatticeReduction.lean)

The rank-three inequalities imply \(2\det G_\Lambda\ge ABC\). For the negative-product case put \(r=A/B\), \(s=B/C\), \(x=2|u|/A\), \(y=2|v|/A\), \(z=2|w|/B\). The normalized deficit \(4(1-\det G_\Lambda/(ABC))\) is at most \(r(x^2+y^2+xyz)+z^2\), with \(r(x+y)+z\le1+r\). When \(x+y\le1\) this is at most \(2\). Otherwise put \(t=x+y-1\). Then \(xy\ge t\), \(z\le1-rt\), and
\[
r(x^2+y^2+xyz)+z^2
\le r(1+t^2+t(1-rt))+(1-rt)^2
=1+r+rt(t-1)\le2.
\]
The nonnegative-product case uses \(x^2\le x\), \(z^2\le z\), \(y^2-xyz\le1-xz\) and \(x+z-xz\le1\). Rank two gives \(\det G_\Lambda\ge3\ell_*^2/4\). [Sharp rank-three calculation and Hadamard equality](../lean/WholeSquareAxialHermite.lean)

Every vector of an integral basis of the saturation has an integer multiple in the marked span, so the coordinate columns of the three marks span the rational coordinate space. A basis extracted from these columns gives an independent selection of actual marks. If it generates \(L'\subseteq L\), the coordinate determinant is \([\Lambda:L']\), whose square multiplies the saturation Gram determinant. Hadamard bounds the selected Gram determinant by the product of the measured heights. In rank three its equality requires pairwise orthogonal marks, as follows by completing a square in the deficit and using strict positivity of the leading two-minor. [Change of basis and grid bounds](../lean/WholeSquareAxialLatticeIndex.lean)

## Uniform improvement and simultaneous equality

On the chart \(|t|\le1\), one has \(\max(|1-2t^3|,|t(t^3-2)|)\ge4/5\). For \(|t|\le9/20\) use the first quartic. In the other three intervals, use the second with the bounds \(9/20\le |t|\le3/5\), \(3/5\le |t|\le4/5\), and \(4/5\le |t|\le1\). The common divisor of the two duplication forms divides \(3\). Consequently
\[
H(P)^4\le\tfrac{15}{4}H(2P),\qquad q(P)\ge \log H(P)-\tfrac13\log(15/4).
\]
Using \(H(P)\ge2\) and \(d\le2H(P)^3\) at nonidentity points yields the stronger floor \(\ell_{**}=\ell_*+\log(16/15)/3\). The determinant argument in ranks two and three uses \(\ell_{**}\), giving a non-strict measured bound with \(\ell_{**}\) and the displayed strict measured bound with \(\ell_*\). The rank-one proof likewise uses the stronger floor. For the original floor \(\ell=\frac13\max\{\log(4/3),\log(d/12)\}\), one has \(\ell_*=\ell+\log(3/2)/3\). [Kernel audit](../evidence/WholeSquareAxialLatticeIndex.kernel.log)

For an abstract measured-product estimate with a chosen floor, equality holds exactly when the selected span equals the full marked span, the saturation Gram determinant attains \(\ell^r/C_r\) for the chosen floor \(\ell\), and the selected marks are pairwise orthogonal. In a product of two such positive estimates, equality requires both individual equalities. On the actual grid, the larger floor excludes equality at \(\ell_*\) on every strip. Also \(H(P_j)^2<D\) gives \(h_j<M\), so the common-cap bound is strict on each strip and in the product for any two strips, in particular the two outer strips on opposite axes. A bounded index menu alone gives no absolute grid-height bound.
