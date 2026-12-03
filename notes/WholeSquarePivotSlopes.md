# One slope and two perpendicular slopes

Let \(x_{ij}\) be the positive roots in a sorted primitive grid and \(F_{ij}=x_{ij}^3\). Take the greatest cell \(F_{22}\) as the missing value, with horizontal pivots \(F_{20},F_{21}\) and vertical pivots \(F_{02},F_{12}\). Write \(m,m'\) for the corresponding same-line slopes of the pivot parameters. Fixing both slopes gives finitely many primitive full grids, uniformly in the choice of the two rational constants. Fixing one leaves a varying rational parameter. Even at one fixed negative slope there are infinitely many rational profiles satisfying the two transversal balance equations and the strict score comparisons. [Earlier pivot calculation](WholeSquarePivotPairClasses.md) · [Earlier fixed-rectangle scope](WholeSquareFixedRectangleAlbanese.md)

## Opposite-corner products and slope ratios

Use the even transversal products \(E=(e_0,e_+,e_-)\) and the odd products \(O=(o_0,o_+,o_-)\), in this order:
\[
\begin{aligned}
 e_0&=x_{00}x_{11}x_{22},&
 e_+&=x_{02}x_{10}x_{21},&
 e_-&=x_{01}x_{12}x_{20},\\
 o_0&=x_{01}x_{10}x_{22},&
 o_+&=x_{00}x_{12}x_{21},&
 o_-&=x_{02}x_{11}x_{20}.
\end{aligned}
\]
The two rectangles in columns \(0,1\) share the edge in row \(2\). The directed opposite-corner **root** ratios using that edge are \(e_-/o_+\) and \(o_-/e_+\). Write \(u,v\) for the cubes of these root ratios, which are the corresponding **value** ratios. The same-line formula is
\[
 m=-\frac1{uv}
   =-\left(\frac{F_{21}}{F_{20}}\right)^2
        \frac{F_{00}F_{10}}{F_{01}F_{11}} .
\]
For \(r=e_+/e_-\), \(s=o_+/o_-\), factor cancellation gives
\[
 m=-(rs)^3,\qquad
 m'=-(s/r)^3,\qquad
 \frac{m}{m'}=r^6,\qquad mm'=s^6 .
\]
The vertical formula uses rows \(0,1\) and their shared edge in column \(2\). Transposition exchanges the two slopes. Positivity gives unique \(r,s\) from a pair \(m,m'\) when the pair occurs. Sorting puts both cycle scores strictly between \(o_+\) and \(o_-\). Thus \(rs=(e_+/o_-)(o_+/e_-)<1\) and \(s/r=(e_-/o_-)(o_+/e_+)<1\). Both slopes lie in \((-1,0)\), including on either same-parity tie. [Sorted score comparisons](../lean/WholeSquareCyclicGrowth.lean) · [Slope identities](../lean/WholeSquarePivotSlopes.lean)

## The genus-seven curve for two slopes

Normalize \(e_-=1\), put \(t=o_-\) and \(w=o_0\). The equality of the two score products recovers \(e_0=(s/r)t^2w\). Equality of their sums of cubes then gives
\[
 w^3=\frac{1+r^3-(1+s^3)t^3}{1-(s/r)^3t^6}. \tag{1}
\]
The branch calculation applies to every positive \(r,s\) with \(r\ne s\) and \(rs\ne1\). The numerator has three simple zeros, the denominator six simple zeros, and their sets are disjoint. Indeed, writing \(A=r^3,B=s^3,W=t^3\), a common zero gives \(A+1=(B+1)W\) and \(BW^2=A\), so
\[
 0=B(1+A)^2-A(1+B)^2=(B-A)(1-AB).
\]
The two exceptional equalities are exactly \(m'=-1\) and \(m=-1\), respectively. A rational point on the affine cross-multiplied equation therefore has nonzero denominator in the physical range. At infinity the order of the radicand is three, so infinity is unramified. The nine simple finite branches make the cyclic cubic connected, each contributing two to Riemann–Hurwitz. The normalized smooth projective curve has \(2g-2=-6+18=12\), hence \(g=7\). Faltings gives finitely many rational pairs \((t,w)\) for every fixed pair of slopes.

For arbitrary pivot placements the exceptional branch calculation is explicit. At \(r=s\) or \(rs=1\), cancellation gives \(w^3=(1+A)/(1+t^3)\) or \(w^3=(1+A)/(1+t^3/A)\), respectively. Each reduced curve has genus one. A positive point on the canceled vertical component would give \(e_0=o_0\), which would force an axial gap of the opposite rectangle to vanish. The sorted outer placement keeps both slopes in \((-1,0)\), so the finiteness transfer below uses only the genus-seven curves.

The two rectangle ratios taken in \((0,1)\) are \(st=o_+/e_-\) and \(r/t=e_+/o_-\). They give finite menus for the two distinct rectangles of the same strip. The existing two-rectangle theorem uses genus-four rectangle fibres and genus-two shift fibres to give finitely many primitive full grids. Thus the proof needs Faltings on explicit curves and avoids the arithmetic finiteness input for a fixed rectangle surface. [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean) · [Rectangle genus](WholeSquareCanonicalPrimitive.md) · [Shift genus](WholeSquareProjectiveUniform.md) · [Finiteness with explicit curve hypotheses](../lean/WholeSquarePivotSlopes.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

For any one fixed \(m\), finiteness of primitive grids at that level is equivalent to finiteness of the represented \(m'\), or of \(r\). Across all grids, a finite global menu for the single labelled horizontal slope already suffices. Transposition provides the same menu for the vertical slope, and each pair has finite fibre. Since \(m\in(-1,0)\), such a menu is equivalent to a uniform bound on the reduced denominator of \(m\) throughout the candidate set. [Finiteness transfers](../lean/WholeSquarePivotSlopes.lean)

## The missing arithmetic for one slope

Put \(M=-m\in(0,1)\). At fixed \(M\), the sixth-power relation becomes exactly \(m'=m/r^6\) for a rational parameter \(r\). On the score surface let \(v_0=t/r\). Substituting \(s^3=M/r^3\) in (1) gives
\[
 (1-v_0^3)r^3-(1-Mv_0^6)w^3=Mv_0^3-1. \tag{2}
\]
The physical score comparisons give \(1<v_0<M^{-1/6}\). Indeed \(r/t<1\) and \((st)/(r/t)=e_0/o_0<1\), so \((r/t)^2>rs=M^{1/3}\). In the outer-line coefficient chart, \(\xi=(e_0/o_0)^3=Mv_0^6\) and \(\kappa=r^3\). A fixed \(m\) therefore fixes the sixth-power class of \(\xi\). A finite menu for the values of \(\xi\) at that level would fix \(v_0\) up to finitely many choices, giving finite menus for both actual rectangle ratios \(rs\,v_0\) and \(1/v_0\). [Outer-line coefficient chart](WholeSquarePivotPairClasses.md#what-the-two-outer-line-pairs-share)

Each coefficient of the diagonal projective cubic (2) is nonzero throughout this interval, so this projection of the score surface has smooth genus-one fibres. On the other projection, the genus-seven curves (1) vary in moduli with \(r\). Over the algebraic closure, a scaling places the denominator roots at the fixed sixth roots of unity and the numerator roots at the three cube roots of
\[
 \sqrt M\,\frac{r^3+1}{r^3+M}.
\]
This value is nonconstant since \(M\ne1\). A genus-seven curve has at most one degree-three map to a line up to automorphism of the line. Two inequivalent maps would give a birational image of bidegree \((3,3)\) in \(\mathbf P^1\times\mathbf P^1\), of arithmetic genus four. The alternative generic map degree three would make both projections on the image have degree one and the maps equivalent. A change of parameter identifying the branch sets with a fixed set of nine values has only finitely many choices, because the images of three fixed sixth roots of unity determine it. Hence Faltings for a single fixed genus-seven curve does not control one \(m\)-level.

There is a strict rational control on the score surface. On the diagonal cubic \(26V^3-7X^3=19\) take
\[
 E=(1,X/2,3V/2),\qquad O=(3/2,V/2,X).
\]
The triples have equal products and equal sums of cubes. Here \(m=-1/216\), while \(m'=-(3V^2/(2X^2))^3\). At \(P=(3,2)\) the repeated boundary scores are \(1\), \(3/2\), and \(3\). For \(X>3\) close to \(3\), the branch has \(V>2\) and \(V'(3)=63/104<2/3\), so it satisfies \(1<V/2<3/2<X/2<3V/2<X\). The two original rectangle ratios are identically \(1/3,1/2\), so the two-rectangle theorem applies to any full lifts of this control.

Use \(P\) as origin and \(Q=(1,1)\) as a second rational point. Good reductions at \(5,31\) have orders \(6,39\), respectively. Prime-to-residue-characteristic injectivity of torsion specializes a rational torsion point to orders dividing these counts, giving rational torsion order dividing \(3\). The Jacobian of the diagonal cubic is \(Y^2=U^3+B\), where \(B=-432(7\cdot26\cdot19)^2\). Its 3-division polynomial is \(3U(U^3+4B)\). At \(U=0\) the ordinate cannot be rational, and \(U^3=-4B\) has valuation two at \(7\), impossible for a rational cube. Thus \(Q\) has infinite order. This real elliptic curve is connected, since its defining real cubic has exactly one real zero. The multiples of \(Q\) are dense on its real circle, giving infinitely many rational points in the strict arc. The ratio \(V/X\) varies with \(X\) there by the diagonal equation. This proves that the transverse slope takes infinitely many rational values at one exact level of the balanced score equations. The remaining arithmetic question is whether the transverse ratio \(r\) takes finitely many values on the **full nine-root** locus at each given \(m\). [Diagonal cubic Jacobian](control_global_obstruction.md) · [Polynomial checks](../lean/WholeSquarePivotSlopes.lean)

Lean checks the slope and branch algebra, the finiteness transfers with the three rational-point finiteness hypotheses explicit, and the balanced equations and finite-field point counts for the control. The smooth completions, genus calculations, and elliptic arithmetic of the control use the written proof. [Lean](../lean/WholeSquarePivotSlopes.lean) · [Kernel and pins](../evidence/WholeSquarePivotSlopes.kernel.log)
