# A fixed axial shape excludes positive rational elliptic translates

Fix \(\alpha,\beta\in(0,1)\cap\mathbf Q\), the first consecutive cube gap divided by the span on each axis. Put \(l=1/\alpha\) and \(m=1/\beta\). Only finitely many primitive positive distinct additive cube grids have these two shapes. The six-gap product class and both gap sizes are unrestricted. The earlier geometric proof already excludes a nonconstant genus-one family using three rows of a single fixed axis. The proof here uses two rows on a rational elliptic translate. The exception to the two-row comparison would have \(l=2\), which the rational cubic progression theorem excludes on every eligible grid. [Earlier genus-one proof](constant_gap_ratios.md#two-gaps-along-one-axis) · [Earlier Mordell–Lang reduction](three_point_twist_review.md#independent-proof-using-the-first-column) · [Cubic progressions](../lean/CubeProgressions.lean)

## Both axis diagrams and the elliptic line

Put \(g_{00}=1\). A projective row gives a point of the smooth plane cubic \(D_l\colon z^3=l y^3+1-l\) in the chart where its first root is one. Columns give the analogous points of \(D_m\). The six points determine the normalized grid on the nonzero-root open. The first column fixes the three row scales, and the three projective rows fix all the remaining entries. The common horizontal gap equations and the first-column equation already cut out this chart in \(D_l^3\times D_m\). Both other projective column points are then regular functions on the nonzero-root chart. Thus projection from the six-factor diagram to the four-factor diagram has an inverse on the eligible open. [Chart, inverse and elliptic models](../lean/FixedRatioChart.lean)

Apply Mordell–Weil and Mordell–Lang to the Zariski closure of the eligible rational points in either product. Each relevant component is a translate of an abelian subvariety and has dense rational points, so descends to \(\mathbf Q\). Translate by an eligible rational point. A positive-dimensional abelian subvariety of a product of elliptic curves contains an elliptic curve over \(\mathbf Q\). For dimension greater than one, take the connected kernel of a nonzero coordinate projection and repeat. This works with arbitrary isogenies between the factors. The rational elliptic translate through the eligible point therefore gives a nonconstant normalized grid on a nonempty open of the line, since reconstruction is inverse to the embedding there. [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7) · [Abelian varieties and complete reducibility](https://www.jmilne.org/math/xnotes/AVs.pdf)

## The common support

On that line, write \(u_i=(g_{i1}/g_{i0})^3\) and \(w_i=(g_{i1}/g_{i0})(g_{i2}/g_{i0})\). With \(b=1-1/l\), each row maps to
\[
Q_l\colon w^3=l u(u-b).
\]
This curve is elliptic, with infinity as origin. Indeed \(Y=2u/b-1\) gives \(Y^2=1+4w^3/(lb^2)\), a \(j=0\) Weierstrass curve over \(\mathbf Q\). The divisor of \(u-1\) is \(S-3O\), where \(S\) consists of the three simple points over \(u=1\). On this fiber \(w^3=1\), so \(P=(1,1)\) is its unique rational point. The sum of the three points in the elliptic group is zero by the principal divisor identity. [Row quotient and fiber](constant_gap_ratios.md#two-gaps-along-one-axis)

Write \(p=g_{01}^3-1\) for the first horizontal gap. The common gap gives
\[
 g_{i0}^3(u_i-1)=p,qquad
 \frac{u_i-1}{u_j-1}=(g_{j0}/g_{i0})^3.
\]
If every row map to \(Q_l\) is constant then \(p=u_0-1\) is constant and all row scales and entries are constant. If some row map is nonconstant it is a surjective unramified isogeny followed by translation. The orders of its \(u_i-1\) at geometric points are \(1\) on the inverse image of \(S\), \(-3\) at poles, and zero elsewhere. A constant row map has no simple zero because its value of \(u_i-1\) at the eligible point is nonzero. Thus comparing orders modulo three forces every row map to be nonconstant, with identical inverse images of \(S\). This also covers any initially constant column coordinates since the argument takes place on the reconstructed line. Finally two row readings \(u_i,u_j\) at the eligible point are unequal. Equality would give equal first roots by the common nonzero gap. [Order and row-read checks](../lean/WholeSquareFixedAxisSupport.lean)

## From a shared support to equality of two row maps

For any affine symmetry \(q\mapsto e(q)+t\) of \(S\), summing its three images gives \(3t=0\), since \(\sum S=0\). If a nonzero translation preserved \(S\), its orbit through \(P\) would be \(P,P+t,P+2t\) and exhaust \(S\). Summing those points would imply \(3P=0\). Thus once \(6P\ne0\) is known, the translation stabilizer is trivial. This argument uses the principal divisor sum directly. [Finite-support summation](../lean/WholeSquareFixedAxisSupport.lean)

For a surjective homomorphism \(f\) and a translate \(f+a\), the translations preserving the inverse image of \(S\) are exactly \(\ker f\). Pushing a preserving translation forward gives a translation of \(S\) by surjectivity. Since the inverse images agree, the two homomorphisms have the same kernel. Factoring through the common elliptic quotient gives a unique affine automorphism of \(Q_l\) relating the two maps and preserving \(S\). The kernel subgroups agree over the algebraic closure, and in characteristic zero this is equality of the kernel subgroup schemes. Both original maps and translations are rational, so the resulting affine comparison is rational by uniqueness. Its linear part is \(+1\) or \(-1\), the rational units of the geometric \(j=0\) endomorphism ring. It must fix \(P\), the unique rational point of \(S\). The positive sign gives \(t=0\). The negative sign would give \(t=2P\) and hence \(6P=0\). Thus the comparison is the identity as soon as \(6P\ne0\). The two equal row maps contradict the unequal row readings at the eligible point. [Common kernels and affine comparison](../lean/WholeSquareFixedAxisSupport.lean) · [Elliptic endomorphisms](https://doi.org/10.1007/978-0-387-09494-6)

To exclude \(6P=0\), work on the real rescaling \(Y^2=X^3+1\). At \(P\), \(Y=2/b-1>1\) and \(X>0\). The doubling formula is
\[
 X(2R)=\frac{X(R)(X(R)^3-8)}{4(X(R)^3+1)}.
\]
For a real nonzero 3-torsion point \(R\), the equality \(X(2R)=X(R)\) gives \(X(R)=0\) or \(X(R)^3=-4\). The latter would make \(Y(R)^2=-3\). If \(6P=0\) then \(2P\) is nonzero 3-torsion, since \(Y(P)>1\) rules out 2-torsion. Hence \(X(2P)=0\), which forces \(X(P)^3=8\), \(Y(P)=3\), and \(l=2\). But \(l=2\) would make each row a nonconstant positive rational three-term cubic progression. [Doubling algebra and midpoint exclusion](../lean/WholeSquareFixedAxisSupport.lean) · [Elliptic addition formulas](https://doi.org/10.1007/978-0-387-09494-6)

## Scope of the kernel result

Lean checks the order comparison, the finite-support sum, the common-kernel quotient, the identity of the two rationally compared maps, the real doubling algebra, distinct row readings and the midpoint exclusion. The group-theoretic obstruction accepts the precise geometry in \(\texttt{LineSupportRealization}\), derived above by taking a rational elliptic line in the closure of any putative infinite coset meeting the chart. With the existing \(\texttt{MordellLangInput}\) it yields \(\texttt{FixedTwoRatiosFinite}\). The theorem \(\texttt{finite_primitive_fixed_shapes}\) transfers this to integral grids by injective normalization and checks the inner-gap-over-span convention. Finiteness is qualitative for a supplied pair of shapes. A common finite shape menu for all primitive grids and an effective height cutoff are separate open steps. [Lean reduction](../lean/WholeSquareFixedAxisSupport.lean) · [Primitive normalization](../lean/WholeSquareProjectiveUniform.lean)
