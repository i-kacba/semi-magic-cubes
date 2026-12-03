# Faltings for the fixed spectral and shift sextics

`SpectralFiniteness` concerns every rational parameter \(\rho\ne0,-1\). Its set `specAbscissae` records positive rational \(x\ne1\) for which

\[
  y^2=(1-x^3)(1+\rho-x^3).
\]

The two physical charts used for the smaller-denominator criterion have \(-1<\rho<0\), including at grid ties. The change \(y=(1-x^3)z\) with inverse \(z=y/(1-x^3)\) identifies the indicated open set with \((1-x^3)(z^2-1)=\rho\). The branch point \((1,0)\) on the sextic is excluded by this inverse. The source definition imposes no extra deletion at an abscissa satisfying \(x^3=1+\rho\). [Source definition](../lean/WholeSquareSpectralNorm.lean) · [Physical charts](../lean/WholeSquareSpectralDenominator.lean) · [Exact open-set correspondence](../lean/WholeSquareSpectralFinitenessBridge.lean)

## The smooth completion

For \(A=-(2+\rho)\) and \(B=1+\rho\) the right-hand side is \(f(x)=x^6+A x^3+B\). More generally assume \(B\ne0\) and \(A^2-4B\ne0\). Over the algebraic closure, the two distinct nonzero roots of \(t^2+At+B\) have three distinct cube roots each. Thus \(f\) has six simple zeros and cannot be a square in \(\overline{\mathbb Q}(x)\), where any square has even order at every zero. Conversely, \(B=0\) gives a common zero of \(f\) and \(f'\) at zero, and \(A^2=4B\) gives the square \((x^3+A/2)^2\), with a multiple root over the algebraic closure. These are precisely the two exclusions in the smooth-sextic input. In the spectral case the two scalar tests are \(1+\rho\ne0\) and \(A^2-4B=\rho^2\ne0\). [Six distinct roots and Jacobian test](../lean/WholeSquareSpectralFinitenessBridge.lean)

Over the two standard affine opens of \(\mathbb P^1_{\mathbb Q}\), take the spectra of

\[
  \mathbb Q[x,y]/(y^2-f(x)),\qquad
  \mathbb Q[u,v]/(v^2-1-Au^3-Bu^6).
\]

They glue through \(u=x^{-1}\), \(v=x^{-3}y\). The equations are monic quadratics in the ordinates, so the two algebras are free of rank two over their base charts. The glued morphism to \(\mathbb P^1\) is finite of degree two. It is proper and projective since the base is projective and finite morphisms are projective. The nonsquare test gives a field at the geometric generic point. Each affine algebra injects into this field because it is free over its base, so the curve is geometrically integral. Both charts are smooth by the Jacobian criterion. In the second chart, above \(u=0\), the two points \(v=\pm1\) are rational and smooth, and the map is unramified there since \(2v\ne0\). At each affine branch value \(a\) the local relation is \(y^2=(x-a)f_1(x)\), where \(f_1(a)\ne0\). Then \(y\) is a uniformizer and \(x-a\) has order two. Away from the zeros of \(f\), the derivative in \(y\) is nonzero and the map is unramified. [Rank-two algebras and overlap](../lean/WholeSquareSpectralSexticAtlas.lean) · [Jacobian and infinity fibre](../lean/WholeSquareSpectralFinitenessBridge.lean)

Riemann–Hurwitz now gives \(2g-2=2(-2)+6=2\). The two affine opens also give a direct calculation of \(H^1(C,\mathcal O_C)\). On the overlap, sections are \(a(x)+b(x)y\) with Laurent polynomial coefficients. In the constant summand the images from the charts span every Laurent monomial. In the \(y\)-summand they span the powers \(x^n\) for \(n\ge0\) and \(n\le-3\), since \(v=x^{-3}y\). The cokernel is exactly two-dimensional, with representatives \(x^{-1}y\) and \(x^{-2}y\). Lean computes the residual coefficients, identifies their common kernel with the coboundaries, and proves `cech_finrank`. The identification with sheaf cohomology uses the affine Čech theorem in the written argument. [Čech coefficient calculation](../lean/WholeSquareSpectralSexticAtlas.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

At \(\rho=0\) the sextic is the union of the two graphs \(y=\pm(x^3-1)\). At \(\rho=-1\) its equation is \(y^2=x^3(x^3-1)\), and dividing the ordinate by \(x\) away from zero gives \(w^2=x(x^3-1)\). This squarefree quartic has a smooth completion of genus one. For the original positive chart the existing `exceptional_parameter` gives \(0<1/x<1\) and \((1/x)^3+(1/z)^2=1\). The exclusion of that last elliptic slice uses the separately cited rational-point classification. Neither boundary parameter enters the fixed-sextic Faltings argument. [Both degenerations in Lean](../lean/WholeSquareSpectralFinitenessBridge.lean) · [Original boundary calculation](../lean/WholeSquareSpectralNorm.lean) · [Elliptic input](multiplicative_normalization.md)

## Using the reduction

Faltings gives finitely many rational points on the smooth completion for each fixed pair \((A,B)\) in the stated scope. Restricting to the first chart supplies `SmoothSexticFiniteness`. `spectral_finiteness` then projects the finite set of rational pairs to the abscissae and applies the two source filters. The same `SmoothSexticFiniteness` also supplies `ShiftFiniteness` through the existing shift bridge. [Faltings](https://doi.org/10.1007/BF01388432) · [Shift reduction](../lean/WholeSquareShiftFinitenessBridge.lean)

The new `finite_from_norm_menu`, `finite_small_denominator` and `finite_iff_common_support` wrappers each take the common sextic input once. They retain `FibreFinite` for the separate cubic rectangle cover of genus four. The support wrapper also takes `UnitEquationFinite`. The proofs yield qualitative finiteness for the stated menu or support hypothesis and supply no uniform bound on the physical parameters. [Lean wrappers](../lean/WholeSquareSpectralFinitenessBridge.lean) · [Rectangle cover](WholeSquareCanonicalPrimitive.md#the-metric-and-its-critical-exponent) · [Support criterion](WholeSquareSpectralCorrespondence.md)

The pinned check covers the algebra of the two charts, the Laurent overlap and Čech coefficients, all source-coordinate reductions, and the applications of the explicit finiteness inputs. The gluing as a scheme over \(\mathbb Q\), the genus identification as a geometric invariant, and Faltings remain in the written proof. The pinned Mathlib provides Laurent localization and the monic quotient power basis. It has no ready-to-use hyperelliptic genus theorem or Faltings declaration. [Lean audit](../evidence/WholeSquareSpectralFinitenessBridge.kernel.log)
