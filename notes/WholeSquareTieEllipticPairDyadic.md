# Dyadic approximation on the fixed elliptic curve

The bound \(\max(|n|,|m|,|\ell|)\le19\,100\) follows with the same projective height inputs and with multiplication surjectivity removed from the assumptions. Doubling suffices to approximate the real scalar in the orthogonal height estimate. The checked composition with the seven-period certificate then excludes the Plane branch given those geometric inputs. [Lean](../lean/WholeSquareTieEllipticPairDyadic.lean) · [Plane sieve](../lean/WholeSquarePlaneFiniteSieve.lean)

For a finite target \((u,b)\) on \(E:y^2=x^3+9\), choose a root \(x\) of
\[
  X^4-4uX^3-72X-36u
\]
over \(\overline{\mathbb Q}\). If \(x^3=-9\), the left side evaluates to \(-81x\), which would force \(x=0\). Thus a square root \(y\) of \(x^3+9\) is nonzero. The tangent formula gives abscissa \(u\) for \(2(x,y)\). Its ordinate is \(b\) or \(-b\), so choosing the sign of \((x,y)\) gives the desired target. The origin is its own preimage. This proves surjectivity of doubling and, by iteration, of every multiplication by \(2^k\).

Fix an integral direction \(v\) and put \(s=(a\cdot v)/\|v\|^2\). For each \(k\), take \(U_k\) with \([2^k]U_k=\bar B\), set \(m_k=\lfloor2^k s\rfloor\), and put \(t_k=[-m_k]U_k\). Then \(P_{k,i}=[a_i]\bar B+[v_i]t_k\) belongs to the translated image, and the quadratic height law gives
\[
 \sum_i\widehat h(P_{k,i})=
 \left(\sum_i\bigl(a_i-(m_k/2^k)v_i\bigr)^2\right)\widehat h(\bar B).
\]
Since \(0\le s-m_k/2^k<2^{-k}\), the upper estimate on the essential minimum passes to the exact orthogonal residual by continuity. The limit is a real height estimate. The existence of a translating point with \([\|v\|^2]t=[-a\cdot v]\bar B\) for an arbitrary \(v\) is outside this argument.

The pinned Mathlib has projective point models and division polynomials with leading-degree results. Its elliptic-curve API supplies the nonsingular tangent formula, while multiplication as a projective morphism and the general division-polynomial evaluation identity needed for this proof were unavailable. The module uses only the explicit doubling formula and existence of polynomial roots. [Projective points](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/Projective/Point.lean) · [Division polynomials](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean) · [Leading degrees](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Degree.lean)

The kernel checks the quartic and its nonvanishing denominator, both signs of the doubling lift, the dyadic translate construction, convergence of the scalar, the bound for the essential minimum, and the full composition through `surface_index_box` and `no_plane_of_arm_bound`. The `Geometry` input still supplies the normalized quadratic height and the projective degree, torsion density and point comparison bounds, Zhang inequality, and isolated arithmetic Bézout estimate. [Previous geometry audit](WholeSquareTieEllipticPairEffectiveReview.md) · [Pinned audit](../evidence/WholeSquareTieEllipticPairDyadic.kernel.log)
