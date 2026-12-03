# Spectral maps and degrees over function fields

Let \(C\) be the smooth projective normalization of a characteristic-zero family of projective grids meeting the eligible locus. Choose a spectral card off the tie and write \(b=1+\rho\). The three opposite positions have coordinates
\[
 x_s=k/s,\qquad z_s=(2X_s-B-C_1)/(B-C_1),\qquad
 (1-x_s^3)(z_s^2-1)=\rho .
\]
Here \(B,C_1\) are the nonpivot characteristic branches. The parameter \(\rho\) is the same at all three positions. Work over \(\mathbb C\) for the geometric assertions. A family over \(\mathbb Q(t)\) with an eligible real arc extends to this setting. [Physical cards and exact reconstruction](WholeSquareSpectralNorm.md)

## A constant card

For fixed \(b\ne0,1\), put \(Y_s=(1-x_s^3)z_s\). The hyperelliptic equation is \(Y_s^2=(1-x_s^3)(b-x_s^3)\). The two cubic factors give six distinct branch points and the degree at infinity is even, so the smooth model has genus two. The coordinate \(x_s\) has degree two on this model. The ratio \(z_s^2=(b-x_s^3)/(1-x_s^3)\) shows that \(z_s\) has a simple pole at each of the three branch points above \(x_s^3=1\) and no other poles. Its degree is three. A nonconstant map from \(C\) to this fixed curve of degree \(e_s\) therefore gives
\[
 2e_s\le 2g(C)-2,\qquad
 \deg x_s=2e_s\le2g(C)-2,\qquad
 \deg z_s=3e_s\le3(g(C)-1).
\]
In genus zero or one every one of the three spectral points is constant. Two opposite scores are distinct at an eligible parameter. Their points recover both remaining same-parity scores relative to the pivot, and the third opposite point supplies the remaining ratio. All six projective scores are then constant. If the grid family is still nonconstant it maps to the fixed score fibre, whose smooth model through the eligible locus has genus 82. Riemann–Hurwitz forces \(g(C)\ge82\). In particular \(\rho\) varies on **each** nondegenerate card of any nonconstant rational grid family. The constant exceptional values are excluded for such a family by its eligible rational specializations and the degeneration test on a physical card. [Genus-82 fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Degeneration](WholeSquareSpectralNorm.md)

## Moving cards and contact budgets

Write \(d_x=\deg(x_s)\), \(d_z=\deg(z_s)\), and \(m=\deg(\rho)>0\). At a pole of \(x_s\) of order \(n\), the order of \(z_s^2-1\) is \(3n+\operatorname{ord}_p\rho\). If positive, this is the contact with \(1\) or \(-1\), contributing its order minus one to the ramification of \(z_s\). At a pole of \(z_s\) of order \(n'\), a positive \(2n'+\operatorname{ord}_p\rho\) is the contact of \(x_s\) with one of the three cube roots of unity. Away from the zeros and poles of \(\rho\) these contacts have orders exactly \(3n\) and \(2n'\), respectively. In particular the second contact is even. For both coordinate maps nonconstant, summing the contributions at the indicated poles and using Riemann–Hurwitz gives
\[
 2d_z+2g(C)-2 \ \ge\ 2d_x-m,\qquad
 2d_x+2g(C)-2 \ \ge\ d_z-m.
\]
For the first inequality the unsimplified lower term is \(3d_x-\#\{\text{poles of }x_s\}-m\). The error \(m\) bounds the sum of the negative orders of \(\rho\). The proof of the second uses the exchanged weight two and poles of \(z_s\). If \(z_s\) is constant then \(m=3d_x\); if \(x_s\) is constant then \(m=2d_z\). These identities follow from the spectral equation with its nonzero factors, including at the generic point. [Lean contact budget](../lean/WholeSquareSpectralFunctionField.lean)

On any moving card the quotient moduli coordinate \(q=b/(b-1)^2\) has degree \(2m\), and the product of the two elliptic quotient invariants has degree \(8m\). They are compositions with fixed rational functions of degrees two and four. If \(d\) is the projective root-coordinate degree, then \(m\le18d,\ d_x\le3d,\ d_z\le9d\), by their presentations as ratios of homogeneous score expressions of those degrees. These upper bounds allow cancellation. They supply no reverse bound for \(d\) through one card. [Moduli formula](WholeSquareSpectralModuli.md)

## A genus-two height inequality for moving points

There is also a bound linear in \(m\) from a fixed geometric surface, valid even when the degree of the grid family grows. Take the smooth relatively minimal model \(S\to \mathbf P^1_b\) of the genus-two generic curve. It is smooth over \(b\notin\{0,1,\infty\}\), where the monic sextic gives six disjoint geometric branch points. The family is nonisotrivial. The cross ratios of the three fixed roots of unity and a root of \(b\) vary, whereas a single genus-two curve has only finitely many ordered branch cross ratios. Thus Tan's Theorem A applies to this fixed nontrivial fibration with at most three singular fibres. For an algebraic point corresponding to a horizontal curve with normalization \(\Gamma\), of base degree \(n\), it gives
\[
 h_{K_{S/\mathbf P^1}}(P)\le
 3\left(\frac{2g(\Gamma)-2}{n}+9\right)-K_{S/\mathbf P^1}^2 .
\]
The bound with \(9\) covers both the semistable and the nonsemistable alternatives. [Tan, Theorem A](https://arxiv.org/abs/alg-geom/9502011)

The relative canonical height differs from \(\deg(x_s|_\Gamma)/n\) by an absolute constant for this one surface. Indeed \(dx/Y\) on the generic genus-two curve has one zero at each point above \(x_s=\infty\), so the canonical divisor is \(x_s^*(\infty)\). Resolve the rational map \(x_s\) on the surface. The two line bundles then differ, after a principal divisor, by a divisor supported on finitely many vertical components. Bounding that divisor above and below by whole fibres bounds its intersection with every horizontal curve by \(C_0 n\) in absolute value. The same argument applies to \(2\deg(z_s|_\Gamma)-3\deg(x_s|_\Gamma)\), because twice the polar divisor of \(z_s\) on the generic curve is the pullback of \(x_s^3=1\), linearly equivalent to \(3x_s^*(\infty)\).

Let \(\Gamma\) be the normalized image of the family in this surface and \(e=\deg(C\to\Gamma)\), so \(m=en\). Multiply the preceding height bound by \(m\) and use Riemann–Hurwitz for \(C\to\Gamma\). For constants \(K,K'\) depending only on the fixed spectral surface and the coordinate maps,
\[
 d_x\le 3(2g(C)-2)+Km,\qquad
 |2d_z-3d_x|\le K'm.
\]
One may take \(K\) at least \(27-K_{S/\mathbf P^1}^2+C_0\). In particular \(d_x+6\le Km\) on a rational family. This bounds the degrees of the spectral point maps once the moduli degree is bounded. The inequalities retain the geometric input in the written argument. Lean checks the degree transfer and contact inequalities. [Lean](../lean/WholeSquareSpectralFunctionField.lean)

## Scope for arithmetic grids

Two anchored genus-four pencils extend the moving-card estimates to the degree of the full grid map. They give \(d\le878\max(0,2g(C)-2)+6336m\), and \(d+1742\le6336m\) for rational \(C\). [Explicit models and degree bounds](WholeSquareSpectralPencilDegree.md)

A single spectral value and point at a physical grid form a rational point on a smooth genus-two fibre. Riemann–Hurwitz and the geometric height inequality concern horizontal curves and give no bound for this point's arithmetic height. The fixed-card application of Faltings gives finiteness for a supplied finite menu of \(\rho\)'s. An arithmetic argument using this criterion still needs a uniform finite menu or another rational-height bound, and an effective solution would also have to compute the eligible points on those fibres.
