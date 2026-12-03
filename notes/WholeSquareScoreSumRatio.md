# One bounded denominator for all primitive cube grids

Let \(a,b,c\) and \(x,y,z\) be the two triples of products of three roots on the six transversals, in the order of `WholeSquareCyclicGrowth`. Their products and their sums of cubes agree. In every sorted positive candidate the strict inequalities \(0<a<x<z\) hold, even if \(b=c\) or \(x=y\). Define

\[
 r=\frac{x^3(a^3+x^3)}{z^3(a^3+z^3)},\qquad 0<r<1.
\]

## Two curves for the six transversal products

Put \(s=x/a,\ t=z/a,\ w=y/a\), and let \(u,v\) be the remaining even products divided by \(a\), in the order of `evenKey`. At fixed \(r\) the pair
\[
 (X,Y)=\bigl(1/t,(2s^3+1)/t^3\bigr)
\]
lies on \(Y^2=X^6+4rX^3+4r\). The constant term is nonzero and the quadratic discriminant \(16r(r-1)\) is nonzero. The two coordinates recover \(t\) and \(s\) uniquely over the rationals. A smooth sextic of this form has genus two.

At fixed \(s,t\), the remaining products satisfy \(uv=wst\) and \(u^3+v^3=w^3+A\), where \(A=s^3+t^3-1\). Consequently
\[
 (w,u^3-v^3)\ \in\ \{(X,Y):Y^2=X^6+(2A-4s^3t^3)X^3+A^2\}.
\]
The constant term is positive. The quadratic discriminant is \(16s^3t^3(s^3-1)(t^3-1)>0\). The ordinate and the trace recover \(u^3,v^3\) separately. This works also at a repeated root product, where the second ordinate can vanish.

## Direct reconstruction from the first curve

The two ratios on the rectangles through the smallest root and diagonal position \(j=1,2\) are exactly \(1/s\) and \(1/t\). This follows by cancelling the common cell in the pair of transversal products. Each fixed pair therefore specifies the ratios of two anchored rectangles. The two rectangles give the four relative axis roots and determine the primitive grid. `rectangle_ratios` and `finite_from_rectangle_menu` give this shorter route. It needs `FibreFinite`, the finiteness of the rational pairs on each fixed rectangle fibre. [Rectangle reconstruction](../lean/WholeSquareCanonicalFibres.lean) · [Kernel](../evidence/WholeSquareScoreSumRatio.kernel.log)

## Quantifiers and effectivity

The rectangle fibre also reduces to a smooth sextic. For a rectangle with normalized axes \(u,v\) and ratio \(j\), the equation \(j^3u^3v^3=u^3+v^3-1\) is quadratic in \(v^3\) at fixed \(u/v\). Completing the square gives the monic sextic with coefficients \(2-4j^3,1\). Consequently `rectangle_finite` and `transversal_finiteness` both follow from `SmoothSexticFiniteness`. The latter is a consequence of Faltings for smooth genus-two curves and is explicit in the final Lean statements. [Rectangle and transversal bridge](../lean/WholeSquareScoreSexticLift.lean) · [Kernel](../evidence/WholeSquareScoreSexticLift.kernel.log)

`finite_iff_uniform_denominator` proves that the primitive family is finite exactly when there exists **one** natural number bounding the reduced denominator of \(r\) on **every** grid. Given such a number \(B\), enumerate reduced fractions \(m/n\) with \(0<m<n\le B\). The curve argument supplies qualitative finiteness above each fraction. `finite_iff_uniform_minimum` allows each grid to use the smallest of this denominator and the two earlier spectral denominators. A uniform bound, effective enumeration of the rational points, and a search limit for the largest root remain open. [Integrated statements](../lean/WholeSquareScoreSingleDenominator.lean) · [Kernel](../evidence/WholeSquareScoreSingleDenominator.kernel.log)
