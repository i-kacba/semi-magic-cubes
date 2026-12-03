# The actual real elliptic logarithm

For every nonzero real gap \(d\), use the model \(Y^2=X^3-432d^2\) and its Mathlib group of nonsingular points. The affine ordinate \(t\) determines the unique abscissa \(X(t)=(t^2+432d^2)^{1/3}\). Write
\[
\rho_d(t)=\frac{1}{3X(t)^2},\qquad
J_d(t)=\int_0^t\rho_d(u)\,du,\qquad
H_d=\int_0^\infty\rho_d(u)\,du.
\]
The actual logarithm sends the identity to zero and the point of ordinate \(t\) to \(18(H_d-J_d(t))\bmod 36H_d\). The normalization gives the positive Fermat tail at each mark. Negating the logarithm reverses that orientation.

For translation by the point of ordinate \(b\), the slope \((X(t)^2+X(t)X(b)+X(b)^2)/(t+b)\) gives the actual secant and the nonvertical tangent. If \((U,V)\) are the sum coordinates, differentiation gives \(V'=U^2/X(t)^2\). Thus \(J_d(V)-J_d(t)\) is constant on each of the two bands separated by \(t=-b\). As \(t\) goes down to \(-b\) from above, \(V\) tends to \(-\infty\). The two constants follow from that limit and reflection. Their difference is the unscaled period \(2H_d\), and the vertical sum gives the identity class. The lift strictly decreases through the open period interval, giving injectivity.

For a positive mark with \(u^3=w+a\), \(v^3=w+b\), \(a<b\), the ordinate is \(36(u^2+uv+v^2)(u+v)\). Its derivative with respect to \(w\) is \(24(u^2+uv+v^2)^2/(u^2v^2)\). The positive half-line above the offset maps onto the corresponding ordinate half-line, so integrating \(18\rho_d\,dY\) gives the improper Fermat tail. The point of ordinate \(36d\) for \(d>0\) has order three by the actual tangent law, and its lift is one third of the period. Every positive mark has larger ordinate and hence lies strictly inside that third. [Actual logarithm and tail matching](../lean/WholeSquareAxialRealLogTranslation.lean)

The rational base-change homomorphism sends the actual rational marked coordinates to their real casts, and it is injective. `rational_mark_relation_iff` gives the equivalence between a relation of three rational marks and a multiple of the corresponding period. Dividing the cube parameters of a row by \(m^3\) multiplies its tail by \(m\). The determinant argument therefore allows each row to use its own reduced model and the corresponding rational roots with denominators.

`on_grid` applies this to the actual six reduced marked triples of a sorted positive integral cube grid, by using either axis. If an integer vector \(n\) gives a relation on each of the three triples of that axis and
\[
|n_0|\leq 3,\qquad |n_0+n_1|\leq 3,\qquad |n_0+n_1+n_2|\leq 3,
\]
then \(n=0\). Clearing root denominators and taking primitive content gives the integral representative to which this statement applies. [Actual grid theorem](../lean/WholeSquareAxialRealLogGrid.lean) · [Pinned audit](../evidence/WholeSquareAxialRealLog.kernel.log)

