# Four axial gaps at the smallest corner

Let \(A=g_{00}\) be the smallest root of a sorted additive cube grid. Let \(B_1,B_2,C_1,C_2\) be the other roots in its row and its column. The rational parameter
\[
 Q=\prod_{t\in(B_1,B_2,C_1,C_2)}
       \frac{t^3-A^3}{t^3}
\]
lies strictly between zero and one. For \(u=A g_{11}/(B_1 C_1)\) and \(v=A g_{22}/(B_2 C_2)\) the rectangle identity gives
\[
 Q=(1-u^3)(1-v^3).
\]
The two products use the same common corner. Equal products on two transversals leave these formulas valid.

## A fixed parameter

For any positive rational pair satisfying this last equation put \(X=u/v\) and \(Y=2u^3-(X^3+1)\). Then
\[
 Y^2=X^6+(4Q-2)X^3+1.
\]
The quadratic discriminant \(16Q(Q-1)\) is nonzero. The two coordinates recover \(u^3=(Y+X^3+1)/2\) and \(v=u/X\). Thus a finite set of rational points on this smooth genus-two curve gives finitely many candidate pairs of rectangle ratios. The [rectangle fibre argument](../lean/WholeSquareScoreSexticLift.lean) applies the same form of smooth-sextic finiteness to each rectangle. Its two normalized axis roots determine the corresponding pair \((B_j/A,C_j/A)\). Once all four are known, the additive cube equations and primitive normalization determine the grid. [Primitive reconstruction](../lean/WholeSquareCanonicalFibres.lean)

## The remaining integer estimate

Write \(W=B_1B_2C_1C_2\), \(N=\prod_{t}(t^3-A^3)\). The exact reduced denominator is \(W^3/\gcd(W^3,N)\). A uniform bound on this quotient is equivalent to finiteness of the entire primitive family, assuming smooth-sextic finiteness. A numerical bound would give an explicit finite list of \(Q\) values. Faltings supplies the stated finiteness over each value. The proof leaves the global quotient bound and effective enumeration of the roots over a given value open. [Lean statements](../lean/WholeSquareCornerComplementProduct.lean) · [Kernel output](../evidence/WholeSquareCornerComplementProduct.kernel.log) · [Faltings, Inventiones 73 (1983)](https://doi.org/10.1007/BF01388432)
