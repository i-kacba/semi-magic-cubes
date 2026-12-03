# Unitarity triangles for a semi-magic square of cubes

Let \(x_{ij}>0\) be the rational roots in the **original** semi-magic square, \(m_{ij}=x_{ij}^3\) and \(S\) the common row and column sum. The entries of \(m/S\) are the squared moduli of a complex unitary matrix if and only if the three lengths \(\sqrt{m_{ij}m_{kj}}/S\) for two distinct rows close a triangle. Necessity follows from orthogonality. For sufficiency, choose the phases of the second row to close the triangle against a positive first row. Both rows have unit norm. Their unit orthogonal complement gives the third row, whose squared moduli are prescribed by the column sums. The same construction with real signs requires a degenerate triangle. This characterization is a written input. [Dunkl and Życzkowski, Section 3](https://arxiv.org/abs/0909.0116)

For the two rows put \(A=x_{i0}x_{k0}, B=x_{i1}x_{k1}, C=x_{i2}x_{k2}\). The unnormalized Heron discriminant is
\[
 J=4A^3B^3-(A^3+B^3-C^3)^2 .
\]
It is \(16S^4\) times the squared area when the normalized triangle exists. The common-sum constraints make \(J\) the same for all nine rectangles. The two unused diagonals have no prescribed sum. If \(P\) is the product of the four corner roots and \(t\) the sum of the two squared unnormalized side lengths for its columns minus the third, then
\[
 t^2+J=4P^3,\qquad
 (X,Y)=(4P,4t),\qquad Y^2=X^3-16J.
\]
Thus all nine labelled points lie on one Mordell curve, in either sign chamber. For \(w^2=-J\), the element \((t+w)/(2P)\) has norm \(P\); when \(-J\) is a rational square the same formula holds in the split quadratic algebra. This identity concerns the product of the four corner roots. A lift over the quadratic field with prescribed individual entry norms requires additional arithmetic. [Common discriminant, nine points and norm identity](../lean/WholeSquareUnitaryCubes.lean)

## The boundary is empty for rational cubes

If \(J=0\), put \(a=A/C,\ b=B/C,\ p=(1+a^3-b^3)/2\). The boundary equation gives \(p^2=a^3\) and \((1-p)^2=b^3\). Consequently \((p/a)^3=p\) and \(((1-p)/b)^3=1-p\). These are two nonzero rational cubes summing to one, excluded by Fermat's theorem at exponent three. The common Mordell curve is therefore nonsingular for every eligible grid. The real orthogonal lift is excluded. Positive unistochastic tables use the strict chamber \(J>0\). Positivity and the six equal sums alone permit both signs, as shown by two positive distinct value tables in the formal check. Their entries have real cube roots. [Boundary theorem and sign controls](../lean/WholeSquareUnitaryCubes.lean) · [Lean 4.33.1 axiom audit](../evidence/WholeSquareUnitaryCubes.kernel.log)

To obtain a uniform bound for all primitive squares one would need a result on the nine marked rational points as \(J\) varies, including the negative chamber. The formula for \(J\) in the two-offset parametrization of a fully magic square has additional diagonal hypotheses. The unitary construction gives no numerical bound for the square's height at this stage.
