# A common divisor of the two score Vandermondes

For a sorted primitive grid take the two triples of transversal products of roots \(d=(a,b,c)\) and \(e=(x,y,z)\), with common product \(M\). Put \(X_i=d_i^3, Y_j=e_j^3\), and let \(\Delta\) be the product of the six axial cube gaps. In particular \(\Delta\) equals the difference between the second elementary symmetric functions of \(X\) and \(Y\). Define the integer
\[
 F_{ij}=(M/d_i)^3+(M/e_j)^3-2(d_i e_j)^3.
\]
Every \(F_{ij}\) is nonzero. Otherwise the three cubes form a rational arithmetic progression with positive middle term. The [signed cube-progression theorem](../lean/CubeProgressions.lean) forces the two outer roots to coincide. This gives \(d_i=e_j\), excluded by strict cross-parity inequalities even on a tie.

Let \(A_i=X_{i+1}-X_{i+2}\), with indices modulo three, and define \(B_j\) from \(Y\) in the same way. Write \(I_i=A_{i+1}A_{i+2}\), \(J_j=B_{j+1}B_{j+2}\). Equality of the traces and products gives
\[
 (X_i-Y_j)F_{ij}=Y_j I_i-X_i J_j.
\]
Thus \(\gcd(I_i,J_j)\) divides the left-hand side over the integers. The cubic polynomials with roots \(X\) and \(Y\) differ by \(\Delta T\), so \(\prod_j(X_i-Y_j)=-\Delta X_i\) and \(\prod_{ij}(X_i-Y_j)=-\Delta^3 M^3\). [Integral identities and nonvanishing](../lean/WholeSquareScoreFermatDefects.lean)

Set \(G=\gcd(\prod_i A_i,\prod_j B_j)\). The [integer divisibility lemma](../lean/WholeSquareScoreDerivativeGcd.lean) applied to all nine pairs gives
\[
 G^4\mid \Delta^3 M^3 \prod_{i,j}F_{ij}.
\]
There are no restrictions at 2 or 3 or at a prime dividing a root. On either tie, `tied_credit` includes the entire Vandermonde of the other triple, since the tied side's Vandermonde vanishes. For \(p\nmid\Delta M\) the entire contribution \(p^{4v_p(G)}\) divides the product of the defects. The size of that product, and the factors specific to just one Vandermonde away from the ties, still require bounds to obtain uniform finiteness. [Combined theorems](../lean/WholeSquareScoreFermatCredit.lean) · [Kernel output](../evidence/WholeSquareScoreFermatCredit.kernel.log)
