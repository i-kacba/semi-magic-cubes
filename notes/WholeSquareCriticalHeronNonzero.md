# Polynomial height bound for a nonzero Heron discriminant

For a sorted positive integer root grid let \(x_i=g_{i0}\), \(z_i=g_{i2}\), \(a_i=g_{i1}-g_{i0}\), and \(H=g_{01}^3-g_{00}^3\). Suppose every \(a_i\le T\) and \(k=z_2-z_0\le K\). Put \(u=z_1-z_0,\ v=z_2-z_1\) and \(w=(v,-k,u)\). With \(h(X,Y,Z)=(Z-X-Y)^2-4XY\), define \(\Delta=h(w_0^2/a_0^3,w_1^2/a_1^3,w_2^2/a_2^3)\). If \(\Delta\ne0\), then
\[
 g_{22}\le175000000000000\,(T+K)^{71}.
\]
The bound uses the exact additive cube-grid equations and the existing fourth-power gap inequality. [Grid theorem](../lean/WholeSquareCriticalHeronNonzero.lean) · [Fourth-power gap inequality](../lean/WholeSquarePrimitiveFiniteness.lean)

Set \(S=T+K\), \(b=x_2\), \(Z=g_{22}\), and \(A=a_0a_1a_2\). The common gap equation \(H=(x_i+a_i)^3-x_i^3\), with \(1\le a_i\le S\), \(1\le x_i\le b\), gives
\[
 b^2\le H\le7S^3b^2,\qquad
 0\le H-3a_ix_i^2\le4S^3b,\qquad
 0\le H^3-27a_i^3x_i^6\le588S^9b^5.
\]
Also \(Z^4<H^3\) implies \(Z\le H\). Define the integer coordinates \(E_i=w_i^2(A/a_i)^3\), where \(A/a_i\) is the product of the other two steps. The integer \(h(E_0,E_1,E_2)=A^6\Delta\) is exactly the integer discriminator from the zero branch. Hence \(H^6\le |h(B_0,B_1,B_2)|\) for \(B_i=H^3E_i\). [Polynomial estimates](../lean/WholeSquareCriticalHeronNonzeroBounds.lean) · [Integer discriminator and zero branch](../lean/WholeSquareCriticalHeronZero.lean)

The weights satisfy the exact residual identity
\[
 \sum_i w_i x_i^3=\sum_i w_i z_i^3=uvk(z_0+z_1+z_2).
\]
The first equality uses the common cube difference between columns \(0\) and \(2\). Put \(U_i=w_i x_i^3\) and \(C_i=27A^3U_i^2\). Each \(|U_i|\le Sb^3\), and \(|\sum_i U_i|\le3S^3Z\). Heron's factorization on \(U_i^2\) has \(\sum_i U_i\) as one factor, and the other three factors have absolute values at most \(3Sb^3\). Quadratic homogeneity and \(Z\le7S^3b^2\) give
\[
 |h(C_0,C_1,C_2)|\le 413343\,S^{27}b^{11}.
\]
Meanwhile \(E_i\le S^8\), \(0\le C_i\le B_i\le343S^{17}b^6\), and \(B_i-C_i\le588S^{17}b^5\). For any two of the coordinates the difference of products is bounded by twice the coordinate cap times the error cap. Expanding Heron's quadratic with three square terms and three cross terms gives a Lipschitz bound with factor \(18\). Adding this error to the last displayed inequality gives
\[
 b^{12}\le H^6\le |h(B_0,B_1,B_2)|\le 5000000\,S^{34}b^{11}.
\]
Cancellation of \(b^{11}>0\) gives the bound on \(b\). Substituting it into \(Z\le7S^3b^2\) yields the stated coefficient and exponent. [Kernel transcript and pinned sources](../evidence/WholeSquareCriticalHeronNonzero.kernel.log)

Use \(\mathtt{grid\_height\_cleared}\) with the shared integer discriminator or \(\mathtt{grid\_height}\) with the rational discriminator. This estimate concerns the first pair of columns and supplies the nonvanishing branch of the wider gap argument.
