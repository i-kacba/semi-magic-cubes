# A six-gap determinant inequality and the least primitive gap

No absolute upper bound for the least gap is obtained. For every sorted positive integral additive cube grid let \(D=\det(g)>0\) be the determinant of its integer **roots**, \(Z=g_{22}\), \(H\) the least of the six positive cube differences, and \(\Delta\) their product. The new unconditional estimates are
\[
  D^6<\Delta,\qquad Z^{12}<\Delta .
\]
For every positive common divisor \(m\mid D,\Delta\), set \(R=\Delta/m\). Then
\[
  R^6>\Delta^5\ge 4^5H^{30},\qquad R>Z^{10}.
\]
In particular these hold for the smallest possible residual \(R=\Delta/\gcd(D,\Delta)\), the numerator of \(\Delta/D\) in lowest terms, and for the explicit prime-power credit divisor \(M\). The previous largest-root bound was \(Z^5<3\Delta/M\). The verified gap floor \(H\ge 10^7\) now implies \(R>3\cdot10^{35}\), since \(3^6<4^5\). None of these inequalities requires primitivity. [Lean proofs](../lean/WholeSquareUniformGap.lean) · [Earlier height credit and gap floor](../lean/RootHeightCredit.lean) · [Factorization of the prime-power residual](../lean/ResidualGapProduct.lean)

## Why the two axis estimates multiply

Write \(V_{ij}\) for the vertical cube gap between rows \(i<j\) in any column, and \(A_{sl}\) for the horizontal gap between columns \(s<l\) in any row. For an ordered root rectangle \(\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\), additivity gives
\[
 (bc)^3-(ad)^3=(b^3-a^3)(c^3-a^3)>0.
\]
Thus every such minor \(ad-bc\) is strictly negative. Also \((bc-ad)^3<(b^3-a^3)(c^3-a^3)\), since \((u-v)^3<u^3-v^3\) for \(u>v>0\).

Subtract row 1 from row 2. Write \(t_j=g_{2j}-g_{1j}>0\) and \(c_{sl}=g_{0l}g_{1s}-g_{0s}g_{1l}>0\). Expanding along row 2 gives the cancellation
\[
 0<D=t_1c_{02}-t_0c_{12}-t_2c_{01}<t_1c_{02}.
\]
Now \(t_1^3<V_{12}\) and \(c_{02}^3<A_{02}V_{01}\). Applying the same argument to the transpose yields
\[
 D^3<V_{01}V_{12}A_{02},\qquad D^3<A_{01}A_{12}V_{02}.
\]
Their product uses every axial gap exactly once. Since \(m\le D\), \(m^6<\Delta=mR\), hence \(m^5<R\) and \(\Delta^5<R^6\). On each axis the outside gap is the sum of its adjacent gaps, so \(\Delta\ge4H^6\). [Minor, two axis estimates and residual](../lean/WholeSquareUniformGap.lean)

For the height estimate, take \(0<a<b<Z\) along the last column. Integrality gives \(b^3-a^3>b^2\), \(b\ge2\) and \(Z\ge b+1\). Hence \((b-1)Z^3\ge(b-1)(b+1)^3>b^4\), or \(b(Z^3-b^3)>Z^3\). The product of that column's three gaps exceeds \(b^2(Z^3-b^3)^2>Z^6\). The last row gives the other factor. [Integer triple lemma and height consequence](../lean/WholeSquareUniformGap.lean)

## What would produce an effective list

For the reduced numerator \(R\), an **explicit** absolute upper estimate \(R\le C H^{5-\varepsilon}\) on primitive full grids, with known \(\varepsilon>0\), would imply
\[
    H^\varepsilon<C/4^{5/6}.
\]
For the integral case \(R\le C H^4\), Lean proves \(3H<C\), giving the explicit cutoff \(H\le\lfloor(C-1)/3\rfloor\) for integer \(C\). Equally, \(R\le C Z^9\) would give \(Z<C\). The missing input is an upper estimate, including the constant. With \(m=\gcd(D,\Delta)\), the fourth-power estimate asks for the **lower** bound \(\gcd(D,\Delta)\ge \Delta/(C H^4)\). With the explicit divisor \(M\), the noncredited prime powers must be bounded collectively, including those at primes dividing a root and those from incompatible ratios at split primes. The existing residue-layer estimate counts divisible cells prime by prime. The nine rectangle conditions constrain rational ratios independent of dilation. Neither supplies the required upper estimate. [Fourth-power implication](../lean/WholeSquareUniformGap.lean) · [Prime-by-prime residual](../lean/ResidualGapProduct.lean) · [Residue layers](../lean/WholeSquareFlats.lean) · [Rectangle conditions](../lean/WholeSquareRectangleQuotients.lean)

The exponent five is also the degree of the archimedean ratio in units of cube gaps. Scaling every root by \(t\) multiplies \(D,\Delta,H,\Delta/D\) by \(t^3,t^{18},t^3,t^{15}\), respectively. A saving for primitive grids must use arithmetic beyond this homogeneity. The previous primitive eight-cube construction makes all six gaps simultaneously arbitrarily large. For instance its secant example has root rows \((72,165,618),(115,178,619),(675,678,x)\), with \(x^3=543202659\) strictly between \(815^3\) and \(816^3\). Its real determinant is \(12656781-6159x\), hence irrational. The decisive use of the ninth integral root here is that the determinant is an integer admitting arithmetic divisors. [Eight-cube family](one_magic_transversal.md) · [Checked example and determinant computation](../evidence/WholeSquareUniformGap_kernel.log)

## Literature and moving prime support

- **GCD estimates.** Corvaja–Zannier, Corollary 1, fixes a finitely generated subgroup \(\Gamma\subset\mathbf G_m^2(\overline{\mathbb Q})\). For multiplicatively independent integer \(S\)-units \(u,v\) in a fixed group, the gcd estimate \(\gcd(u-1,v-1)<\max(u,v)^\epsilon\) has finitely many exceptions depending on \(\epsilon,\Gamma\). Its direction is an upper bound on a gcd. Its fixed-group hypothesis also matters independently. For \(n>27\) take \(u=(n+1)^3,\ v=(2n+1)^3\). Their bases are coprime integers greater than one, hence multiplicatively independent. Both differences are divisible by \(n\), and \(\max(u,v)<\gcd(u-1,v-1)^4\). Thus the estimate with \(\epsilon=1/4\) fails on an unbounded sequence if the underlying group can vary. The two divisibilities and the strict fourth-power comparison are kernel-checked. [Corvaja–Zannier, introduction and Corollary 1](https://arxiv.org/html/math/0311030) · [Moving-support counterexample](../lean/WholeSquareUniformGap.lean)
- **Unit equations.** Evertse–Schlickewei–Schmidt fixes a characteristic-zero field, nonzero coefficients and a subgroup of \((K^\times)^n\) of finite rank \(r\). The number of solutions of \(\sum a_i x_i=1\) having no vanishing subsum is at most \(\exp((6n)^{3n}(r+1))\). The number is uniform in groups of that rank **per group**. The union over changing groups need not be finite, and the bound on cardinality does not enumerate heights. For example the positive solutions \((n/(n+1),1/(n+1))\) each lie in the cyclic subgroup generated by that tuple. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604) · [Project's fixed-support application](RowUnitFiniteness.md)
- **Effective superelliptic bounds.** Bérczes–Evertse–Győry bound the heights of \(S\)-integral solutions of \(f(x)=by^m\) over a fixed number field, for a polynomial of nonzero discriminant and a nonzero \(S\)-integer \(b\), with \(\deg f>2\) for \(m=2\) or \(\deg f>1\) for \(m>2\). Their explicit constants depend on the coefficient heights and on the prime ideals of \(S\). Even over \(\mathbb Q\) with ordinary integers, the row or gap parameters enter those coefficients. Such a theorem gives effective bounded-parameter searches and supplies no absolute \(C\) in the inequality above. [Bérczes–Evertse–Győry, Theorems 2.1–2.2](https://arxiv.org/abs/1301.7168) · [Fixed-gap specialization](one_gap_siegel.md)

The determinant and gcd results are unconditional inequalities. Primitive finiteness, an absolute numerical \(B\), and an exhaustive list remain open.
