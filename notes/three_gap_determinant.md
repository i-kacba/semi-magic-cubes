# The factor at 3 in the six-gap determinant

Let \(G=(x_{ij})\) be a \(3\times3\) integer matrix satisfying \(x_{ij}^3+x_{00}^3=x_{i0}^3+x_{0j}^3\) for every \(i,j\), with \(3\nmid x_{ij}\) at every entry. Take the three pairwise cube differences along its first column and the three along its first row. For sorted grids, all six gaps are positive. The theorem is
\[
\prod_{\substack{L\ \mathrm{among\ the\ six\ gaps}\\3\mid L}}
       3^{v_3(L)-1}\ \mid\ \det G.
\]
The product counts gaps with their multiplicities. The formal exponent uses natural subtraction, which gives zero on a noncolliding pair. The matrix theorem also allows unordered and repeated entries, using Lean's convention \(v_3(0)=0\). The sorted corollary uses the existing six indexed gaps directly. [Proofs](../lean/ThreeGapDeterminant.lean) · [Six-gap definition](../lean/SixGapProduct.lean) · [Original determinant claim](global_descent_determinant.md)

## Finite interpolation

Write \(a_i=x_{i0}\), \(b_j=x_{0j}\), \(c=x_{00}\). For every \(n\ge0\), there is a bivariate polynomial \(P\in\mathbb Z[X,Y]\) such that \(P(a_i,b_j)\equiv x_{ij}\pmod{3^{n+1}}\) simultaneously at all nine points. The linear polynomial \(F=X+Y-c\) is the initial approximation modulo 3. [Interpolation theorem](../lean/ThreeGapDeterminant.lean)

The step uses exact division on this finite set of nodes. If \(T(a_i,b_j)\equiv0\pmod3\) everywhere, there is an integer polynomial \(Q\) with \(T^3=3Q\) on the nodes. To see this, first observe that a table taking at most three values \(3s_0,3s_1,3s_2\) satisfies \(\prod_t(T-3s_t)=0\). Expanding expresses \(T^3/3\) as an integer polynomial in \(T\). This divisibility is preserved by sums and by multiplication by arbitrary polynomials, from the cube expansion.

Split \(T\) at the first row node \(a_0\). Its constant term \(T(a_0,Y)\) takes only three values, all divisible by 3. If all row nodes have the same residue, the factor \(X-a_0\) in the remainder has the same property. Otherwise choose \(a_k\) with the other nonzero residue and split the quotient again at \(a_k\). The second Newton coefficient takes only three values divisible by 3, since \(a_k-a_0\) is a unit modulo 3. The final remainder contains \((X-a_0)(X-a_k)\), which takes only three values divisible by 3. This proves the exact division used in the step.

Apply it to \(T=F-P\). The identities \(X^3+Y^3-c^3-F^3=-3(X+Y)(X-c)(Y-c)\) and \(F^3-P^3-(F-P)^3=3FP(F-P)\) give a polynomial whose values are \((x_{ij}^3-P(a_i,b_j)^3)/3\). Add this polynomial to \(P\). For a unit \(x\) and \(f\equiv x\pmod3\), the cube difference satisfies \((x^3-f^3)/3=(x-f)u\) with \(u\equiv x^2\equiv1\pmod3\). The update therefore gains a digit of precision.

## Determinant

For every integer bivariate polynomial, its evaluation determinant is divisible by the product of the two Vandermondes in the **root nodes** \(a_i,b_j\). Two Newton divisions in \(X\) factor out the lower triangular evaluation matrix with determinant \(\prod_{i<k}(a_k-a_i)\). The remaining three rows evaluate integer polynomials in \(Y\), giving the column Vandermonde. At each unit edge,
\[
v_3(x^3-y^3)\mathbin{\dot-}1=v_3(x-y),
\]
where the dot denotes truncated subtraction. Thus the sum of the six credited exponents gives a power of 3 dividing the product of the two root Vandermondes. Interpolate to that precision and use determinant congruence. [Polynomial determinant and transfer](../lean/ThreeGapDeterminant.lean) · [Univariate Vandermonde and determinant congruence](../lean/CompatibleGapDeterminant.lean) · [Edge valuation](../lean/EdgeProductThreeValuation.lean)

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, checked the module against formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All five public theorems report exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. The existence of a full sorted integer grid remains open.
