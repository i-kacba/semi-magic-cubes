# Vandermonde divisibility of the mixed minor

Let \(K=\texttt{WholeSquareMixedMinor.minor}(g)\). For arbitrary \(f\in\mathbf Z[T]\) and \(g_{ij}=f(A_i+B_j)\), the two axis Vandermondes divide \(K\) as a product. For integer cube grids this transfers the entire gap-product valuation to \(K\) at each inert prime that divides none of the nine roots. The remaining factors of the gap product carry more than \(243a^{16}/5\), where \(a=g_{00}\) is the smallest root.

## Polynomial evaluations

Put \(C_{ij}=g_{ij}-g_{i0}-g_{0j}+g_{00}\) for \(i,j\in\{1,2\}\). Telescoping the adjacent mixed differences in the definition of \(K\) gives \(K=C_{11}C_{22}-C_{12}C_{21}\). This is the two-by-two determinant after subtracting the first row and column in both directions. [Lean identity](../lean/WholeSquareMixedVandermonde.lean)

Write \(V(A)=(A_1-A_0)(A_2-A_1)(A_2-A_0)\), and \(V(B)\) similarly. The first and second divided differences of \(f\) at \(A_0+t,A_1+t,A_2+t\) give polynomials \(P(t),Q(t)\in\mathbf Z[t]\). Then
\[
\begin{aligned}
C_{1j}&=(A_1-A_0)\big(P(B_j)-P(B_0)\big),\\
C_{2j}&=(A_2-A_0)\left(P(B_j)-P(B_0)+(A_2-A_1)\big(Q(B_j)-Q(B_0)\big)\right).
\end{aligned}
\]
The two copies of \(P\) cancel in the determinant. This factors out \(V(A)\) and leaves the two-by-two determinant of the differences of \(P,Q\) evaluated at \(B_0,B_1,B_2\). Applying first and second divided differences to each of \(P,Q\) gives the other factor, \(V(B)\). The divided differences are polynomial expressions, so this also proves the divisibility with coincident nodes. The Lean proof reuses the divided-difference identities and proves the factorization directly for \(K\). [Lean polynomial theorem](../lean/WholeSquareMixedVandermonde.lean) · [Divided differences](../lean/CompatibleGapDeterminant.lean)

## Integer cube grids

For a sorted positive integer root grid take \(A_i=g_{i0}^3\) and \(B_j=g_{0j}^3-g_{00}^3\), so \(g_{ij}^3=A_i+B_j\) and \(V(A)V(B)=\Delta\), the product of the six positive axial cube gaps.

Let \(p\equiv2\bmod3\) be prime and assume all nine roots are \(p\)-units. Put \(v=v_p(\Delta)\). The case \(v=0\) is automatic. For \(v>0\), the totient \(\varphi(p^v)=p^{v-1}(p-1)\) is prime to three, so choose \(E\) with \(3E\equiv1\bmod\varphi(p^v)\). At this modulus every root is the \(E\)-th power of its cube. Thus the whole root grid is congruent to the polynomial grid \((A_i+B_j)^E\bmod p^v\). The polynomial theorem and congruence of the two-by-two determinant give
\[
p^{v_p(\Delta)}\mid K .
\]
This inference applies to every residue pattern under the unit hypothesis. [Lean congruence and inert credit](../lean/WholeSquareMixedVandermondeArithmetic.lean)

## Global consequence

Let \(d=\gcd(\Delta,K)\) and \(R=\Delta/d\). Positivity of \(K\) gives \(d\le K\). The archimedean estimate \(243a^{16}K<5\Delta\) and the equality \(\Delta=dR\) then give
\[
243a^{16}<5R.
\]
The inert unit primes disappear from \(R\) completely. Put \(U\) equal to the full \(\Delta\)-part supported on \(3\), the split primes \(p\equiv1\bmod3\), and inert primes dividing at least one root. The remaining \(\Delta\)-part divides \(d\), by the prime-power transfer and coprimality of distinct prime powers. It follows that \(R\mid U\) and
\[
243a^{16}<5U.
\]
At least one prime power from this support must fail to divide \(K\) to its full exponent in \(\Delta\). The possible support is an upper description of the residual support. Some of those primes can contribute zero to \(R\). In particular the existence of a split prime in \(\Delta\) itself is already forced by the local gap-product theorem. The new constraint is on the quantity of prime-power mass left after taking the gcd with \(K\). An upper bound on this mass across full grids remains open. [Mixed-minor magnitude](../lean/WholeSquareMixedMinor.lean) · [Mandatory gap factors](../lean/SixGapProduct.lean) · [Lean residual bounds](../lean/WholeSquareMixedVandermondeArithmetic.lean) [Kernel transcript and source hashes](../evidence/WholeSquareMixedVandermonde_kernel.log)
