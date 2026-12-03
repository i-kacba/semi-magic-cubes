# Critical root strips and the actual after-inert cofactor

Let \(g\) be a sorted positive primitive integral cube-additive root grid, with \(Z=g_{22}\), \(D=\det g\), \(K\) the mixed-difference determinant, and \(\Delta\) the product of the six gaps. For eligible \(S\), write \(P\) for the projection retaining the primes of \(\Delta\) outside \(S\) that are not \(2\bmod3\). Write \(\rho(a,b)=a/\gcd(a,b)\) for positive \(a\). The literal cofactor ledger gives \(E=\mathrm{afterInert}(g,S)=\rho(P(\Delta),DK)\). The previous ordinary-step, reciprocal rectangle, opposite-core, Desnanot–Jacobi and paid-packet accounts constrain this same quotient. In particular \(E>4Z^4N\) for \(N=DK/\gcd(\Delta,DK)\). [Literal quotient](../lean/WholeSquareUncreditedGap.lean) · [Paid determinant floor](../lean/WholeSquareDeterminantPaid.lean) · [Earlier accounts](WholeSquarePaidPacketCone.md)

## Extracting the critical strips

Let \(u_i\) be the gcd of the six roots in the row pair indexed by \(i\), and \(v_j\) the same gcd for a column pair. Any divisors of those gcds can also be used. The six contents are pairwise coprime. A prime in two different strips would force an entire row and an entire column of zero cubes, contrary to primitiveness. With the full gcds, \(T=(\prod_i u_i)(\prod_j v_j)\) is precisely the product of the six-cell orders from the local layers. Write \(T_v=\prod_i u_i\) and \(T_h=\prod_j v_j\).

Let \(A\) and \(B\) be the common vertical and horizontal gap contents, respectively. A prime of \(u_i\) divides all horizontal gaps and the vertical gap at \(i\). It avoids \(A\): divisibility of \(A\) would make every row agree modulo that prime and turn the two zero rows into nine zero cells. Transposition gives the corresponding statement for \(v_j\). Hence \(T\) is coprime to \(G_0=\gcd(A,B)\), even at 3. It is also coprime to the diagonal sum \(L=\sum_i g_{ii}^3\). At each prime of \(T\) exactly one diagonal root is a unit. For a pair omitting diagonal index \(k\), the cube of the product of its row and column charges divides the positive integer \(L-g_{kk}^3\le2Z^3\). This carries the strip on an actual bounded additive combination, with \(L\) coprime to the strip at all primes. [Existing disjoint strips](../lean/WholeSquareBiaxialDescent.lean) · [Lean coprimality and diagonal divisibility](../lean/WholeSquareRarityCofactorBudget.lean)

Put \(A'=A/T_h^3\), \(B'=B/T_v^3\), and define the positive integers \(a_i,b_j\) by writing the original vertical and horizontal gaps as \(A u_i^3a_i\) and \(B v_j^3b_j\). These quotients are integral. For instance \(u_i^3\) divides the vertical gap at \(i\) and is coprime to \(A\). The three weighted readings on each axis are pairwise coprime and satisfy
\[
 u_1^3a_1=u_0^3a_0+u_2^3a_2,\qquad
 v_1^3b_1=v_0^3b_0+v_2^3b_2.
\]
Set \(W=(A'B')^3\prod_i a_i\prod_j b_j\). The exact identities are
\[
 \Delta=T^{12}W,\qquad
 DK=T^3 D'K',\qquad
 D'=D/T^2,\quad K'=K/T .
\]
The two powers in \(D\) come from its two divisible rows or columns. In \(K\), an adjacent pair supplies one divisible mixed-difference row. For the nonadjacent pair the sum of the two mixed-difference rows is divisible, and replacing one row by that sum preserves the determinant. This applies at split unit third lines without an ordinary-root phase agreement. [Lean gap and determinant factorizations](../lean/WholeSquareRarityCofactorBudget.lean)

## The unpaid part

The common three powers cancel before testing any remaining valuation:
\[
 E=\rho\left(P(T^9W),D'K'\right).
\]
Thus every retained prime has exact depth \([9v_p(T)+v_p(W)-v_p(D'K')]_+\). At primes of \(S\) and inert primes the depth is zero. At \(3\) the same retained formula applies, alongside the existing \(2v_3(E)\le v_3(\mathrm{rootSteps})+18\). On the support of \(G_0\) the term \(v_p(T)\) is zero. Outside \(G_0\) both primes of critical strips and primes of \(W\) remain, including split primes where every root is a unit. The archimedean determinant envelope gives the all-prime inequality
\[
 4T^3P(T^9W)
 < E\,(g_{11}g_{12}^2g_{21}^2)
 \le E Z^5 .
\]
Equivalently, writing \(T_{\rm drop}=T/P(T)\), this gives \(4T_{\rm drop}^3P(\Delta)<E Z^5\). An eligible split prime always has a single gap, while any critical prime divides all three gaps on one axis. Therefore \(T_{\rm drop}\) is exactly the inert part of \(T\). The extra \(T_{\rm drop}^3\) charges even strip primes already removed from the dividend to the determinant that limits cancellation at the remaining primes.

A cubic cap would require \(P(T^9W)\le CZ^3\gcd(P(T^9W),D'K')\). In particular, spending the whole possible cubic-height overlap \(\gcd(E,T^2)\), which divides \(D\), still leaves \(E/\gcd(E,T^2)>4ZN\). [Lean projected cofactor and bounds](../lean/WholeSquareRarityCofactorBudget.lean) · [Ramified credit](../lean/WholeSquareRamifiedCofactorBudget.lean)

## An integer obstruction to an estimate using only the strip and content accounts

Use the existing eight-root ellipse progression. Keep its eight integral root polynomials and take \(200000n^2\) as the ninth entry for measuring \(D\) and \(K\) in the ordinary integer matrix. The prescribed additive ninth value is a noncube on the original progression, so it remains excluded as a cube completion. Both ordinary determinants of the integer matrix have positive leading coefficients, respectively \(152178737949056\) and \(713959104\). For all sufficiently large positive \(n\) the matrix has nine positive distinct entries, is increasing on its rows and columns, and has largest entry \(Z\le10^6n^2\). The six gaps are read from the complete first row and column, so the ninth entry does not affect them or \(G_0=1\). [Existing eight-root progression](../lean/WholeSquareCofactorContentSplitControl.lean)

For each of those six gap pairs \((x,y)\), take its quadratic norm \(x^2+xy+y^2\), and let \(U(n)\) be their product. This is a polynomial divisor of \(\Delta(n)\) of size at least \(n^{24}\) for large \(n\). The following are exact Bézout identities over \(\mathbb Z[n]\): each strip's two first-line roots generate an ideal containing a nonzero constant. Each of the six norms with any of the nine roots, with either determinant, or with any two ordinary differences on the same axial pair, also generates an ideal containing a nonzero constant. The checker constructs and multiplies out all 180 identities. The first six bound \(T\) independently of the parameter. [Symbolic certificate](../evidence/WholeSquareRarityCofactorBudget.py)

Take \(C_*\) to be the lcm of these constants and \(3\), and refine the original progression by imposing \(n\equiv-1\bmod C_*U(-1)\). For \(p\mid C_*\) the depth of \(U(n)\) equals its depth in \(U(-1)\), because the difference of the two polynomial evaluations is divisible by \(n+1\). Thus the part \(U_{\rm free}\) outside \(C_*\) satisfies \(U_{\rm free}\ge U(n)/U(-1)\). Each of its primes is split, all nine roots are units there, and both determinants are units. Indeed a prime dividing the norm of two units sees a nontrivial cube root of unity unless it is 3. Such a prime also avoids every eligible set \(S\), because the norm and any two ordinary agreements would then share a prime outside \(C_*\).

For this relaxed array define the integer ledger by \(\rho(P(\Delta),DK)\), using the exact expression that agrees with the after-inert cofactor on full grids. It is divisible by the entirety of \(U_{\rm free}\) for every eligible \(S\). Its quotient by \(Z^3\) is therefore unbounded, with the stronger lower bound \(Z^{12}/(10^{72}U(-1))\) for the ledger itself. This is an actual polynomial family with bounded critical content, trivial common gap content and unbounded surviving split-unit norm product. An estimate on full grids must use arithmetic beyond those conditions, in particular information from the ninth cube that can force joint gap cancellation. A uniform cubic cap remains open. [Generic Lean survival criterion](../lean/WholeSquareRarityCofactorBudget.lean)

## Formal scope

The pinned Lean statements prove the strip divisibilities, coprimality, exact all-prime quotient, archimedean comparison and clipped floor on full grids. The same file checks the inert exclusion and the generic survival lemma for integer arrays. The Bézout specialization uses the exact symbolic checker and the written progression argument above.
