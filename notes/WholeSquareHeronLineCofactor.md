# Two parallel Heron triples and the after-inert cofactor

Let \(E=\mathrm{afterInert}(g,S)\) be the actual cofactor of the sorted primitive additive grid. Write \(\Delta\) for the product of its six positive cube gaps, \(G_0\) for their gcd, \(D_g\) for the root determinant, and \(K\) for the mixed determinant. Use the rectangle carrier \(T=\prod_{\mathrm{rect}}m\,\gcd(H,V)\), including its nine minors \(m\), and write \(U=E/\gcd(E,T)\). The checked two-line reconstruction gives an exact carrier for the six common copies of \(G_0\). The prior remainder \(U\) still admits arbitrary private depth locally, even when the entry gcds and every internal cubic pair comparison on all six original physical product triples are supplied. [Common-gap split](WholeSquareCofactorContentSplit.md) · [Rectangle carrier and median norms](WholeSquareRectangleCofactorCover.md)

## Two-line identities and the common part

Work in the original physical order. Write \(x_j,y_j,z_j\) for the three rows, with \(x\) shared, and cyclically number the columns. For independently chosen primitive product triples \(a,b\), let \(x_jy_j=c_1a_j\), \(x_jz_j=c_2b_j\), \(d=\gcd(c_1,c_2)\), \(A_j=c_1a_j/d\), \(B_j=c_2b_j/d\), and \(e_j=x_{j+1}x_{j+2}/d\). The same formulas hold after transposing. The following equalities are checked:
\[
\begin{aligned}
 d\gcd(A_j,B_j)&=x_j\gcd(y_j,z_j),\\
 d\gcd(e_j,e_{j+1})&=x_{j+2}\gcd(x_{j+1},x_j),\\
 d^3(e_j^3-e_{j+1}^3)&=x_{j+2}^3(x_{j+1}^3-x_j^3),\\
 e_j^3-e_{j+1}^3&=(A_{j+1}^3+B_{j+1}^3)-(A_j^3+B_j^3).
\end{aligned}
\]
The mixed equality subtracts two of the checked opposite-pair equations. If \(n\) is coprime to \(d\) and to \(x_{j+2}\), the two cube differences in the third equality have exactly the same divisibility by \(n\). In particular at a prime where all roots are units, every content, normalized coefficient, opposite product and entry gcd is a unit. The nontrivial depth in a mixed difference comes from the cube difference on the physical transversal. [Two-line reconstruction](WholeSquareHeronTwoLineHeight.md) · [Lean identities](../lean/WholeSquareHeronLineCofactor.lean)

Modulo \(G_0\) all nine cubes agree, in either array. Primitivity forces \(G_0\) coprime to every root and hence to \(d\). The three differences of opposite cubes on any chosen shared line are divisible by \(G_0\). Their product squared is divisible by \(G_0^6\), by the checked common-modulus budget with \(n=G_0\). Thus \(\gcd(E,G_0^6)\) is covered. This is the baseline common part: the existing \(T\) already contains \(G_0^9\) since each perpendicular gap gcd contains \(G_0\). A prime of \(G_0\) can have extra depth in individual gaps. Writing the two axial depth lists as \((a,a,A)\), \((b,b,B)\), the nine cross gcds have sum
\[
 4\min(a,b)+2\min(a,B)+2\min(A,b)+\min(A,B).
\]
For \(a=b=r\) this is \(8r+\min(A,B)\) against \(4r+A+B\) in \(\Delta\). If \(\max(A,B)>4r\), this part of \(T\) alone leaves excess before the minor and determinant credits. The checked common-modulus comparison does not pay those extra powers. [Exact content and retained depths](WholeSquareCofactorContentSplit.md) · [Units at common primes](WholeSquareHeronCofactorSupport.md)

## A surviving private depth, in every orientation

Use the existing exact \(43\)-adic nine-root lift with the single additive gap \(43^s\), for \(s\ge2\). The only colliding additive rows have one ordinary agreement and the other gaps are units. Consequently \(43\) is outside the eligible two-agreement selection and is split. Both determinants and all nine minors are units. The perpendicular gcds are units because there is no transverse gap collision. The valuation ledger therefore leaves the full \(s\) in the local budget for \(U\) on this \(43\)-adic lift. [Prior lift and uncovered-depth formula](../lean/WholeSquareRectangleCofactorCover.lean) · [Eligibility](../lean/WholeSquareTwoAgreementResidual.lean)

The new certificate reduces the *same* lift modulo \(43^2\). In physical order its cube values are
\[
 \begin{pmatrix}1&35&107\\11&97&35\\131&11&1\end{pmatrix}
 \pmod {43^2}.
\]
It checks all three within-line comparisons on each of the six physical lines and all three within-packet comparisons on each of the six physical product triples. Each opposite cubic difference and each difference of cubed products is nonzero modulo \(43^2\), for either orientation. Division by \(c_1,c_2,d\) is by units at this prime, so normalization does not change the comparison depths. The ordinary differences also have depth at most one since each divides its cube difference. The checked mixed identity gives the same cap on the corresponding differences of \(A_j^3+B_j^3\). A selected reconstruction uses at most nine of these cubic differences. The product of those nine carries at most nine powers of \(43\), and any fixed powers of these comparisons still have a depth bound independent of \(s\). Switching the two lines cannot cover \(U\) by this mechanism, even for a single prime. [Pinned transport to the full lift](../lean/WholeSquareHeronLineCofactor.lean) · [Kernel audit](../evidence/WholeSquareHeronLineCofactor.kernel.log)

The same-scale Gaussian argument for squares gets reciprocal inequalities by dividing both words by the full prime powers from one rational lift, of remaining word norm \(25(f/F)^2\). In the cubic rectangle comparison the residuals are the different integers \(H/G\) and \(V/F\). The two-line normalization synchronizes the positive root products. On this lift the private axial gap retains arbitrarily more depth than the tested transverse comparisons. Reconstructing the nine roots still recovers \(\Delta\) and both determinants. The resulting cofactor budget requires a global size or cancellation estimate on that arithmetic data. A global bound \(E\le CZ^3\) remains open and would yield \(4Z<C\) by the existing quartic floor. Companion working manuscript on squares, §3 · [Quartic floor](../lean/WholeSquareDeterminantPaid.lean)
