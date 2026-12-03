# Determinants of the two Heron factors

On a full grid write \(g_{ij}^3=P_i-Q_j\). As in the cross-sum equations, let \(u_{ij}\) and \(v_{ij}\) be the products of the two other roots on the row and column through \((i,j)\). Set
\[
A_{ij}=u_{ij}-v_{ij},\qquad B_{ij}=u_{ij}^2+u_{ij}v_{ij}+v_{ij}^2,\qquad
H_{ij}=A_{ij}B_{ij}=S(P_i+Q_j)-e_2 .
\]
Write \(D_A=\det A\), \(D_B=\det B\), \(D=\det g\), and \(K\) for the ordinary mixed-difference determinant. [Cross-sum equations](WholeSquareRarityHeronCofactor.md)

## Two separate determinants on the full cube cover

The rank condition concerns the entrywise product. Restoring powers of the shared root gives \(g_{ij} A_{ij}=r_i-c_j\) and \(g_{ij}^2 B_{ij}=r_i^2+r_i c_j+c_j^2\), where \(r_i,c_j\) are the products of all three roots on the respective lines. The first restored matrix has determinant zero. The second determinant is \(-V(r)V(c)\), with \(V(r)=(r_1-r_0)(r_2-r_0)(r_2-r_1)\). These two restored identities hold for every root array. [Restored determinants](../lean/WholeSquareRarityHeronFactors.lean)

For the separate, unscaled factors use a field with a nontrivial cube root of unity \(\omega\) and the matrix
\[
g=\begin{pmatrix}
1&1&1\\
1&\omega&\omega^2\\
t&t\omega^2&t\omega
\end{pmatrix}.
\]
All nine cube equations hold with \(P=(1,1,t^3)\) and \(Q=0\). The two factors are row-scaled Fourier matrices with opposite phases. Their exact determinants are
\[
\begin{aligned}
D_A&=3\omega^2(\omega^2-1)(1-t)^2(t^2-1),\\
D_B&=3\omega(\omega-1)(1+t+t^2)^2(t^4+t^2+1),\\
D&=K=3t\omega(\omega-1).
\end{aligned}
\]
They are simultaneously nonzero if the characteristic differs from \(3\), \(t\ne0\), and \(t^6\ne1\). [Fourier specialization](../lean/WholeSquareRarityHeronFactors.lean)

For the function-field conclusion, fix \(Q_0=0\) and work over \(\overline{\mathbb Q}(P_0,P_1,P_2,Q_1,Q_2)\). The nine distinct irreducible linear forms \(P_i-Q_j\) give independent classes modulo cubes. The valuation at each form isolates its exponent in any product that is a cube. Kummer theory therefore gives an extension of degree \(3^9\) on adjoining all nine roots. The coordinate algebra before taking fractions is free of rank \(3^9\) by the monic equations. It injects into this field, since it is torsion-free over the polynomial ring and the generic algebra is a field of the same degree. Consequently the single simultaneous specialization, even with repeated offsets, proves \(D_A D_B\ne0\) in the full-grid function field. In the generic rank-two locus of \(H\), both factor matrices still have rank three. The Kummer argument establishes integrality of the cover in the written proof. Lean checks the simultaneous specialization and its hypotheses.

## The exact integral null directions and an uncharged split family

Over a domain with \(S\ne0\) and \(P_0\ne P_1\), the right kernel of \(H\) is cut out by \(\sum_j z_j=0\) and \(\sum_j Q_j z_j=0\). Subtract the equations for rows \(0\) and \(1\), then use either row. The transposed statement gives the left kernel. For adjacent gaps \(a,b\) of an axis and their gcd \(d\), the primitive integer generator, with sign chosen as shown, is
\[
\frac{1}{d}(b,-a-b,a).
\]
The two equations reduce to \(az_0=bz_2\) and \(\sum z_j=0\). A Bézout identity for \(a/d,b/d\) proves that every integer solution is a multiple of the displayed vector. The common entry divisor of \(H\) is also explicit. Its first Smith divisor is \(\gcd(H_{00},S d_P,S d_Q)\) for the two adjacent gap contents \(d_P,d_Q\). Subtract readings on the first row and column to obtain the two offset lists, and then add them back to \(H_{00}\). These kernel and content formulas depend on the offset chart. [Kernel and entry divisors](../lean/WholeSquareRarityHeronFactors.lean)

At every split prime \(p\ge13\), take \(t=2\) in the Fourier specialization. Prescribe the cube values
\[
P=(1,1+p,8+2p),\qquad Q_j=-p^s j
\]
for \(s\ge1\). At each of the nine positions the chosen residue is a simple root. Hensel lifts all nine equations, with \(D,K,D_A,D_B\) units. Each distinct row pair can agree in ordinary root residues only in column \(0\), and each distinct column pair can agree only in row \(0\), so no two-agreement deletion applies. The gap product is
\[
\Delta=2p^{3s+1}(7+2p)(7+p).
\]
The common gcd of the six gaps is one. All roots are \(p\)-adic units, and the local valuation formula of the \(E\) ledger reads \(3s+1\). Both factor determinants carry zero depth at that prime. The two primitive null directions \((7+p,-7-2p,p)\) and \((1,-2,1)\) are fixed as \(s\) grows. The example uses all nine \(p\)-adic roots and supplies an obstruction to a universal primewise transfer from \(E\) to the factor determinants or to the primitive kernel coefficients. A height inequality on physical integer grids requires global arithmetic beyond this transfer. [Lift, exact gap depth and null directions](../lean/WholeSquareRarityHeronFactors.lean) · [Literal integral valuation formula](../lean/WholeSquareUncreditedGap.lean)

## Exact conditional bounds on physical grids

Let \(Z=g_{22}\), \(m=g_{00}\) and \(W=Z^2-m^2\). The two line pairs lie in \([m^2,Z^2]\), so \(|A_{ij}|\le W\) and \(0\le B_{ij}\le3Z^4\). The determinant expansion gives
\[
|D_A|\le6W^3,\qquad |D_B|\le81Z^{12}.
\]
For \(M=|D_A|^2|D_B|>0\), put \(R=E^8/\gcd(E^8,M)\). The gcd charge is exact. At every prime, including \(3\), the unpaid depth is
\[
v_p(R)=[8v_p(E)-2v_p(D_A)-v_p(D_B)]_+ .
\]
Inert and selected primes contribute zero because their \(E\)-depth is already zero. At each retained prime the formula uses the literal \(E\)-depth and counts only the overlap with \(M\), regardless of whether entries vanish modulo the prime. The resulting inequalities are
\[
E^8\le MR\le2916 W^6 Z^{12}R\le2916 Z^{24} R,\qquad
(4Z N)^8<2916 R,\qquad N=DK/\gcd(\Delta,DK).
\]
The last comparison uses the paid determinant floor on primitive grids. It forces \(R>1\) whenever both determinants are nonzero. A bound on \(R(1-(m/Z)^2)^6\) would give a cubic bound on \(E\) in this branch.

Separately, a nonzero \(D_A\) gives \(E^2\le6W^3\,E^2/\gcd(E^2,D_A)\), and a nonzero \(D_B\) gives \(E^4\le81Z^{12}\,E^4/\gcd(E^4,D_B)\). These bounds apply individually if only one determinant survives. A vanishing determinant supplies no positive archimedean carrier for its charge. The split family shows that the missing factor cannot be eliminated by local identities, and the conditional bounds still leave the uniform cubic cap open. [Height and all-prime charge](../lean/WholeSquareRarityHeronFactors.lean) · [Paid determinant floor](../lean/WholeSquareDeterminantPaid.lean) · [Pinned audit](../evidence/WholeSquareRarityHeronFactors.kernel.log)
