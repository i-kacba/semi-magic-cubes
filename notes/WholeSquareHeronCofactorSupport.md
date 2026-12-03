# Raw Heron support and the after-inert cofactor

Use \(g\) for the sorted additive reading of the roots, \(Z=g_{22}\), and \(G=\prod_{ij}g_{ij}\). The original semi-magic square of values is \(m=\mathrm{square}(g^3)\), using the fixed cell permutation. Write \(\mathscr D=-J_{\rm Heron}(m)=d u^6\) for its raw signed Heron invariant and \(D_g=\det g\) for the ordinary root determinant. The cofactor \(E=\mathrm{afterInert}(g,\mathcal S)\) is a positive integer. Its retained exponents are
\[
 e_p=[\nu_p(\Delta)-\nu_p(D_gK)]_+ \qquad(p\notin\mathcal S,\ p\not\equiv2\bmod3).
\]
Here \(\Delta\) is the product of six additive cube gaps and \(K\) is the mixed-root determinant. The raw \(\mathscr D\) uses the cell permutation before the Heron reading. Applying the same Heron expression directly to the sorted additive array would change the comparison. [Exact cofactor ledger](../lean/WholeSquareUncreditedGap.lean) · [Raw physical discriminant](../lean/WholeSquareHeronCofactorSupport.lean)

## Exact common content and the branch with one nonunit root

Let \(C_0\) be the gcd of the six gaps. Modulo \(C_0\), every entry of \(g^3\) equals \(g_{00}^3\). A constant value table with value \(x\) has \(\mathscr D=-3x^4\). Primitivity makes \(C_0\) coprime to every root, since a prime of \(C_0\) that divides one root would divide all nine. This gives
\[
 \gcd(C_0,G)=1,\qquad \gcd(C_0,|\mathscr D|)=\gcd(C_0,3).
\]
Thus the full \(C_0\)-supported part of \(E\) away from 3 already lies outside the support of \(\mathscr D G\). The valuation of \(d\) at a tame prime is the raw valuation modulo six and carries even less of this support. [Common modulus and gcd in Lean](../lean/WholeSquareHeronCofactorSupport.lean)

There is a separate restriction at a prime dividing \(\mathscr D G\) where the common sum is a unit. Relabel the physical zero cell to \((0,0)\), divide the values by the common sum, and write \(a=m_{01}\), \(b=m_{20}\) in the normalized chart. The zero-Heron chart is
\[
 \begin{pmatrix}
 0&a&1-a\\
 1-b&(1-a)b&ab\\
 b&(1-a)(1-b)&a(1-b)
 \end{pmatrix}.
\]
Its additive reading has signed gap product \(-[ab(1-a)(1-b)]^2(a-b)(1-a-b)\). The relabellings on the physical square permute the two additive gap triples or their nodes, preserving their product up to sign. If precisely one root is nonunit, the first factor is a unit. Hence a shared prime in the gap product forces \(a=b\) or \(a+b=1\) modulo that prime.

This gives a clipped global divisor on the same branch. For a root of depth \(r\) and a raw Heron depth \(b_p\), put \(k_p=\lceil\min(b_p,3r)/2\rceil\). The identity \(t^2=\mathscr D+4P^3\) forces the corresponding trace to vanish modulo \(p^{k_p}\), and the chosen cell already vanishes to that depth. With normalized sum one and zero cell, the trace is \(m_{11}-(1-m_{01})m_{20}\), so the chart above holds over \(\mathbb Z/p^{k_p}\mathbb Z\). Return to integral values and let \(S\) be the original common sum. For every such prime with exactly one nonunit root, at the selected cell, the clipped power \(p^{\min(e_p,k_p)}\) divides
\[
                    (m_{01}-m_{20})(S-m_{01}-m_{20}).
\]
The product of these prime powers for a fixed choice of the cell divides the same integer. The chart and gap polynomial are checked over a commutative ring in Lean. The local example below keeps \(k_p\) fixed while \(e_p-k_p\) grows, so the clipped divisibility leaves that excess open. [Zero-Heron chart](WholeSquareHeronSexticMenu.md) · [Trace and gap factorization](../lean/WholeSquareHeronCofactorSupport.lean)

## Two local obstructions with nine cube roots

The existing all-unit Fourier lift at a split prime \(p\ge13\) has cube values \((1,1,8)\) down each column modulo \(p\). Its raw physical \(\mathscr D\) reduces to \(-31\). For \(p\ne31\), both \(G\) and \(\mathscr D\) are units, and the retained local \(E\)-depth is \(3s+1\) as \(s\) grows. The two ordinary determinants are units. All the fixed-cubic abscissae are units and the fixed ordinates are integral there. The fixed-cubic finite-place height contribution gives no charge. [Nine-root Fourier lift](../lean/WholeSquareRarityHeronFactors.lean) · [Raw Heron residue](../lean/WholeSquareHeronCofactorSupport.lean)

For a mixed prime take \(p=31\), \(h=31^s\), \(z=31^3\), \(s\ge1\). Prescribe the additive cube values \(x_{ij}=r_i+c_j\) with
\[
                       r=(16,0,16+h),\qquad c=(16,16+h,z).
\]
Choose the root \(31\) itself at additive position \((1,2)\). At the other eight entries the following residue roots are simple, so Hensel lifts all eight:
\[
             \begin{pmatrix}1&5&8\\8&14&0\\5&25&14\end{pmatrix}.
\]
No two roots agree within any row or column modulo 31. The determinants \(D_g,K\) reduce to \(25,27\), respectively. The exact polynomials are
\[
 \mathscr D=z\{(64+h)^2z-128(32+h)(16+h+z)\},\qquad
 \Delta_{\rm signed}=-16h^2(16+h)(z-16)(z-16-h).
\]
Both bracketed unit factors are nonzero modulo 31. Hence
\[
           \nu_{31}(G)=1,\qquad \nu_{31}(\mathscr D)=3,\qquad e_{31}=2s .
\]
The six ordinary spacings on the collapsed directions and all the other ordinary axial spacings are units as well, so the corresponding local depth of the reduced numerator \(N_{3^{18}}\) is \(4s\). The local sextic digit stays three. The \(\mathscr D\)-unit factor is constant modulo 31, so the local sixth-power class also stays fixed by Hensel on \(1+31\mathbb Z_{31}\). There are four rectangles containing the nonunit root with root-product depth one, and five with depth zero. The fixed-cubic finite-place subtraction is \(6\log31\) by the earlier exact ledger, independent of \(s\). Both examples inhabit local fields with all nine cube equations and hence the full crossed equations. They give no integer solution. [Pinned mixed lift and cofactor depths](../lean/WholeSquareHeronCofactorSupport.lean) · [Fixed-cubic place ledger](WholeSquareHeronFixedHeightCycle.md)

## The earlier ellipse after adjoining the raw Heron carrier

The old progression has a product \(U(n)\) of six split norms of order \(n^{24}\) with \(Z\ll n^2\). Its free part survives the determinant and eligible-prime charges and is coprime to the root product of the measured integer array. To test the Heron charge, compute \(\mathscr D(n)\) on the prescribed additive value table, followed by the physical cell permutation. The new checker verifies six integral Bézout identities between this degree-24 polynomial and the six norm polynomials. Let \(C_H\) be the lcm of their nonzero constants. Refine the old progression by \(n\equiv-1\bmod C_H U(-1)\). This freezes each additional exceptional prime at its depth in \(U(-1)\). The surviving norm product outside both sets of constants is at least \(U(n)/U(-1)\) and is coprime to \(\mathscr D(n)G(n)\). Therefore even the coprime-support part of the relaxed cofactor is \(\gg Z^{12}\). The prescribed ninth value is still noncubical on the progression. The integer filler used to measure \(D_g,K,G\) still fails the crossed defect. This comparison tests a separation of polynomial budgets on near-closures. [Earlier ellipse and ledger](WholeSquareRarityCofactorBudget.md) · [Exact crossed defect](WholeSquareRarityHeronCofactor.md) · [Six new symbolic certificates](../evidence/WholeSquareHeronCofactorSupport.py)

## What is missing from a global cap

For fixed nonnegative exponents \(a,b\), paying with \(|\mathscr D|^aG^b\) leaves the exact cofactor quotient with depth \([e_p-a\nu_p(\mathscr D)-b\nu_p(G)]_+\). The doubly unit lift forces the full residual at primes outside both supports. The mixed lift forces unbounded residual at a shared prime with fixed heights and depths in the proposed carriers. The written fixed-cubic height corrections and the exact crossed equations thus supply no uniform primewise bound on this quotient. The old ellipse gives the corresponding global obstruction for bounds that only use the relaxed polynomial budgets.

On a full grid, write \(A_0,A_1\) for the two parts of the retained projection of \(\Delta\), outside and inside the support of \(\mathscr D G\). Since they are coprime, the missing joint estimate for a cubic cap is a global determinant/ordinary-agreement credit of size
\[
       \gcd(A_0,D_gK)\gcd(A_1,D_gK)\ \ge\ \frac{A_0A_1}{C Z^3}.
\]
This permits trade between the parts and uses both sets of primes of the same integer grid. The local identities, mask heights and relaxed polynomial data give no such cross-place comparison. The existing floor \(4Z^4<E\) would turn this credit into \(4Z<C\). The credit and the corresponding reduced numerator cap remain open. [Quartic numerator and conditional cutoff](WholeSquareQuarticNumerator.md) · [Pinned audit](../evidence/WholeSquareHeronCofactorSupport.kernel.log)
