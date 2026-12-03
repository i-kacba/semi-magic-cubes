# Two integral approximations at the split Hesse fibre

Let \(G\) be the gcd of the eighteen opposite-cell products in a primitive positive sorted grid of nine integral roots. Divide each transversal product by \(G^2\). Write \(k\) for the identity, \(u\le v\) for the two cycles, \(p\le q\) for the adjacent swaps and \(r\) for the reverse. All six are positive integers. The nine roots and their additive cube rectangles give
\[
 k<p\le q<u\le v<r,\qquad kuv=pqr,\qquad k^3+u^3+v^3=p^3+q^3+r^3.
\]
Set \(D=ku-pq\), \(t=\max(k,D)\), \(A=100\cdot24^8+1\). Every such grid satisfies
\[
 3Dv^3<ku^4,\qquad 0<D,\qquad u\le A t^{96}.
\]
In particular, for \(u>A k^{96}\),
\[
 3^{96}v^{288}<A k^{96}u^{383}.
\]
At bounded \(k\) this rules out escape with \(v\gg u^{4/3}\), including the exact exponent \(4/3\), since \(383/288=4/3-1/288\). At every fixed \(k,D\) all six integer scores are effectively bounded. The estimates use the ordered score equations alone once integrality has been obtained from the full grid. [Grid bridge](../lean/WholeSquareHesseCuspGrid.lean) · [Quantitative bound](../lean/WholeSquareHesseCuspHeight.lean)

## Which branches and which places

Use \(X^3+Y^3+Z^3=3\lambda XYZ\). The elliptic surface has **four** geometric triangle fibres. Over \(\mathbb Q\) there are three orbits of singular base values, namely \(\infty,1,\{\zeta_3,\zeta_3^2\}\). The polar divisor of the parameter on the elliptic surface is the split fibre at infinity, the sum of three rational lines with multiplicity one. At 1 there is one rational line and two conjugate lines. The two conjugate fibres each split into three lines over \(\mathbb Q(\zeta_3)\). In total there are eight Galois orbits of vertical lines. On a smooth Hesse fibre the chart with first coordinate nonzero has two rational orbits of points at infinity, one rational flex and a conjugate pair. If poles on all three axes are included, there are nine flexes in six orbits. The horizontal flex sections and the components of the singular fibres are distinct divisors. [Artebani–Dolgachev, §2, equations for the four triangles](https://arxiv.org/abs/math/0611590)

In the fixed-product companion write \(d=uv/k^2\), with affine coordinates \(P,Q,R\) satisfying \(PQR=d\). Above a smooth Hesse point \([X:Y:Z]\) one can write \(P=X/(Zs), Q=Y/(Zs), R=1/s\), with \(s^3=XY/(dZ^2)\). Each of the nine flexes has a unique totally ramified point with unchanged residue field. For example, above \(X=0\) the orders of \(P,Q,R\) are \(2,-1,-1\). The three places over each coordinate line give two Galois orbits, six for the joint affine pole divisor. For fixed nonzero \(d\) at a finite triangle, each line has three distinct coordinate flexes with valuations \(1,1,-2\) of the radicand. The normalized cover of each line is connected of degree three and genus one by Riemann–Hurwitz. Each of the three triangle vertices is away from the axes and lifts étale to three ordinary nodes geometrically. The resulting special curve has arithmetic genus \(3+(9-3+1)=10\). This describes the cover formed by normalizing the components and gluing the unramified preimages at the vertices. At infinity \(d\) itself varies in the grid problem.

At the real place positivity excludes the nonreal parameters and forces equality of the three coordinates at \(\lambda=1\). The strict order excludes equality. When \(k\) is bounded and \(u\) tends to infinity, \(\lambda\ge v^2/(3ku)\ge u/(3k)\). The points \([k:u:v]\) approach the line \(X=0\), possibly its vertex \([0:0:1]\). On an unbounded-height sequence one may discard each bounded adjacent-swap slice by the earlier finiteness theorem. Then \(p\) tends to infinity, and \(q/r<k/p\) forces \([p:q:r]\) to the same vertex. This ordered limiting statement uses that earlier finiteness input. The polynomial bound above uses only the score identities. [Nonidentity slices and real separation](WholeSquareIdentityBoundary.md)

For a reduced \(\lambda=m/n\), outside 3 the disjoint sets of finite primes of \(n\), \(m-n\), \(m^2+mn+n^2\) detect specialization to these three base orbits. The third factor has only primes \(1\bmod3\) outside 3. Thus two nearby archimedean points and six horizontal pole orbits do not supply a uniform Runge hypothesis for the moving family. Bounded \(k\) clears the denominators of the five *scores divided by \(k\)*. It gives no such fixed finite set by the local equations for the bad parameters. For example, the nine-unit local deformation at \(\lambda\equiv1\) works at every sufficiently large prime. At a split prime, multiplying one root by a primitive cube root of unity preserves every cubed rectangle, rotates the product of each parity triple by that root of unity, and preserves their cubed sums. It rotates the reduced Hesse parameter to either nonrational triangle value in the residue field. For \(\lambda=\infty\), take one cell zero modulo \(\ell\) and its two adjacent cube coordinates nonzero. An explicit local model exists for infinitely many primes: start with the cube-value matrix \(s_i+t_j\), \(s=(0,1,2)\), \(t=(0,3,7)\). At primes splitting completely in the field of cube roots of its eight nonzero entries, away from their prime factors and 3, replace every cube value by \(s_i+t_j+\ell^3\). The zero cell now has root \(\ell\), and all other entries lift to units by Hensel. The even cubed sum is a unit away from the prime divisors of its original nonzero value. Permute columns to put the zero residue off the identity, taking the odd sum if parity changes (the sums agree). The identity and \(G\) are units, and \(\lambda\) has negative valuation. Chebotarev is used only for the existence of these split primes. None of the local examples asserts a global rational grid. [Earlier explicit local deformation](WholeSquareIdentityBoundary.md) · [Runge's orbit condition, Levin §1](https://arxiv.org/abs/0805.1345)

## The two functions

Put \(x=pq\), \(y=r-v\), \(H=3x^2+3Dx+D^2\), \(K=k^3D^2\). The product identity gives \(Dr=ku\,y,\ Dv=xy\), so \(D>0\). Since \(r^3-v^3<u^3\), multiplication by \(ku\) also gives the strict cubic gap \(3Dv^3<ku^4\). Eliminating \(u,v,r\) yields
\[
 k^3 y^3 H=D^2[(x+D)^3+k^6-k^3(p^3+q^3)].
\]
Two integer functions cancel successive leading terms:
\[
 L=D^2(x+2D)-3k^3y^3,\quad M=p^3L-K(x-D).
\]
Their exact remainders are
\[
 \begin{aligned}
 LH &=D^2[3k^3(p^3+q^3-k^3)-2D^2x-D^3],\\
 MH &=D^2(p^3-k^3)(3k^3p^3-2D^2x-D^3).
 \end{aligned}
\]
On the fixed-\((k,D)\) surface these functions are algebraically independent. In rational coordinates \(x,S=p^3\) on the quotient, \(L=\alpha(x)S+O(1)\) as \(S\to\infty\), with \(\alpha=3K/H\), and \(M=SL-K(x-D)\). Their Jacobian with respect to \(S,x\) starts with \(-\alpha\alpha'S^2\ne0\). The calculation uses coordinates on a dominant quotient since the eliminated cube equations adjoin only finitely many roots. [Exact identities on the integral scores](../lean/WholeSquareHesseCusp.lean)

Write \(C=3k^3+2D^4+D^5\). If \(q>Cp^2\), then \(x>Cp^3\) and \(M<0\), hence \(-M\ge1\). Yet \(0<(-M)H\le D^2p^3(2D^2+D^3)x<x^2<H\), a contradiction. Thus \(q\le Cp^2\). Now \(p^3+q^3\le(1+C)x^2\), so \(L\le K(1+C)\) when \(L>0\). When \(L\le0\), the first remainder and \(q^3\ge qx\) give \(q\le 2D^4+D^5+3k^6D^2\).

## The integral two-branch quartic

For \(L>0\) put \(a=3L,\ b=3DL+2D^4,\ c=D^2(L+3k^6+D^3),\ d=3K,\ F=ax^2+bx+c\). Then \(F=d(p^3+q^3)\) and \(Y=d(q^3-p^3)\ge0\) satisfies \(Y^2=F^2-4d^2x^3\). The normalization has two rational branches at infinity with \(Y/x^2\to\pm a\). The quartic cannot be a polynomial square even geometrically. Otherwise \(F\) plus and minus its polynomial square root would both be monomials with product \(4d^2x^3\). Their degrees must be two and one, contrary to \(F(0)=c>0\). The bound below works also at singular finite points. Here both \(x,Y\) are actual integers, so there is just one allowed place of the ground field in the Runge test.

For any integer \(B\ge\max(a,b,c,d)\) set \(e=a^3,\ j=eb-2d^2a^2,\ h=ec-2d^4+2abd^2\), \(Z=eax^2+jx+h\), \(W=eY\). Direct expansion gives
\[
 (W-Z)(W+Z)=m x+n,\qquad m=2e^2bc-2jh,\quad n=e^2c^2-h^2.
\]
If \(m=n=0\), then \(h=\pm ec\). The positive choice forces \(d^2=ab,\ j=-eb,\ m=4e^2bc>0\). The negative choice forces \(j=-eb,\ d^2=ab,\ h=ec\), also impossible. If \(x>2+|j|+|h|+|m|+|n|\), then \(Z>(|m|+|n|)x\). Integrality gives \(W=Z\), then \(mx+n=0,\ m\ne0,\ x\le |n|\), a contradiction. The coefficient bounds \(3B^4,5B^4,32B^8,26B^8\) respectively imply \(x\le100B^8\). This elementary proof supplies the Runge estimate without an external effectiveness theorem. [Lean quartic bound](../lean/WholeSquareHesseCuspQuartic.lean)

Since \(C\le6t^5,\ L\le7t^{10}\), one can take \(B=24t^{12}\). For \(L\le0\), already \(q\le6t^8\). Using \(u\le x+D\) gives the stated \(u\le At^{96}\) in both cases. If \(u>A k^{96}\) then \(t=D\). Raising \(3Dv^3<ku^4\) to power 96 and cancelling \(u\) gives the exponent \(383/288\).

## Adding the points

Use the original synchronized cyclic indexing before sorting the pairs. The chord calculation represents the negative of the sum by \(A_j=H_j\prod_i g_{ij}\), where \(H_j\) is the cyclic opposite column gap. Transposition gives the corresponding expression for the other chord (with the specified flex origin and permutation in the earlier group-law identification). These projective coordinates are integral; their affine ratios can have denominators of arbitrary depth even at primes of smooth reduction in the local nine-root problem. [Chord identities and group-law conventions](../lean/WholeSquareTwistMenuDescentHesse.lean)

For a concrete model take \(\alpha=(2,9,33)\), \(\beta=(15,16,34)\), with \(\beta_i^3-\alpha_i^3=\Delta=3367\). The grid with columns \(\alpha,\beta,\beta\) has smooth Hesse parameter \(\lambda_0>1\) since the three transversal products are different, proportional to the positive ratios \(\alpha_i/\beta_i\). Outside a fixed finite set (including primes over 3, \(\Delta\), the roots and bad reduction of this fibre), take \(g_{i2}^3=\beta_i^3+\ell^h\), \(h\ge1\). Hensel gives \(g_{i2}\equiv\beta_i\bmod\ell\), preserving all rectangle equations. All nine roots and all six scores are local units. The chord coordinates are
\[
 \left(\ell^h\prod_i\alpha_i,\;-(\Delta+\ell^h)\prod_i\beta_i,\;
 \Delta\prod_i g_{i2}\right).
\]
Thus the denominator depth of \(A_1/A_0\) is exactly \(h\). Reduction gives the rational flex \([0:-1:1]\). At split primes changing one of the last three root phases by \(\zeta_3\) gives the reduction of a flex in the quadratic Galois orbit and makes \((A_1+A_2)/A_0\) have the same depth. The cube of the Hesse parameter is unchanged by the phase twist. With origin \([1:-1:0]\) negation interchanges the first two coordinates. For the actual sum \(P+Q\) in the first-coordinate chart, put the columns in the order \((\beta,\alpha,\gamma)\), where \(\gamma_i=g_{i2}\). Then \(A_1=-\ell^h\prod\alpha_i\), whereas \(A_0=(\Delta+\ell^h)\prod\beta_i\) is a unit. Thus \(-A=P+Q\) has depth \(h\) in that chart as well. Hence simultaneous smooth reduction, nine local unit roots and integral normalized input coordinates cannot by themselves force the affine group sum to have integral coordinates. The construction permits arbitrary depth on one selected chord; it does not assert global or simultaneous rational realizations. [Certified three pairs](../lean/SmallGapCertificate.lean)

## What would finish the global argument

A single sufficient condition for both bounded and growing \(k\) is
\[
  \max(k,ku-pq)^{97}\le B u
\]
with \(B>0\) independent of the primitive grid. It would give \(t\le BA,\ u\le A(BA)^{96}\) by cancellation. The score identities give \(r<2u^2\), so all projective score sextuples would form an effectively enumerable finite set. The earlier genus-82 fixed-projective-sextuple argument then gives finitely many primitive grids. This last application of Faltings is ineffective. Bounded \(k\) alone still allows \(D\) to grow, and the balanced region \(v\asymp u\) survives these estimates. [Fixed-shape fibre](WholeSquareFibreArithmetic.md) · [Finiteness on the cusp slice](../lean/WholeSquareHesseCuspFiniteness.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

There is also a direct height bridge, with no arithmetic-geometry input. Write \(Z=g_{22}\), \(T=\operatorname{den}(1-(g_{00}/g_{10})^3)\). The three anchored rectangle ratios \(r_{11},r_{12},r_{21}\) have denominators bounded by \(r\): they are respectively identity/first adjacent swap, second adjacent swap/first cycle, and second adjacent swap/second cycle before sorting. The previously written bound \(Z^3<2R^{12}T^4\) uses only the maximum \(R\) of those three denominators. In the formal proof, multiplying the four inverse axial denominators bounds every primitive axial root, while the four complement denominators are bounded by \(T,R^3T,R^3T,R^6T\). The cube-denominator identity then gives the twelfth power of \(R\). Now \(r<2v\) and \(3Dv^3<ku^4\) give the unconditional inequality
\[
 81D^4Z^3<8192 k^4u^{16}T^4.
\]
Together with the polynomial cusp bound this supplies a **single effective additional global condition**: if a fixed \(B\) satisfies \(k^4\max(k,D)^{1536}T^4\le BD^4Z^2\) on every primitive grid, then \(81Z<8192 A^{16}B\), including when the identity grows. No proof of this input is known here. [Primitive marked height and global cutoff](../lean/WholeSquareHesseCuspMarked.lean)

The formal proofs cover the normalized primitive grid, both remainders, the general integral quartic, the uniform polynomial cutoff, its exponent, the finite union over fixed score fibres, and both primitive-root height implications. The final finiteness input is explicitly named *TransversalFinite* in Lean. Lean also verifies the triangle factorization, the nine local cubed rectangle identities and the chord-valuation formula given unit hypotheses. The classification of the Hesse surface, the Kummer and Riemann–Hurwitz branch calculation, Hensel existence and the split-prime existence argument for local examples are written mathematical inputs. [Finite-union theorem](../lean/WholeSquareHesseCuspFiniteness.lean) · [Local chords](../lean/WholeSquareHesseCuspChords.lean)

Lean 4.33.1 in the original environment checked all 21 named declarations. All seven source hashes match the audit on the pinned FormalConjectures and mathlib revisions. The axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`. [Pins, source hashes and kernel report](../evidence/WholeSquareHesseCusp.kernel.log)
