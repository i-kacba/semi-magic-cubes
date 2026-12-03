# Root relations at overlapping crossed scales

Write the crossed root array as \(A_{ij}=U_i r_{ij}V_j\), its common cube sum as \(L\), its residual product as \(B=\prod r_{ij}\), and \(P=\prod U_i\prod V_j\). The excess in the Hesse denominator is \(Q=P^3/\gcd(P^3,L)\), by the exact equality of truncated gcds for the common sum and the Hesse trace. [Hesse denominator](WholeSquareXiaoHesseDenominator.md)

## Congruences on the complementary block

Fix \(p\mid U_i,V_j\), with orders \(u,v>0\). Write the four complementary **roots** as \(a,b,c,d\) in row order. All four are units by primitivity. Removing the marked row or column term in each balance equation gives
\[
 a^3+c^3\equiv b^3+d^3\equiv0\pmod{p^{3u}},\qquad
 a^3+b^3\equiv c^3+d^3\equiv0\pmod{p^{3v}}.
\]
For \(p\equiv2\pmod3\), cubing is injective modulo \(p\) and the quadratic factor of each sum of two unit cubes is a unit. Each edge congruence is equivalent to the corresponding sum of roots vanishing at the same depth. Thus
\[
 a-d\equiv b-c\equiv0\pmod{p^{3\min(u,v)}},\qquad
 a+b+c+d\equiv ad-bc\equiv0\pmod{p^{3\max(u,v)}}.
\]
For the minor, use \(ad-bc=a(b+d)-b(a+c)=a(c+d)-c(a+b)\). This includes \(p=2\). At \(p=3\), the four cube congruences first give the corresponding root congruences modulo \(3\). For two units with opposite residues, the quadratic factor has order exactly one. Replace the two depths \(3u,3v\) by \(3u-1,3v-1\) in the root relations.

For \(p\equiv1\pmod3\), fix a primitive cube root of unity \(\zeta\in\mathbb Z_p\). In each edge sum exactly one of the three factors \(x+\zeta^k y\) can vanish modulo \(p\), since the units and the three reductions of \(\zeta^k\) are distinct. At depth \(3v\) write \(b=-\zeta^i a\), \(d=-\zeta^{i'}c\) in the quotient. At depth \(3u\) write \(c=-\zeta^j a\), \(d=-\zeta^{j'}b\). Comparing the two expressions for \(d/a\) at the common depth gives \(i'-i=j'-j=\delta\) modulo \(3\). At that depth \(c=\zeta^{j-i}b\) and \(d=\zeta^{i'+j}a\). At the larger depth either edge pair gives \(ad=\zeta^\delta bc\). In particular the ordinary minor is divisible at the larger depth if \(\delta=0\), and a unit if \(\delta\ne0\). The negative edge ratios and their diagonal quotient can be computed directly in the finite quotient rings. The identity of these quotients gives the same phase on the overlap of the two depths. Lean checks the unit-ratio identities and the corresponding divisibility on integer factors. The existence of the primitive p-adic root follows by Hensel lifting the simple roots modulo \(p\). [Lean root congruences](../lean/WholeSquareXiaoRootOverlap.lean)

## Exact depth and the integer witness

Set \(x=r_{i+1,j+1}r_{i+2,j+2}\), \(y=r_{i+1,j+2}r_{i+2,j+1}\), with indices in \(\mathbb Z/3\mathbb Z\). Then \(ad-bc=F(x-y)\), where \(F=U_{i+1}U_{i+2}V_{j+1}V_{j+2}\) is a unit at \(p\). If \(w=A_{ij}^3\), the four complementary cubes sum to \(L+w\). The exact corner identity is
\[
 F^3(x^3-y^3)-a^3L=a^3w-(a^3+b^3)(a^3+c^3).
\]
Both terms on the right are divisible by \(p^{3(u+v)}\). Consequently the cubed minor and \(L\) have the same divisibility at every depth up to \(3(u+v)\), including in the zero-minor case. At a prime of \(Q\), the overlap is unique and the depth \(\ell=v_p(L)\) satisfies
\[
 3\max(u,v)\le\ell<3(u+v),\qquad q=v_p(Q)=3(u+v)-\ell\le\ell.
\]
In particular \(x^3-y^3\ne0\) and has **exact** depth \(\ell\). For an inert prime this is the depth of \(x-y\). At \(3\) the depth of \(x-y\) is \(\ell-1\). At a split prime, trivial diagonal phase gives depth \(\ell\) on \(x-y\), and nontrivial phase gives depth \(\ell\) on \(x^2+xy+y^2\), with \(x-y\) a unit. [Truncated depth and prime witness](../lean/WholeSquareXiaoRootOverlap.lean)

The integer
\[
 K_1=\prod_{(i,j):\,x_{ij}\ne y_{ij}}|x_{ij}-y_{ij}|
\]
therefore contains the whole inert part \(D\) of \(Q\) with multiplicity. The part supported on inert primes and \(3\) divides \(3K_1\). Each factor is at most the product of the four positive residue entries in its block, and each entry appears in four blocks, so \(K_1\le B^4\). [Integral witness and size](../lean/WholeSquareXiaoRootOverlap.lean)

Writing \(Q=DE\) for the inert part \(D\) and its complementary factor \(E\), the height inequality \(Z^6\le3QB^9\) gives \(Z^6\le3E B^{13}\). If \(D\) also includes the factor at \(3\), the same argument gives \(Z^6\le9E B^{13}\). In the inert-only case \(E=1\), an independent upper bound \(B^3\le C Z\) would imply \(Z^5\le27C^{13}\). The new witness bounds the inert contribution in terms of \(B\). For nontrivial split phases, the quadratic norm still carries the contribution, and the argument supplies no bound on \(B\) in terms of \(Z\) with the exponent needed to close the height estimate. [Height input](WholeSquareXiaoHesseDenominator.md) · [Lean transfer](../lean/WholeSquareXiaoRootOverlap.lean)
