# Denominator recovery and the raw height bound in small Heron classes

Write \(D=d u^6\) for the raw invariant and its signed sixth-free class, with \(u>0\), and \(d=\delta m^2\) for signed squarefree \(\delta\). Let \(Z\) be the largest primitive root. The nine reduced rectangle marks on \(E_{16d}:y^2=x^3+16d\) are
\[
  x_i=4P_i/u^2,\qquad y_i=4t_i/u^3.
\]
Let \(L\) be the lcm of their square-root abscissa denominators. Let \(N\) be the same lcm for the images of the nine **individual rectangle marks** under the forward Vélu 3-isogeny to \(E_{-432d}\). For every physical grid, independently of rank and of any choice of subvariety,
\[
                 L\mid N,\qquad u\mid 16m L^3N\mid16mN^4 .
\]
In particular every prime of \(u\) outside \(2d\) occurs in at least one of the nine isogenous denominators. There is also an unconditional effective bound from the raw invariant alone:
\[
                  2\log Z+\log4 < 12^{3024}(16|D|)^{576}.
\]
The two results control different quantities. A polynomial bound on \(u\) in \(|d|\) gives an effective absolute height function of \(|d|\) through the second inequality. A polynomial height transfer additionally needs a raw lower power or an archimedean mark estimate. [Existing reduced denominators](WholeSquareUnitaryScale.md) · [Earlier small-twist height criterion](WholeSquareHeronSmallTwist.md)

## Local recovery under the forward isogeny

For \(B=16d\), use the rational isogeny
\[
 \phi(x,y)=(x+4B/x^2,\ y(1-8B/x^3)).
\]
Its target coefficient is \(-27B\). The source kernel consists of \(O\) and the two flexes of abscissa zero, so the positive \(x_i\) give affine images. This map and its local estimates hold when the kernel is split and when it is nonsplit. The isogenous abscissa can also be read as
\[
              x(\phi(P_i))=\frac{4}{u^2}\left(P_i+\frac{D}{P_i^2}\right).
\]
Here \(P_i\) on the right is the integer rectangle product. [Isogeny convention and the Vélu input](WholeSquareHeronTransversalIsogeny.md)

Fix any rational prime, put \(a=v_p(x)\), \(e=v_p(4B)=6v_p(2)+v_p(d)\), and let \(b_\phi\) be the denominator depth of the isogenous abscissa, so its contribution to the denominator is \(p^{2b_\phi}\). If \(a<0\), the two terms in \(x+4B/x^2\) have valuations \(a,e-2a\), and the second is positive. Thus the original denominator depth is preserved. If \(3a>e\), the second term has the smaller valuation, so \(2a-e\le2b_\phi\). In the remaining regime \(3a\le e\), the inequality \(2a\le e\) holds for positive \(a\). As \(e,b_\phi\) are nonnegative this proves in all cases
\[
                    a\le b_\phi+3v_p(2)+\lfloor v_p(d)/2\rfloor .
\]
The shallow estimate also covers zero isogenous abscissa. No special good-reduction hypothesis or restriction on the sign of \(d\) is used. On an integral equation \(y^2=x^3+B\), negative \(x\)-valuation is even because \(v_p(y^2)=3v_p(x)\) whenever \(v_p(x)<0\). This justifies the square-root denominator convention on both curves.

Let \(G\) be the product of the six gcds of the complementary roots of permutations, as in the earlier scale formula. Put
\[
 k=v_p(u),\qquad r=v_p(G),\qquad l=v_p(L),\qquad n=v_p(N),\qquad c=v_p(2).
\]
The known cancellation formula gives \(k-l=\min(k,r+c)\). If \(r=0\), it gives \(k\le l+c\). If \(r>0\), take a rectangle containing three roots off the unique permutation of \(p\)-unit roots and one on it. Its \(x\)-valuation satisfies \(a\ge 2c+3r-2k\). Therefore
\[
 k\le 3l+c+a\le 3l+n+4c+\lfloor v_p(d)/2\rfloor.
\]
The local inequality also holds for \(r=0\). Turning the inequalities into divisibility proves the first assertion. It gives the quantitative requirement \(N\ge (u/(16m))^{1/4}\). At a fully invisible prime \(p\nmid2d\) with \(r=k\), *all six* off-permutation marks have \(a\ge k\), so each of their isogenous denominators sees depth at least \(k\). In particular there are at least two such readings in any two-by-two block of the mark array. The earlier un-isogenized content bound \(G^6\le Z^9\) and \(u=L\gcd(u,2G)\) give \(u^2\le4L^2Z^3\). [Exact ordinary cancellation](WholeSquareUnitaryScale.md#the-nine-reduced-denominators-and-their-contents)

The six **transversal marks** \(R_\pi\) on \(E_{-432d}\) have a different behaviour. In a retained row pair or column pair, every paired product in \((a,b,c)\) has valuation at least \(r\) at a permutation prime. Thus \(H(a,b,c)\) has order at least \(2r\) and \(N(a,b,c)\) at least \(3r\) in the transversal coordinate formulas. Every normalized transversal denominator depth is at most \(\max(0,k-r)\). If \(r=k\), all six transversals are integral at that prime; they do not detect the invisible scale. Passing to the nine forward images avoids this loss. The argument does not infer a bound for their moving support from the twist. [Six transversal coordinates](WholeSquareHeronTransversalIsogeny.md#exact-coordinates-and-the-sign)

## An unconditional effective bound with raw \(D\) as the only parameter

Apply Bérczes–Evertse–Győry, Theorem 2.1 and (2.4), to \(f(Y)=X^3\) with \(f(Y)=Y^2-16D\) and the raw *integral* point \(X=4P_i,\ Y=4t_i\). Take the base field \(\mathbb Q\) of degree one and discriminant one, \(S=\{\infty\}\), \(s=1,\ Q_S=1\), \(b=1,\ n=2,\ m_{\rm Thue}=3\) in their notation. The polynomial is separable for \(D\ne0\), also when split, and \(\widehat h=\log(16|D|)\). The theorem bounds the logarithmic heights of both coordinates by \(12^{3024}(16|D|)^{576}\). The pinned physical inequality \(Z^2<P_i\) for **every** rectangle gives
\[
                         2\log Z+\log4<h(X).
\]
The raw estimate follows. For example \(Z<\frac12\exp(\frac12\,12^{3024}(16|d|u^6)^{576})\). Equivalently a growing height needs
\[
 |d|u^6 >\frac1{16}
    \left(\frac{2\log Z+\log4}{12^{3024}}\right)^{1/576}.
\]
This handles both signs, isolated intersections, and points on varying high-genus curves whenever a raw cap is supplied. The bound is exponential in a power of the raw cap. [Source theorem and all parameters](https://arxiv.org/html/1301.7168v1#S2) · [Pinned physical product inequality](../lean/WholeSquareRarityCornerProduct.lean)

For a prescribed prime support, apply the same theorem to the reduced equation, as in the earlier small-twist note. The actual forward-image denominator support contains the ordinary support because \(L\mid N\). It also covers all prime factors of \(u\) outside \(2d\), but can still move with the grid. A fixed support gives the earlier effective \(S\)-integral bound. A fixed small class alone gives no such support.

Suppose an additional arithmetic argument gives \(N\le K|d|^A u^\theta\) with \(K>0\), \(A\ge0\), and \(0\le\theta<1/4\). Then
\[
  u\le (16K^4)^{1/(1-4\theta)} |d|^{(4A+1/2)/(1-4\theta)}.
\]
Write \(C_u=(16K^4)^{1/(1-4\theta)}\) and \(A_u=(4A+1/2)/(1-4\theta)\). The raw bound gives
\[
 |d|^{1+6A_u} > \frac{1}{16 C_u^6}
    \left(\frac{2\log Z+\log4}{12^{3024}}\right)^{1/576}.
\]
If also \(|D|\ge c Z^\lambda\) with \(c,\lambda>0\) and \(|d|\le Z^\epsilon\) with \((1+6A_u)\epsilon<\lambda\), then
\[
 Z\le (C_u^6/c)^{1/(\lambda-(1+6A_u)\epsilon)}.
\]
The second cutoff uses the additional lower bound on \(|D|\).

## What one-mark elliptic estimates can certify

There is a global counter-scope to getting bounded denominators from archimedean bounds, a fixed small twist and the exact single-mark equation. The split twist \(d=49\) has \((8,36)\) on \(y^2=x^3+784\), which is nontorsion by Nagell–Lutz since \(v_3(36^2)=4>v_3(27\cdot784^2)\). The nonsplit twist \(d=-3\) has \((4,4)\) on \(y^2=x^3-48\); its double is \((28,-148)\) and the prime \(37\) in the ordinate rules out torsion by the same theorem. These are symbolic point identities on fixed elliptic curves. A nontorsion cyclic subgroup returns infinitely often to a compact real arc with \(x,y>0\), by density in its real circle component. The original denominators are unbounded there, and the forward-isogeny denominators are also unbounded since the isogeny has finite fibres and its coordinates stay in a compact affine region on the arc.

For one of these rational points write \(x=A/b^2,\ y=C/b^3\). With \(u=2b\), the integers \(P=A,\ t=2C,\ D=d u^6\) obey the raw trace identity. The compact arc gives \(P\asymp u^2,\ |t|\asymp u^3,\ |D|=|d|u^6\). Choose \(Z_0\) a sufficiently large fixed multiple of \(\sqrt u\), rounded up. These data satisfy \(P\le Z_0^4,\ |t|\le2Z_0^6,\ |D|\le3Z_0^{12}\), and also \(Z_0^2<P\) for large \(u\). They do not impose four actual root factors, the common packet laws, or a full grid. Thus an argument that uses only a single exact mark and its archimedean height budgets, even on a split normalization, cannot force a bounded scale.

Archimedean elliptic-logarithm estimates bound a nonzero linear form in logarithms of specified algebraic points and periods from below. In effective integral-point applications an integrality or controlled denominator condition supplies a separate upper estimate; a bounded real arc on a fixed twist supplies no such upper estimate in the coefficient size. The preceding fixed-curve examples show the distinction even when a generator is known. In the actual rank-three setting the direction and generators may also vary; replacing them by a rank bound supplies neither their heights nor a fixed denominator set. The known gcd, local and elliptic-logarithm inputs therefore give no upper bound for the joint isogenous denominator on varying high-genus and isolated intersections. [David, elliptic logarithms](https://www.numdam.org/item/MSMF_1995_2_62__1_0/) · [Effective \(S\)-integral assumptions](WholeSquareHeronSmallTwist.md#the-exact-effective-denominator-condition) · [Existing fixed-twist scope](WholeSquareHeronFixedTwist.md)

Lean checks the coordinate identity, the strict valuation comparison, the local bound and its factorization-to-divisibility transfer, the earlier invisible-content bound and the raw logarithmic transfer. Vélu, the physical permutation and gcd reduction, the effective Thue input and the density argument are used in writing. [Lean](../lean/WholeSquareHeronSubpowerScale.lean) · [Pinned audit](../evidence/WholeSquareHeronSubpowerScale.kernel.log)
