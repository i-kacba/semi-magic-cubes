# Effectivity of the cyclotomic rectangle level

For two distinct oriented rectangles of a positive primitive additive grid put \(q=(1-u^3)(1-v^3)=a/b\) in lowest terms, \(b>0\). Write
\[
 F=a^{12}-a^6b^6+b^{12}=d c^3,\qquad d=d_1d_2^2,\qquad E=d_1^2d_2,
\]
with \(c>0\) and \(d_1,d_2\) coprime and squarefree. Each prime of \(F\) is \(1\bmod36\). The fixed-class argument gives qualitative finiteness through rational points on smooth sextics. This note identifies the missing hypothesis in a direct effective Thue–Mahler descent and gives a sufficient all-scale inequality for a grid height bound. [Cyclotomic class theorem](WholeSquareCyclotomicRectangleProduct.md) · [Arbitrary rectangle pair](WholeSquareAnyRectangleProduct.md)

## What the factorization controls

Let \(\omega^2+\omega+1=0\) and \(\mathcal O=\mathbb Z[\omega]\). The two factors of \(F\) over this field are
\[
 \alpha=a^6+\omega b^6,\qquad
 \bar\alpha=a^6+\bar\omega b^6 .
\]
They generate coprime ideals. A common prime ideal dividing \(b\) would also divide \(a\), contradicting \(\gcd(a,b)=1\). At every other candidate the difference of the factors forces the prime to divide \(\omega-\bar\omega\), of norm \(3\). At the prime over \(3\) the norm form is \((a^6+b^6)^2\bmod3\), which is nonzero for a primitive pair. Equivalently, away from \(3\) the conjugate equations have no common nonzero residue pair. The individual factors split further into linear forms in the full cyclotomic field. This adds fields and constants, while the same cube cofactors persist. [Norm and local coprimality](../lean/WholeSquareCyclotomicEffectivity.lean)

Since \(\mathcal O\) is Euclidean, fixed \(d\) gives the finite list
\[
 \alpha=\delta\gamma^3,\qquad \delta=\varepsilon\!\prod_{p\mid d}\pi_p^{\operatorname{ord}_p(d)} .
\]
Here \(\pi_p\) is one of the two Eisenstein primes over \(p\), of norm \(p\), and \(\varepsilon\) is taken modulo cubes in the six units. If \(p\) divides \(F\), exactly one of its two prime ideals divides \(\alpha\), since a prime ideal common to the factors is excluded. Thus the residual exponents after removing the chosen product are multiples of three. Writing \(\delta=A+B\omega,\ \gamma=x+y\omega\), the equations are
\[
 a^6=AU-BV,\qquad b^6=AV+BU-BV,\qquad
 U=x^3-3xy^2+y^3,\quad V=3x^2y-3xy^2.
\]
The remaining unknowns include an unrestricted integral \(\gamma\) of norm \(c\). In particular \(\operatorname{ord}_p(F)=\operatorname{ord}_p(d)+3\operatorname{ord}_p(c)\). Fixing the primes of \(d\) controls the valuations modulo three. Thue–Mahler instead fixes the entire prime support of the right-hand side. Rewriting the right-hand side as an ideal cube or as a norm-one quotient retains the variable primes and supplies no fixed group of \(S\)-units. [Thue–Mahler bounds](https://doi.org/10.4064/aa-74-3-273-292) · [Descent coefficients and exponents](../lean/WholeSquareCyclotomicEffectivity.lean)

The clearance issue is also visible on an elliptic quotient. Put
\[
 X=c/(ab)^2,\qquad Y=(a^6-b^6)/(ab)^3,\qquad Y^2=dX^3-1.
\]
The equalities \(\gcd(F,ab)=1\) and \(\gcd(a,b)=1\) give the exact denominators \((|a|b)^2,(|a|b)^3\). These are rational points on a fixed twist with variable denominator support. An integral-point bound for that twist therefore cannot be applied directly.

There are local solutions with new primes on both sides of this distinction. At every \(p\equiv2\bmod3\), \(d\) is a unit and the cube map on \(\mathbb Z_p^\times\) is bijective. Taking \(a=1,b=p^n\) gives \(F/d\) a unit cube for every \(n>0\). At every \(p\equiv1\bmod36\) outside \(d\), take a primitive \(36\)-th root mod \(p\), which is a simple root of \(F(X,1)\). Hensel lifts \(F(a,1)=d p^{3n}\) for each \(n>0\). Both controls are primitive over \(\mathbb Z_p\). They concern the local equations and leave simultaneous rational lifting open.

Two effective hypotheses at the first stage are available. If the primes of \(F\) lie in a fixed finite set, use the irreducible binary form \(\Phi_{36}\) in Thue–Mahler. If \(d\) is fixed and only the denominator \(b\) is supported on a fixed finite set \(S\), then \(q\) and \(c/b^4\) are \(S\)-integers and
\[
 \Phi_{36}(q)=d(c/b^4)^3.
\]
The polynomial has degree 12 and nonzero discriminant, so the effective superelliptic bound applies after adding the prime places of \(d\) to \(S\). Neither support hypothesis follows from the fixed class. [Effective superelliptic theorem, Theorem 2.1](https://arxiv.org/abs/1301.7168)

## A rank obstruction and elimination of the trivial class

The elliptic chart above gives \((dX,dY)\in E_d(\mathbb Q)\), where \(E_d:y^2=x^3-d^2\). The mark has infinite order for every physical pair and every index by the formal short-Weierstrass torsion bound and the tangent equation at order three. Thus a certified Mordell–Weil rank-zero result excludes a represented class simultaneously for all its possible readings. All the realized twists have global root number \(+1\), which gives analytic rank at least two together with the infinite-order point and the analytic rank-zero theorem. [Lean mark and local root-number argument](WholeSquareCyclotomicMark.md)

For \(d=1\) there is a uniform calculation for the potentially trivial hits. After replacing \(x\) by \(t+1\), the elliptic equation is \(y^2=t(t^2+3t+3)\). Its standard 2-isogenous curve is \(y^2=t(t^2-6t-3)\). In the 2-isogeny descent the squarefree classes divide the coefficient of \(t\), and the class of \((0,0)\) is that coefficient. The first curve has \(t\ge0\), so its image is \(\{1,3\}\). The second image contains \(\{1,-3\}\), with candidate additional classes \(3,-1\). A point of class \(3\) would give coprime \(U,V\in\mathbb Z\) with
\[
 N^2=3U^4-6U^2V^2-V^4 .
\]
Modulo 3 this forces \(3\mid V,N\). Reduction modulo 9 then forces \(3\mid U\). The class \(-1\) is excluded as well by multiplying with \(-3\) in the image. The two image sizes are both two, so the 2-isogeny rank formula gives rank zero. Hence the only affine rational point on \(E_1\) is \((1,0)\).

This argument works in every layer \(F_k=a^{12h}-a^{6h}b^{6h}+b^{12h}\), \(h=3^k\), by replacing \(a,b\) by \(a^h,b^h\) in the elliptic chart. For a nonzero reading of the trivial class \(Y=0\) forces \(|a|=b\), giving \(q=\pm1\). The separate kernel theorem for the cyclotomic cube excludes \(q=0,\pm1\) for physical readings. In particular at \(q=-1\), writing \(u=A/B>1\) in lowest terms gives the reduced ratio \(v^3=(A^3-2B^3)/(A^3-B^3)\). Its denominator would make \(A^3-B^3\) a cube, contradicting Fermat at exponent three. Thus every physical class satisfies \(d>1\) and bounds its own layer by \(k\le\min_{p\mid d}(v_3(p-1)-2)\). This gives an explicit layer bound for every finite class menu. [Physical exclusion and kernel](WholeSquareCyclotomicCube.md) · [Cyclotomic contact and layers](WholeSquareCyclotomicContact.md) · [2-isogeny descent, Silverman–Tate, Chapter III](https://doi.org/10.1007/978-3-319-18588-0) · [Mod-nine certificate](../lean/WholeSquareCyclotomicEffectivity.lean)

## From a supplied level to all nine roots

At fixed \(q\ne0,1\), the first rational-point computation is on \(y^2=x^6+(4q-2)x^3+1\), recovering \(u,v\). Write \(u=i/s,\ v=j/t\) in lowest terms with positive denominators. At any prime dividing both \(s\) and \(t\), the two factors \(1-u^3,1-v^3\) have valuations \(-3\operatorname{ord}_p(s),-3\operatorname{ord}_p(t)\). Their product gives \(\operatorname{ord}_p(b)=3(\operatorname{ord}_p(s)+\operatorname{ord}_p(t))\), hence \(\gcd(s,t)^6\mid b\). This controls the common denominator part. For every prime outside \(3b\), choosing \(u=p^{-n}\) gives a local solution by taking
\[
 v^3=1+\frac{q p^{3n}}{1-p^{3n}}.
\]
It is a unit in the Hensel neighborhood of \(1\), with no effect on the exact value of \(q\). Thus the ratio-pair equations allow primes outside any given finite set in a ratio denominator.

One supported denominator suffices to make the pair stage effective. If \(u\) is an \(S\)-integer, enlarge \(S\) by the primes of the numerator and denominator of \(q\). The factors \(1-u^3\) and \(1-u^3-q\) are integral and coprime outside \(S\). Their quotient is \(v^3\), so each valuation outside \(S\) is divisible by three. Therefore \(1-u^3=\lambda z^3\) with \(z\) an \(S\)-integer and \(\lambda\) in the finite set of signed cube-free \(S\)-units. Apply the integral superelliptic theorem to the separable polynomial \(1-u^3\), then recover \(v\) by its exact cube. The same proof works with \(v\) as the supported input. [Pair equation in Lean](../lean/WholeSquareCyclotomicEffectivity.lean)

Even an effective list of \(u,v\) leaves the rational shape of each rectangle to determine. With \(r\) a fixed oriented ratio, normalize one corner to one and let \(\alpha,\beta\) be its two neighbors. Then
\[
 \beta^3=\frac{\alpha^3-1}{r^3\alpha^3-1}.
\]
This is the genus-four rectangle fibre. If \(\alpha\) is \(S\)-integral, enlarge \(S\) by the primes of \(r\) and \(r^3-1\). The two factors are coprime outside \(S\), using their linear combination \(r^3-1\). Their quotient is a cube, and the same effective superelliptic argument applies to \(\alpha^3-1\). For \(\alpha=p^{-n}\) at any prime outside \(3\) and the support of \(r\), the quotient approaches \(r^{-3}\) and gives an exact local cube by Hensel.

Two effective shape lists with distinct omitted rows and columns determine a cross and all nine roots up to scale. Normalize at their common cell. If the four normalized axial roots have rational heights \(\le B\), clearing their least common denominator gives the primitive grid with largest root \(Z<2^{1/3}B^4\). The remaining roots are rational with integral cubes after the clearing and hence are integral. Two rectangles sharing an edge determine a complete strip, leaving one line shift. Its start \(T\) satisfies \(T,T+H,T+K\) cubical for fixed \(0<H<K\). A supplied finite prime support for the denominator of \(T\) allows the effective integral-point bound on the monic separable equation \(T(T+H)(T+K)=W^3\). The earlier local shift construction lets arbitrary new denominator primes enter when support is absent. Thus the fixed-\(q\) proof uses rational-point finiteness at several stages. Effective lists at those stages, or the stated support inputs, suffice for effective primitive reconstruction. [Rectangle and cross bound](WholeSquareCanonicalPrimitive.md) · [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean) · [Shift effectivity and local controls](WholeSquareTwoShiftEffectivity.md)

## An all-scale height criterion

Put \(H=\max(|a|,b)\). Completing the square gives the sharp real comparison
\[
 \tfrac34 H^{12}\le F\le H^{12}.
\]
An absolute \(L\) such that at least one of the 144 choices per grid satisfies \(H^4\le Lc\) would give \(d\le L^3\). The existing fixed-class theorem would then give qualitative finiteness. Conversely \(d\le D\) yields \(H^4\le(4D/3)^{1/3}c\). The exponent four is the exact scale of a cube divisor required by the finite-class approach. [Bounds and class transfer](../lean/WholeSquareCyclotomicEffectivity.lean)

An effective \(abc\) hypothesis leads to a different explicit sufficient inequality and bypasses the rational fibres. Define
\[
 R=\operatorname{rad}(|a|b(a^{18}+b^{18})).
\]
The primitive sum \(a^{18}+b^{18}=(a^6+b^6)F\), together with \(\operatorname{rad}(F)\mid d_1d_2c\), gives
\[
 R\le 2H^8d_1d_2c,\qquad R^3\le8H^{36}E.
\]
An effective \(abc\) bound with exponent \(18/17\) and constant \(K\) gives \(H^{306}\le K^{17}R^{18}\). Hence \(H^{90}\le 2^{18}K^{17}E^6\). This would give an explicit height bound for fixed \(d\). More generally, if there were an explicit absolute \(L\) such that for every primitive grid at least one pair with \(q=a/b\) satisfies
\[
 \boxed{E\,Z\le L\,H^{15}},
\]
then the same estimate gives \(Z^6\le2^{18}K^{17}L^6\). This inequality allows \(d,d_1,d_2\) to vary across all scales. The effective \(abc\) input and the boxed grid inequality remain unproved. [Lean radical and cutoff](../lean/WholeSquareCyclotomicEffectivity.lean)

Lean checks the norm and residue algebra, cubic descent coefficients, valuation and radical identities, the class and conditional height inequalities, the local ratio identity, and the mod-nine obstruction in the 2-isogeny descent. Ideal factorization, the elliptic rank formula, Hensel lifting, Thue–Mahler, effective superelliptic bounds and the conditional \(abc\) input are used in the written argument. [Lean](../lean/WholeSquareCyclotomicEffectivity.lean) · [Pinned audit](../evidence/WholeSquareCyclotomicEffectivity.kernel.log)
