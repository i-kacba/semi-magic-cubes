# Elliptic rank tests at a marked product-shape boundary

**Yes.** Standalone rank-zero tests exclude an explicit ordered interior shape that passes any finite set of local boundary tests. Both elliptic quotients of the example with \(1+d=2^3\) have rank zero and torsion of order three by PARI/GP 2.17.4. Every affine torsion abscissa is zero. An admissible lift requires negative abscissas. The same computation excludes Example97 through either elliptic curve. [Kernel implications](../lean/WholeSquareShapeQuotientTest.lean) · [PARI script](../evidence/WholeSquareShapeQuotientTest_pari.gp) · [PARI transcript](../evidence/WholeSquareShapeQuotientTest_pari.log)

## The two models

Write \(q^3=1+d\) and \(f(u)=u^3-3u-2-4d\). On the sextic, set \(u=z+1/z\) and \(A_\pm=y(z\pm1)/z^2\). Then \(A_\pm^2=(u\pm2)f(u)\). Expanding at \(u-2\) gives \(f(u)=(u-2)(u+1)^2-4d\). Expanding at \(u+2\) gives \(f(u)=(u+2)(u-1)^2-4(d+1)\). Inversion yields the parent’s models
\[
E_-:Y^2=X^3+(3X-4d)^2,\quad X=-4d/(u-2),
\qquad
E_+:Y^2=X^3+(3X+4(d+1))^2,\quad X=-4(d+1)/(u+2).
\]
In particular \(E_+\) requires \(X\in(-(d+1),0)\). For \(Y^2=X^3+(3X+c)^2\) the discriminant is \(432c^3(4-c)\), negative for both values of \(c\). Each real elliptic curve is therefore connected. An infinite-order rational point generates a dense subgroup of its real circle, so positive rank defeats each standalone interval test. Each allowed interval contains points on the curve near \(X=0\). [Necessary maps](../lean/WholeSquareShapeQuotients.lean)

Synchronization is stronger. Two points above one \(u>2\) give the squares \((u-2)f(u)\) and \((u+2)f(u)\). If \(f(u)\ne0\), their ratio gives a rational square root \(s\) of \(u^2-4\). Take \(z=(u+s)/2>0\) and \(y=A_-z^2/(z-1)\) to recover a sextic point. If \(f(u)=0\), both elliptic ordinates vanish, giving affine 2-torsion. All eight computed torsion groups have odd order. This recovers the sextic test with its single shared parameter. The original boundary still requires four cubes. [Synchronized converse](../lean/WholeSquareShapeQuotientTestSync.lean) · [Lean transcript](../evidence/WholeSquareShapeQuotientTestSync_kernel.log)

## Marked controls

Given three positive pairs \((a,b),(A,1),(B,q)\) with \(0<a<A<1<q\) and a common cube difference, put
\[
k=1-(a/b)^3,\qquad v=1-(a/A)^3,\qquad w=1-(a/B)^3.
\]
The remaining two interior roots are \(a/(bA)\) and \(aq/(bB)\). This gives \(1+d=(1-v)(1-kw)/((1-w)(1-kv))=q^3\). The boundary \(h=1\) has first complement zero and the other three complements positive cubes. This marked family admits one rational admissible perturbation for all primes in any given finite set. The marked point of the discriminant sextic lies at \(z=\infty\), and its images have \(X=0\). On \(Y^2=X^3+(3X+c)^2\), the tangent at \((0,\pm c)\) is \(Y=\pm(3X+c)\), with triple intersection at \(X=0\). The marked points supply 3-torsion. [Three-pair construction](../lean/WholeSquareShapeQuotientTest.lean) · [Simultaneous local perturbation](../lean/WholeSquareProductShapeLocalFinite.lean) · [Cross-ratio and maps](../lean/WholeSquareShapeQuotients.lean)

Every rational \(q>1\) is possible using the positive-pair density on populated difference curves. First choose \(B^3-A^3=q^3-1\) with \(0<A<1\), using the initial pair \((q,1)\). Then choose \(b^3-a^3=1-A^3\) with \(0<a<A\), using \((1,A)\). The density input is external to the Lean theorem `all_parameters_of_density`. [Difference-curve density proof](single_gap_limits.md) · [Conditional algebra](../lean/WholeSquareShapeQuotientTest.lean)

For the explicit \(q=2\) example, the following ordered pairs before division by 38 all have cube difference 49959.
\[
 \left(\frac{80551736470297}{5359515389346},
       \frac{201766020386113}{5359515389346}\right),\quad (17,38),\quad (73,76).
\]
The pair with fractional roots comes from the third multiple of the point for \((38,17)\) on \(Y^2=X^3-432\cdot49959^2\). Lean checks the rational identities directly. The resulting `Small.finite_scales` proves simultaneous local solubility for every finite choice of primes inside the admissible real interval. [Exact marked control](../lean/WholeSquareShapeQuotientTest.lean) · [Lean transcript](../evidence/WholeSquareShapeQuotientTest_kernel.log)

## External arithmetic

- \(q=2\) and Example97’s \(q=118/9\) give `ellrank=[0,0,0,[]]` and `elltors=[3,[3],…]` on both curves. The affine torsion generators in the original coordinates have \(X=0\), and so do their negatives. The two upper rank bounds in each case are unconditional PARI descent outputs. Lean checks the exclusion implication given this affine-point classification. [PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank) · [Transcript](../evidence/WholeSquareShapeQuotientTest_pari.log)
- The smaller-coefficient marked sample from the documented gap-7 pairs gives \(q=1265/366\). PARI returns `[1,1,0,[]]` on each curve and supplies no independent point coordinates at effort zero. [Exact shape algebra](../lean/WholeSquareShapeQuotientTest.lean) · [Source pairs](single_gap_limits.md) · [Transcript](../evidence/WholeSquareShapeQuotientTest_pari.log)
- The designated everywhere locally testable control from the multiplicative normalization has \(q=389010439/171951012\). Both torsion groups have order three and both root numbers are \(-1\). These root numbers predict positive algebraic rank under the Mordell–Weil parity conjecture. The two 128 MB descents overflowed, as did a separate initialization of the minus descent with a 640 MB stack limit. The ranks on that shape remain undetermined here. [Control](multiplicative_normalization.md) · [Exact parameter](../lean/WholeSquareShapeQuotientTest.lean) · [Transcript](../evidence/WholeSquareShapeQuotientTest_pari.log)

For reproducibility, the GP script passes the original model \([0,9,0,6c,c^2]\) to `elltors`. It passes a minimal model of \(y^2+3mxy+Dy=x^3\) to `ellrank`, where \(q=n/m\) and \(D=m^3-n^3\) or \(n^3\), respectively. The coordinate change is \(x=(m/2)^2 X,\ y=(m/2)^3(Y-3X-c)\) with \(c=4D/m^3\). [Reproduction script](../evidence/WholeSquareShapeQuotientTest_pari.gp)
