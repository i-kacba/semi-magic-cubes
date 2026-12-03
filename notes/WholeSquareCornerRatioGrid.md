# One rectangle ratio and one outside root ratio

Choose any two kept rows and any two kept columns, in their original order. Put the omitted row and column last for the calculation. Normalize by the least root of the kept rectangle. If its root-product ratio of the two diagonals is \(r\), then \(0<r<1\). The existing genus-four curve
\[
v^3\big((ru)^3-1\big)=u^3-1
\]
gives a finite set of normalized rectangle shapes for each fixed \(r\). Here \(u,v\) are the normalized roots along the first horizontal and vertical steps. The fourth rectangle root is \(ruv\). [Rectangle curve and Faltings input](WholeSquareCanonicalPrimitive.md#the-metric-and-its-critical-exponent) · [Lean rectangle reduction](../lean/WholeSquareCanonicalFibres.lean)

## Every outside pair cuts out a line

On one fixed projective rectangle let its three anchored cube values be \(A,A+H,A+V\) with \(A,H,V>0\). The normalized case has \(A=1\). The five exterior cube values are
\[
X,\quad X+H,\quad U,\quad U+V,\quad M=X+U-A.
\]
Write the cube value of a cell \(P\) as \(\alpha_P X+\beta_P U+\gamma_P\). The coefficient pair is \((0,0)\) on the fixed rectangle, \((1,0)\) on the added row outside the centre, \((0,1)\) on the added column outside the centre, and \((1,1)\) at their intersection \(M\).

For any directed ratio \(q\) of two different positive roots, \(q>0\) and \(q^3\ne1\). The cube relation yields
\[
(\alpha_P-q^3\alpha_Q)X+(\beta_P-q^3\beta_Q)U=q^3\gamma_Q-\gamma_P.
\]
If one endpoint lies outside the rectangle, at least one of the two coefficients is nonzero. A coordinate equal to 1 in an exterior coefficient pair can cancel only if both coordinates are 1 and \(q^3=1\), or if the exterior endpoint is the denominator and \(q^3=0\). The argument covers all 30 unordered pairs with an exterior endpoint. Of these, 20 pair a fixed corner with an exterior cell. The remaining 10 comprise two within the \(X\) or \(U\) group, four between those groups, and four from \(M\) to a side. A ratio with \(M\) uses the same equation, including the line \(X+U=\text{constant}\) when its other endpoint is fixed. [Physical ratio and line identity](../lean/WholeSquareCornerRatioGrid.lean)

## Branch values on every eligible line

A vertical line fixes \(X\). The varying expressions \(U,U+V,U+X-A\) have roots \(0,-V,A-X\). Distinct physical entries imply \(X\ne A,A+V\), so the three roots are different. A horizontal line uses \(X,X+H,X+U-A\) and \(U\ne A,A+H\).

Otherwise write \(U=sX+t\), with \(s\ne0\). The first two functions have distinct zeros \(0,-H\), and the next two have distinct zeros \(-t/s,-(t+V)/s\). If at least one of the latter zeros is new, three places are already available. If the two sets coincide, there are two assignments.

- The aligned assignment gives \(t=0\) and \(sH=V\). Then \(s>0\). The ninth cube \(M=(1+s)X-A\) contributes its zero \(A/(1+s)>0\), distinct from \(0,-H\).
- The reversed assignment gives \(t=-V\) and \(sH=-V\). At every point with \(X>0\) one has \(U<0\), so this line contains no eligible point.

This exhausts the collisions relevant to the argument. If \(s=-1\), the ninth value is constant. The aligned collapse requires \(s>0\), so the first four expressions already supply three zeros in that case. If \(M\) has a zero in common with one of those expressions, it is unnecessary when their union already contains three zeros. [Complete affine calculation](../lean/WholeSquareCornerRatioLine.lean)

Choose three nonconstant affine forms with distinct zeros \(a,b,c\). They are all cubes at a completion. Multiplying the first two by the square of the third gives one curve
\[
Y^3=k(T-a)(T-b)(T-c)^2,\qquad k\ne0.
\]
Over the algebraic closure, a simple zero certifies geometric irreducibility. The connected degree-three cover has ramification index 3 at \(a,b,c,\infty\), from orders \(1,1,2,-4\). It is unramified elsewhere. Hence \(2g-2=-6+4\cdot2=2\) and \(g=2\). Faltings gives finitely many rational parameter values, including the projections of the finitely many singular affine points. For a vertical line use \(T=U\). Otherwise \(T=X\). Each \(T\) gives at most one pair \(X,U\), and cubing is injective on the rationals. A primitive physical representative is unique by the existing normalization lemma.

Thus for **any** kept rectangle and **any** pair with at least one exterior cell, fixed values of the two ratios give a finite primitive grid family. The same holds for two finite ratio menus. Allowing the marked positions or orientation to vary takes a finite union. The Lean reduction names the genus-four and genus-two rational-point inputs explicitly. It uses no selection statement about two small rectangle charts. [Lean finiteness theorem](../lean/WholeSquareCornerRatioGrid.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432)

## A finite power-class variant

Fix \(n\ge2\) and a positive rational \(\kappa\), and require the extra root ratio to belong to \(\kappa(\mathbb Q^\times)^n\). The following cases still give finiteness.

- A fixed corner is paired with any of \(X,X+H,U,U+V\). In the exterior-over-corner orientation, that exterior cube value is \(kT^{3n}\) for a fixed \(k\ne0\). Its sibling on the same side differs by a fixed nonzero offset \(d\), so its root gives \(Y^3=kT^{3n}+d\).
- The two endpoints are in the same exterior side group, for example \(X\) and \(X+H\). Orient from the lower value to the higher one. If \(X=kT^{3n}(X+H)\), the inverse of the upper root gives
\[
Y^3=\frac{1-kT^{3n}}{H},\qquad X=\frac{HkT^{3n}}{1-kT^{3n}}.
\]
The denominator is nonzero because \(H>0\). Reversing the ratio replaces the prescribed coset by its inverse.

In either case \(Y^3=k'T^{3n}+d'\) has \(3n\) simple finite branch points and unramified infinity, since \(k'd'\ne0\). Riemann–Hurwitz gives genus \(3n-2\). Faltings first makes the pinned coordinate finite. The vertical or horizontal genus-two argument then gives finitely many completions per shape, and the same finite rectangle list completes the reduction. The formal lemmas check both power equations and the finite union over a pinned coordinate. The extra ratios between the two moving groups, and pairs involving the ninth value, still give a family of lines with a varying parameter under this weakening. The fixed-line argument gives no bound on that parameter. [Power-class reductions](../lean/WholeSquareCornerRatioPower.lean)

## Effectivity

The genus calculations supply finiteness. Effective lists or height bounds for the rectangle and line curves would give a finite check of the integer representative of every point. If the four normalized axial roots have rational heights \(\le B\), the existing reconstruction gives \(Z^3<2B^{12}\). Taking the ratios from bounded rational-height menus gives qualitative finiteness even if the marked positions vary. The two fixed ratios alone do not supply a computed \(B\). [Explicit transfer from axial heights](../lean/WholeSquareCanonicalAxialCutoff.lean)

There is an effective result for a supplied rectangle shape and exterior ratio if the parameter \(T\) is known to be integral outside a supplied finite set of primes. Add the primes of the affine coefficients' denominators to that set. Multiplying the three chosen roots once each then gives \(Y^3=F(T)\), where \(F\) is a separable cubic over the ring of \(S\)-integers. The product root \(Y\) is \(S\)-integral because \(Y^3\) is. Bérczes–Evertse–Győry gives an effective height bound for this problem, which bounds all the affine cube values and therefore their rational roots' heights. This extra input concerns the supplied shape and does not compute the initial genus-four list from \(r\). [Bérczes–Evertse–Győry, Theorem 2.1](https://arxiv.org/html/1301.7168v1#S2)

The fixed-line equations admit fresh denominator primes locally. Suppose all constant forms in a given parametrization are rational cubes. At any sufficiently large \(p\equiv2\bmod3\) outside the coefficients' numerator and denominator primes, each nonzero slope is a unit with a local cube root. For \(T\) of valuation \(-3N\), every nonconstant form then has a cube root by Hensel at its leading unit. All five cube conditions and the prescribed ratio hold in \(\mathbb Q_p\), where cubing is injective. This allows unbounded local depth at new primes and leaves the simultaneous rational denominator bound open. [Pinned kernel](../evidence/WholeSquareCornerRatioGrid.kernel.log)
