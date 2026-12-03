# Counting two projective Heron lines

Represent each paired-root product line by its primitive positive integral triple \(a=(a_0,a_1,a_2)\), with height \(H(a)=\max a_i\). Use the signed Heron form
\[
 F(a)=(a_0^3+a_1^3-a_2^3)^2-4a_0^3a_1^3
      =2\sum a_i^6-(\sum a_i^3)^2.
\]
For two same-axis lines, physical compatibility forces \(F(a)/F(b)\) to be a positive rational sixth power. The results below count grids and also describe an infinite family on the relaxed collision condition. They apply without a rank restriction. [Common physical scale](../lean/WholeSquareHeronLineScales.lean) · [Height transfer](../lean/WholeSquareHeronTwoLineHeight.lean)

## Every physical pair is off the permutation locus

Let the actual contents of the two product lines be \(c_1,c_2\). Since \(c_1^6F(a)=c_2^6F(b)\ne0\), the projective pair fixes the positive ratio \(c_2/c_1\). Use common-scale triples \(A=a, B=(c_2/c_1)b\). The three radicands
\[
 R_i=\tfrac12\sum_j(A_j^3+B_j^3)-(A_i^3+B_i^3)
\]
must be positive rational cubes. Their unique positive roots give the displayed reconstruction in the two-line criterion. Primitivity fixes the remaining common scale, so the ordered pair \((a,b)\) determines at most one labelled primitive grid for the fixed shared row and alignment.

If \(b\) is projectively a permutation of \(a\), then the equality of nonzero Heron values at the common scale makes \(B\) an exact permutation of \(A\). A permutation with a fixed slot repeats the two unshared entries in its column. For a three-cycle, the three radicands are precisely the individual cubes of \(A\) in permuted order. The assembled roots are then the three pairwise products of \(A\), each occurring three times. This excludes every permuted case including proportional triples and triples with internal ties. The argument works for each same-axis pair and after transposition. [Exact reconstruction criterion](WholeSquareHeronPairCriterion.md) · [Lean permutation and injectivity proofs](../lean/WholeSquareHeronProjectivePairs.lean)

## A uniform collision bound

For signed sixth-power-free \(d\ne0\), let \(M_d(H)\) count primitive positive integral triples of height at most \(H\) with signed sixth class \(d\). Each is a distinct rational point \([a_0:a_1:a_2:u]\) on
\[
 X_d:\ F(a_0,a_1,a_2)=d u^6 \quad\subset\mathbb P^3,
\]
with positive integral \(u\) and \(u\le 3^{1/6}H|d|^{-1/6}\) by \(|F(a)|\le3H^6\). The four coordinates are primitive since the three coordinates of \(a\) are. Over \(\mathbb C(x,y)\), the polynomial \((x^3+y^3-z^3)^2-4x^3y^3\) in \(z\) is squarefree. A repeated root must be either \(0\) or satisfy \(z^3=x^3+y^3\). The evaluations there are \((x^3-y^3)^2\) and \(-4x^3y^3\). An irreducible factor of this polynomial therefore has order one in \(F\), so \(U^6-F/d\) is irreducible by Eisenstein at that factor. Gauss's lemma gives geometric integrality of the degree-six projective surface.

Castryck–Cluckers–Dittmann–Nguyen, Theorem 1, proves \(O(H^2)\) for this integral degree-six surface with a constant depending only on the ambient dimension and degree. The coefficients, hence the class \(d\), can vary. Thus \(M_d(H)\ll H^2\) uniformly. Choosing the first triple freely and imposing its class on the larger-height partner gives at most
\[
 O(H_1^3H_2^2)\qquad (1\le H_1\le H_2)
\]
ordered compatible-class pairs. This also bounds the number of grids with such a pair, up to a constant for all placements and orientations. Among unrestricted independent primitive triple pairs in these boxes the same-class fraction is \(O(1/H_2)\). Indeed each primitive triple box has \(\gg H_i^3\) elements by the union bound \(\sum_{n\ge2}n^{-3}<1\), and the positive Heron boundary is excluded. This fraction pertains to triples chosen from the boxes. [Uniform dimension growth, Theorem 1](https://arxiv.org/html/1904.13109) · [Positive Heron boundary](../lean/WholeSquareUnitaryCubes.lean)

If the two heights have product at most \(Y\), one may choose the two smallest same-axis line heights, order them as above, and sum over dyadic values of the smaller height. A bin \([h,2h)\) contributes \(O(h^3(Y/h)^2)=O(Y^2 h)\); the sum for \(h\le\sqrt Y\) gives
\[
 \#\{g:\text{some same-axis pair has } H(a)H(b)\le Y\}\ll Y^{5/2}.
\]
This improves the \(O_\varepsilon(Y^{8/3+\varepsilon})\) obtained by combining \(Z^3<12Y^6\) with the unrestricted root-box count. On a shell \(B\le Z<2B\), it saves a power over \(B^{4/3+\varepsilon}\) for \(Y\le B^{8/15-\eta}\), for fixed \(\eta>0\). The height transfer also excludes \(Y\le 12^{-1/6}B^{1/2}\). A uniform upper bound for the product of the two smallest heights on either axis would give an absolute height cutoff. A uniform bound \(H_0\) for even one line would give qualitative finiteness, since \(|d|\le3H_0^6\) and the existing fixed-twist argument gives finitely many primitive grids per class. Both uniform upper bounds remain open. [Physical height transfer](../lean/WholeSquareHeronTwoLineHeight.lean) · [Root-box count](WholeSquareDeterminantCount.md) · [Fixed-twist finiteness](WholeSquareHeronFixedTwist.md)

### Large class refinements

Fix a nonzero raw value \(D\) and one first coordinate \(x>0\). With \(w=y^3-z^3\), the equation \(F(x,y,z)=D\) is equivalent to
\[
 4x^3 y^3=(w+x^3)^2-D,\qquad 4x^3 z^3=(w-x^3)^2-D.
\]
The two quadratics have two simple zeros each, and at most one common zero because \(x\ne0\). Their classes are independent modulo cubes in \(\mathbb C(w)^\times\) by their private simple zeros. The associated degree-nine Kummer extension proves geometric irreducibility of the affine plane curve in \((y,z)\). More explicitly its coordinate ring can be presented over \(\mathbb C[w]\) with two monic cubic equations and is free of rank nine. Its generic fibre is a field, so the ring is a domain. Its total degree in \((y,z)\) is six.

Theorem 3 of the same paper bounds the number of integral points on this degree-six affine curve in a box of height \(H\) by \(O(H^{1/6}\log(2H))\), uniformly in \(x,D\). Summing over \(x\le H\), then over \(u\le 3^{1/6}H|d|^{-1/6}\), yields the alternative class-fibre bound
\[
 M_d(H)\ll \min\{H^2,\ H^{13/6}|d|^{-1/6}\log(2H)\}.
\]
At the very top \(|d|\ge\kappa H^6\) with fixed \(\kappa>0\), and both heights at most \(H\), the positive sixth scales of both sides range over a bounded list. For each ratio one can count the sextuple jointly on the degree-six hypersurface \(F(a)=\lambda F(b)\) in \(\mathbb P^5\). Over the function field of \(b\) and the first coordinate of \(a\), the same private-root argument applies with \(D=\lambda F(b)\). This proves geometric integrality by Gauss's lemma, since the highest power in the third coordinate of \(a\) has coefficient one. The sextuple is primitive. Theorem 1 therefore gives a total of \(O_\kappa(H^4)\) pairs in this branch. These are counts in the projective line boxes. [Uniform projective and affine estimates, Theorems 1 and 3](https://arxiv.org/html/1904.13109)

## An infinite family with both heights unbounded

Take rational \(p\in[1/8,63/500]\) and set
\[
 s=4/5,\qquad h=\frac{253}{15625p},\qquad v=(p+h)/2,\qquad w=(h-p)/(2s),\qquad t=32/25.
\]
Define \(a=(1+v)/2, b=(1-v)/2, c=(t+w)/2, e=(t-w)/2\). The factorization \((v-sw)(v+sw)=253/15625\), with \(t=2s^2\), gives \(c^3+e^3=2(a^3+b^3)\). Consequently the aligned pair \((a,b,c),(e,a,b)\) has exactly equal Heron values. Direct bounds put \(b\) between \(0.43\) and \(0.44\), \(a\) between \(0.56\) and \(0.57\), and \(0.63<e<c<0.65\). In particular there are no aligned coincidences and the triples are different even projectively modulo permutations. For the latter, equality of the nonzero Heron values forces the positive multiplier to be one. If \(V=(c^3-e^3)/2\), then \(0<V<1/50<\min(a^3,b^3)\) and the Heron value is \(V^2-4a^3b^3<0\).

The three common-scale radicands are
\[
 b^3+V,\qquad a^3+b^3,\qquad a^3-V.
\]
All are positive. The middle one is never a rational cube by Fermat at exponent three. The completion over the reals does have nine distinct entries. Write \(X=a^3,Y=b^3,S=X+Y\). The nine cube values are strictly increasing in the following order:
\[
 Y(X-V),\ (Y+V)(X-V),\ X(Y+V),\ YS,\ (S-V)(Y+V),\
 S(Y+V),\ S(X-V),\ (S+V)(X-V),\ XS .
\]
The two gaps separating the three groups are positive by \(XV<Y^2\) and \(Y+2V<X\). The intervening differences are positive multiples of \(V\). The formulas for either projective triple recover \(p\) after normalizing the shared two coordinates to sum to one. In either triple only finitely many primitive representatives have height at most any fixed integer. Thus along any infinite sequence of distinct parameters, both reduced heights tend to infinity. Clearing the two contents separately keeps equality of signed sixth classes and fixes the same relative alignment once the two triples are put back at common scale.

Lean checks the projective injectivity on primitive physical grids, the exclusion of every projectively permuted alignment, the explicit positive family, the distinctness of its real cube values, the Fermat obstruction, and the identities used in the two integrality proofs. Geometric integrality, external point-counting estimates and the resulting asymptotic bounds are written arguments. [Lean](../lean/WholeSquareHeronProjectivePairs.lean) · [Pinned axiom audit](../evidence/WholeSquareHeronProjectivePairs.kernel.log)
