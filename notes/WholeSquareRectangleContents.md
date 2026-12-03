# Simultaneous rectangle contents and counting by one axial twist

Let \(g\) be a sorted positive primitive additive grid of cubes and \(Z=g_{22}\). Index each rectangle by its omitted row and column \((i,j)\). Write \(s_{ij}\) for its four-root gcd and \(h_{ij}\) for its primitive projective height. Put \(H=\min h_{ij}\). A large joint rectangle content or a small cubefree part of a single axial gap gives a power saving in the box \(Z\le B\). The latter applies to grids whose nine primitive rectangle heights are all large. [Uniform rectangle-fibre count](WholeSquareRectangleFamily.md) · [Lean transfers](../lean/WholeSquareRectangleContents.lean)

## Hesse weight and both band contents on the same nine rectangles

Let \(u_i,v_j\) be the six-root contents of the complementary row and column bands, and let \(w_{ij}\) be the private overlap in \(s_{ij}=u_i v_j w_{ij}\). Write \(T=(\prod_i u_i)(\prod_j v_j)\). Let \(Q_H\) denote the Hesse excess, with physical weights \(q_{ij}\) whose product is \(Q_H\). This notation distinguishes the Hesse excess from the after-inert cofactor \(E\).

The weight \(q_{ij}\) divides each of the four complementary cubes and the cube at \((i,j)\). It therefore divides \(\gcd(s_{ij},g_{ij})^3\). The centre budget puts \(\gcd(s_{ij},g_{ij})\) in the private overlap \(w_{ij}\), so all the band powers can be retained separately. Multiplying the nine divisibilities gives
\[
Q_H T^9\mid \prod_{i,j}s_{ij}^{\,3},\qquad
H^{27}Q_H T^9\le Z^{27}.
\]
In particular a lower bound \(Q_H T^9\ge Z^\theta\), for \(0<\theta\le3\), gives \(H\le Z^{1-\theta/27}\) and
\[
\#\{g: Z\le B,\ Q_H T^9\ge Z^\theta\}
 \ll_\epsilon B^{4/3-4\theta/81+\epsilon}.
\]
In the saturated branch \(Q_H>Z^3\), this gives \(H<Z^{8/9}\) and \(O_\epsilon(B^{32/27+\epsilon})\) grids, with no restriction on the support of the nine weights. The product inequality also applies below saturation. [Centre budget](../lean/WholeSquareNineCornerCharts.lean) · [Physical Hesse weights](WholeSquareXiaoHesseWeights.md) · [Saturated width and exact residual](WholeSquareXiaoHesseWidth.md) · [Checked joint inequality](../lean/WholeSquareRectangleContents.lean)

## One axial cubefree class gives a subpower catalogue

Fix an ordered row pair \(i<k\). Write \(V=g_{k0}^3-g_{i0}^3=dq^3\) with \(d>0\) cubefree and \(q>0\) integral. For every column \(j\) the rational pair
\[
(x_j,y_j)=(g_{ij}/q,g_{kj}/q)
\]
lies on \(y^3-x^3=d\). Two such pairs in distinct prescribed columns give the rectangle key, by dividing their four entries by the first entry. The common positive integer cube scale \(q\) cancels. For \(Z\le B\), each corresponding point on the fixed Fermat curve after untwisting has cubed projective coordinates \([g_{ij}^3:g_{kj}^3:V]\), of height at most \(B^3\). The canonical-height comparison, rank bound \(1+2\omega(3d)\), and shortest-vector estimate used for the uniform rectangle fibres therefore apply to the entire marked set at this \(d\), independently of \(q\). They give \(O_\epsilon(B^\epsilon)\) points, uniform in \(d\). Taking two points and then the uniform projective rectangle completion bound still costs only \(O_\epsilon(B^\epsilon)\), after splitting \(\epsilon\). This counts full primitive grids. Each fibre uses actual distinct roots and the ninth cube equation through the completion theorem. [Uniform packing estimate](WholeSquareRectangleFamily.md#uniform-arithmetic-multiplicity-and-the-remaining-image-condition) · [Exact catalogue and fibre transfers](../lean/WholeSquareRectangleContents.lean)

Consequently any menu of \(m\) positive cubefree integers contains an axial class for at most \(O_\epsilon(m B^\epsilon)\) primitive grids of height at most \(B\). The six placements cost only a constant. In particular
\[
\#\{g: Z\le B,\ \min d_{\rm axial}\le Y\}
 \ll_\epsilon B^\epsilon \min(Y,B^3).
\]
This differs from counting pairs of small cores on one axis. Fixing a single class already bounds the number of projective rectangle keys because the two marked pairs come from the same elliptic twist. [Earlier two-core count](WholeSquareGenusTenUniformCount.md#counting-only-two-small-cores-on-one-axis)

There is an exact connection to the nine contents. In one two-row band let \(a_j=\gcd(g_{ij},g_{kj})\) and \(L=\operatorname{lcm}_j a_j\). The three rectangle scales of that band are the pairwise gcds of the \(a_j\). With \(u=\gcd(a_0,a_1,a_2)\),
\[
L\prod_{c}\!s_{r,c}=u\prod_j a_j,\qquad L^3\mid V,\qquad dL^3\le Z^3 .
\]
For the first identity, sort the three local depths \(x\le y\le z\). Both sides have depth \(2x+y+z\). For the second, the three opposite gaps agree. For the last, \(L\mid q\) by cubefreeness of \(d\), including at \(3\). The lcm can be large while each pairwise gcd remains small. The factor \(\gcd(d_i,d_k)\operatorname{lcm}_j e_j\) from relative content incidence divides \(L\), where \(d_i,e_j\) are the ordinary line contents. Thus a pooled pair gcd lcm of size at least \(B^{5/9+\eta}\) implies \(d\le B^{4/3-3\eta}\) and a count with that exponent, even if the rectangle scales themselves are small. [Line normalization](WholeSquareRelativeContentIncidence.md#the-opposite-rectangle-pays-for-private-prime-powers) · [Pair lcm and all-prime bound](../lean/WholeSquareRectangleContents.lean)

## Tradeoff between large rectangle heights and large twist classes

Let \(c_{ij}=g_{ij}/(d_i e_j)\) be the ordinary line-stripped cores and \(P=c_{22}c_{01}c_{10}\). Keep the exact gap quotients \(\lambda,\mu\) for the adjacent row and column pairs \((0,1)\) of the opposite inner rectangle, as in relative content incidence. The duplicated endpoint factors in that bound are \(u_0u_1\) and \(v_0v_1\), so their product is at most \(s_{00}s_{11}\). Both of those rectangles reach \(Z\). This gives
\[
H^6\lambda\mu\le Z^3 P^3.
\]
The two cubefree classes \(d_V,d_H\) are at most \(\lambda,\mu\), respectively. Thus for \(0<\delta\le17/9\), if \(P\le Z^{17/9-\delta}\), every grid in \(Z\le B\) has either
\[
H\le B^{1-9\delta/26}
\quad\text{or}\quad
\min(d_V,d_H)\le B^{4/3-6\delta/13}.
\]
If both fail, \(H^6d_Vd_H>B^{26/3-3\delta}\), contrary to the displayed tradeoff. Each option gives the same count \(O_\epsilon(B^{4/3-6\delta/13+\epsilon})\). In particular a bound \(\max c_{ij}\le Z^\gamma\) on a family for any fixed \(\gamma<17/27\) gives a power saving on that family. [Previous endpoint inequality](WholeSquareRelativeContentIncidence.md#the-opposite-rectangle-pays-for-private-prime-powers) · [Checked tradeoff](../lean/WholeSquareRectangleContents.lean)

The original corner-product bound has a different placement. Under the crossed-table permutation, the four arms about a cell \((i,j)\) in the additive layout are the corners of a single original semi-magic rectangle. Its raw product exceeds \(Z^2\). If \(D=\operatorname{lcm} d_i\) and \(F=\operatorname{lcm} e_j\), primitivity gives \((\prod d_i)(\prod e_j)=DFT\) by taking maximum and middle valuations on each axis. Therefore
\[
Z^2 < DFT\,d_i e_j \prod_{\operatorname{arms}(i,j)} c.
\]
Choosing minimum \(d_i\) and minimum \(e_j\) gives a four-core product \(>Z^2/(DFT)^{4/3}\). This uses the original corner estimate on the additive arms. Applying it instead to the four corners of the omitted rectangle would change the placement. [Original corner estimate](WholeSquareRarityCornerProduct.md) · [Crossing and core product in Lean](../lean/WholeSquareRectangleContents.lean)

## The remaining family

For fixed \(0<\eta<1\), the two count transfers give \(O_\epsilon(B^{4/3-\eta+\epsilon})\) grids outside the family with
\[
H>B^{1-\eta},\qquad d_{\rm axial}>B^{4/3-\eta}\ \text{on all six bands}.
\]
In the remaining family \(Z>B^{1-\eta}\), \(s_{ij}<B^\eta\) for every rectangle, and \(Q_H T^9<B^{27\eta}\). All six pooled pair lcms are \(<B^{5/9+\eta/3}\), as are both entire line lcms \(D,F\). The tradeoff forces \(P>B^{17/9-8\eta/3}\). The original corner bound also forces the four core arms at the selected minimum-content pivot to have product \(>B^{14/27-62\eta/9}\). These inequalities apply to the actual primitive grid.

The joint geometric rectangle image already has a dominant individual projection and a dominant, generically degree-nine projection onto the product for opposite rectangles sharing the middle cell. For the latter, the two omitted cube values give independent cubic radicals. Hence a fixed proper algebraic cut in either of those targets cannot follow merely from the simultaneous algebraic projection identities. An arithmetic count of the high-height, high-twist image is still needed for an unconditional saving over \(B^{4/3+\epsilon}\). A uniform power drop for \(H/Z\) on all primitive grids remains open. [One-rectangle geometry](WholeSquareRectangleFamily.md#the-base-its-two-twists-and-dominance) · [Opposite-rectangle geometry and arithmetic scope](WholeSquareRectangleProductRigidity.md) · [Lean and audit](../lean/WholeSquareRectangleContents.lean) · [Pinned audit](../evidence/WholeSquareRectangleContents.kernel.log)
