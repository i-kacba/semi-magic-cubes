# Four independent moduli invariants of the full root fourfold

Four elliptic quotient invariants on the full fourfold are algebraically independent. They come from two axial sextics and two genuine pairs of rectangles. Their joint height is comparable to the primitive root height on every positive distinct grid. There is also an obstruction to a smooth nonisotrivial moduli family over the entire open where all nine roots are nonzero. The arithmetic restriction needed to bound the actual rational moduli image remains open.

## Fixed targets and smooth families

Let \(V\subset\mathbf P^8\) be the original projective root fourfold. Cubing its coordinates gives a finite dominant map to the additive \(\mathbf P^4\), of geometric generic degree \(3^8\). The audited resolution has \(q=0\), so any rational map from \(V\) to a fixed curve of positive genus is constant, by Weil extension and the Abel–Jacobi embedding. In particular a one-dimensional image of any rational moduli map from \(V\) has geometric genus zero after normalization. The canonical-model classification of dominant rational self-maps imposes finite symmetry orbits on \(V\). It does not impose constancy on maps to a different moduli space. [Original model and irregularity](translated_pencil_review.md#irregularity-and-invariant-maps-theorem-1) · [Dominant self-maps](WholeSquareCanonicalRigidity.md)

There is a stronger statement for a genuine moduli family over the whole cell complement \(U=\{x_{ij}\ne0\}\) or any connected finite étale cover \(W\to U\). Any smooth projective family of curves of fixed genus at least one over \(W\) has constant geometric curve moduli. For an abelian scheme with a polarization the same argument gives constant geometric abelian moduli. The base has \(\pi_1(W)=H\le\mathbb Z^8\) of finite index by the graphic cell arrangement. The eight coordinates are the meridians of the nonpivot cells, normalized by the pivot. Some positive power of each coordinate meridian belongs to \(H\) and occurs as a boundary meridian after normalization, up to further powers. This holds at generic points of the single-cell divisors, where the covering is étale in the other coordinates. [Cell complement and lifted meridians](WholeSquareProjectiveUniform.md#covers-ramified-only-at-zero-cells)

For the family, take the polarized weight-one variation on \(H^1\). Deligne semisimplicity makes its complex monodromy representation semisimple. Since \(H\) is abelian, it splits into characters. At each lifted boundary meridian the local monodromy theorem gives quasi-unipotence, so all character values there are roots of unity. Some further power of each coordinate meridian acts trivially. A common multiple kills a finite-index coordinate sublattice, so the monodromy image is finite. Lean checks precisely this lattice step with separate powers at the eight meridians. After a further finite étale cover killing the image, the period map is single-valued into Siegel space. In its bounded realization its coordinate functions extend across the boundary of a smooth projective compactification by the removable singularity theorem. They are constant by compactness, and Torelli gives the curve statement. [Semisimplicity](https://www.numdam.org/item/PMIHES_1971__40__5_0/) · [Local monodromy](https://www.numdam.org/item/PMIHES_1971__39__175_0/) · [Lattice argument in Lean](../lean/WholeSquareFourModuli.lean)

The same proof permits deleting a closed set of complex codimension at least two inside \(W\), since that does not change the fundamental group and the boundary meridian powers can be read on a resolution. Thus a nonisotrivial smooth family needs a divisor of degeneration inside the cell complement, or a base change ramified there. The statement concerns genuine families, including maps to fine moduli of smooth curves. A rational map on a smaller open, or a coarse moduli map without a smooth family across its special values, can vary. The earlier finite étale cover theorem also excludes maps from \(W\) to a fixed positive-genus curve after smooth compactification. [Finite-cover target obstruction](WholeSquareProjectiveUniform.md)

## Two axes and two pairs of rectangles

Normalize the smallest pivot cube to \(1\), and write the additive values as
\[
 1+v_i+h_j,\qquad
 (h_0,h_1,h_2)=(0,\lambda k,k),\qquad
 (v_0,v_1,v_2)=(0,\rho w,w).
\]
Here \(k,w>0\) and \(0<\lambda,\rho<1\) on the sorted positive distinct chamber. Over the function field the four parameters provide a rational chart on the additive base. Cubing maps the root fourfold dominantly to that base, so the four remain algebraically independent on the full root fourfold.

Put \(e(x)=x/(1+x)\). For an anchored rectangle \((0,i)\times(0,j)\), its complement is
\[
 L_{ij}=1-\frac{1+v_i+h_j}{(1+v_i)(1+h_j)}=e(v_i)e(h_j).
\]
Use the two levels \(Q_1=L_{11}L_{12}\) and \(Q_2=L_{11}L_{22}\). Each is a product of the complements on two distinct physical rectangles, with the positive genus-two model \(C_Q:Y^2=X^6+(4Q-2)X^3+1\) from the two-rectangle construction. In particular \(Q_2\) is the original corner level. Both levels lie in \((0,1)\). [Two-rectangle construction](../lean/WholeSquareAnyRectangleProduct.lean) · [Corner sextic and elliptic quotients](WholeSquareComplementSexticMarks.md)

The recovery is triangular. Put \(R=Q_2/Q_1\) and \(S=Q_1/e(\rho w)^2\). Then
\[
 R=\frac{1+\rho w}{\rho(1+w)},\qquad
 w=\frac{1-\rho R}{\rho(R-1)},\qquad
 \lambda(1-S)k^2-S(1+\lambda)k-S=0.
\]
The first formula has \(R>1\) and the quadratic has one positive root since \(0<S<1\). This recovers the additive values uniquely on the positive chart once \((\lambda,\rho,Q_1,Q_2)\) are given. In the function field the same formulas give \(w\) rationally and \(k\) algebraically in the four parameters, with a nonzero quadratic. Therefore the four parameters have transcendence degree four. Lean checks the formulas and the algebraic recovery certificate. [Lean reconstruction](../lean/WholeSquareFourModuli.lean)

For the two axial sextics use their degree-two elliptic quotients with invariant \(j_{\rm ax}(t)\). For the two rectangle sextics use the plus quotient with invariant \(j_{\rm rect}(Q)\). The formulas on these labelled charts are
\[
 j_{\rm ax}(t)=-27t(t+8)^3/(1-t)^3,\qquad
 j_{\rm rect}(Q)=27(8Q+1)^3/[Q(1-Q)^3].
\]
Both are nonconstant rational maps of degree four. A polynomial obtained by clearing either denominator is nonzero even with the \(j\)-value fixed: substituting the parameter \(1\) leaves a nonzero constant from the other term. Hence
\[
 j_{\rm ax}(\lambda),\quad j_{\rm ax}(\rho),\quad
 j_{\rm rect}(Q_1),\quad j_{\rm rect}(Q_2)
\]
are algebraically independent. The proof uses all nine cube equations through the additive base and its finite root cover. It works on the full fourfold rather than on a restricted family in which one axis scale is chosen first. [Axial quotient formula](WholeSquareMarkedUniformity.md#the-actual-moduli-and-degrees) · [Rectangle quotient formula](WholeSquareComplementSexticMarks.md#elliptic-maps-and-ranks) · [Algebraicity over the invariants in Lean](../lean/WholeSquareFourModuli.lean)

For a fixed smooth genus-two curve there are only finitely many degree-two elliptic quotients, since they are attached to involutions in its finite automorphism group. Thus forgetting the quotient labels leaves the four-dimensional moduli image of the four curves, or of their principally polarized Jacobians by Torelli. Passing to the unordered four-tuple is another finite quotient. Each of the four Jacobians is geometrically isogenous to the square of its selected elliptic quotient. Independence of the four \(j\)-values excludes a generic isogeny relation between distinct entries, by the modular-polynomial criterion. The strict chamber even gives opposite signs for the axial and rectangular \(j\)-values. Equality of some invariants on proper special loci is compatible with the computation. [Axial isogeny](WholeSquareMarkedUniformity.md#the-actual-moduli-and-degrees) · [Rectangle isogenies](WholeSquareComplementSexticMarks.md#elliptic-maps-and-ranks)

The product with its product principal polarization also gives a single four-dimensional image in \(\mathcal A_8\). Its theta divisor has four components, each an irreducible curve theta times the other three factors. Quotienting the product by the connected translation stabilizer of a component recovers its genus-two Jacobian and theta up to translation. This recovers the unordered four-tuple from the principally polarized product.

There is a single connected curve realizing the same moduli dimension on a dense open. Use the same affine variable \(X\) in the four normalized monic sextics, in the forms \(X^6+(4-2t)X^3+t^2\) for the axes and \(X^6+(4Q-2)X^3+1\) for the rectangles. Their branch sets at the generic point are pairwise disjoint. Indeed a root of one sextic is nonzero and algebraic over the field of its parameter. Substituting it into another sextic gives a nonzero polynomial in that sextic's independent parameter. On this open the compositum of the four quadratic fields is connected of degree \(16\), with private simple zeros of the four radicands. It has twenty-four finite branch points of index two and no branch at infinity. Riemann–Hurwitz gives genus \(81\). Each original genus-two curve is a quotient by an order-eight deck subgroup. A fixed smooth genus-\(81\) curve admits only finitely many such subgroups because its automorphism group is finite. Thus this rational map to \(\mathcal M_{81}\), and its Torelli map to \(\mathcal A_{81}\), have four-dimensional image. This construction of a single curve requires the branch-disjoint open. The product polarization construction uses all positive distinct grids. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

The offset-only nine-root translation curve has three moduli parameters and omits the translation start. The two rectangle levels above recover the absolute location of the pivot relative to the gaps and give joint dimension four. Positive distinct algebraic grids of bounded field degree already have dense four-dimensional moduli image. Choose a dense set of rational additive parameters in the real open and extract the eight positive normalized roots. Each resulting field has degree at most \(3^8\). Thus a proper relation on the moduli of all rational full grids would be a further arithmetic assertion about lifts over \(\mathbb Q\). [Earlier three-dimensional translation moduli](WholeSquareMarkedUniformity.md#the-actual-moduli-and-degrees)

For a supplied rational tuple of the four \(j\)-values, the exact image test is arithmetic and finite. Take the rational preimages for the four degree-four maps and keep the positive chart of the recovery. The horizontal quadratic has rational positive root exactly when
\[
 S\bigl(4\lambda+(1-\lambda)^2S\bigr)
\]
is a rational square. After finding that root, the eight nonpivot values \(1+v_i+h_j\) must all be rational cubes and the nine positive values must be distinct. These conditions suffice, by clearing the root denominators and dividing their common content. The test gives no bound on which rational tuples to supply.

## Height recovers the missing scale

Use the logarithmic projective height \(h\) and put
\[
 H=1+h(\lambda)+h(\rho)+h(Q_1)+h(Q_2).
\]
The rational expression for \(w\) gives \(h(w)\ll H\), and then \(h(S)\ll H\). For the horizontal quadratic write \(\lambda=m/n,\ S=p/q\) with both fractions reduced and \(0<m<n,\ 0<p<q\). If \(k=u/v>0\) is reduced, the cleared equation is
\[
 m(q-p)u^2-p(m+n)uv-pn v^2=0.
\]
Coprimality gives \(u\mid pn\) and \(v\mid m(q-p)\), so \(h(k)\le h(\lambda)+h(S)\). The other two gaps \(\lambda k,\rho w\) have height \(O(H)\) as well.

Every primitive integral root grid has projective cube-value height exactly \(3\log Z\). Cubing does not introduce common content, and the maximum cube is \(Z^3\). The normalized additive reconstruction then gives \(\log Z\ll H\). Conversely the four level and gap formulas give \(H\ll 1+\log Z\). The two degree-four maps on \(\mathbf P^1\) have no base points after homogenization, so \(h(j)=4h(t)+O(1)\) for either map. This yields
\[
 1+\log Z\ \asymp\ 1+\sum_{i=1}^4 h(j_i)
\]
with absolute constants on the physical chart. The estimates need no hypothesis on the gaps or root widths. [Projective height under a morphism](https://doi.org/10.1007/978-1-4613-8655-1) · [Earlier height transfer for the axial quotient](WholeSquareMarkedUniformity.md#the-actual-moduli-and-degrees)

The same comparison holds with \(1+\sum h(j)\) replaced by a sufficiently large absolute constant plus the stable Faltings height of the product of the four Jacobians. The axial isogenies to the elliptic squares have degree three. For a rectangle sextic let \(F=(f_{+*},f_{-*})\) be the map to the two elliptic quotients. The pullbacks have opposite eigenvalues for the reciprocal involution, since the hyperelliptic involution is minus one. The cross terms in \(FF^\vee\) therefore vanish, and the two diagonal terms are multiplication by two. This gives degree four for \(F\). Composing on one factor with the geometric three-isogeny gives degree twelve to the plus elliptic square. The bounded isogeny degrees and \(12h_F(E)=h(j(E))+O(\log(2+h(j(E))))\) give the asserted comparison. [Axial isogeny and moduli heights](WholeSquareMarkedUniformity.md#the-actual-moduli-and-degrees) · [Rectangle quotient involutions and three-isogeny](WholeSquareComplementSexticMarks.md#elliptic-maps-and-ranks)

A uniform height bound on the joint rational moduli image would give a bound for \(Z\). The reconstruction gives a direct height transfer, separate from rational-point counts on individual moduli fibers. The geometry allows variation of all four invariants, and a polynomial identity cutting down the rational image, or a height bound on that image, still needs arithmetic using the simultaneous rational cube lifts. Neither the finite symmetry group nor the nonisotriviality obstruction supplies that step.

Lean checks the anchored complements, the triangular reconstruction, the nonzero annihilating polynomials, the transcendence-degree transfer, the rational-root divisibilities and the finite meridian quotient. The geometric cubing model, moduli and elliptic quotient identifications, monodromy theorems, Torelli and the remaining height comparisons are written inputs.

Lean 4.33.1 in the original environment checked all ten declarations at FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 `d7d7386787dd2ca335d49a381eaf51f2f2c0725ad449e7fa37987391e188dc8d`. [Pinned kernel transcript](../evidence/WholeSquareFourModuli.kernel.log)
