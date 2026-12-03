# The second smallest rectangle cofactor

Let \(g\) be a positive sorted primitive full cube grid and \(Z=g_{22}\). Index the nine cards by the omitted row and column. For a card \(x=(i,j)\), write \(s_x\) for the gcd of its four corner roots, \(A_x\) for their maximum after division by \(s_x\), and \(M_x\) for the gcd of the two opposite products. Put
\[
 D_x=\frac{H_jV_i}{M_x^3}=c_x w_x^4 ,
\]
where \(c_x\) is fourth-power-free, \(w_x\ge1\), and \(H_j,V_i\) are the physical horizontal and vertical cube gaps. In particular \(M_x\) is \(s_x^2\) times the opposite-product gcd of the primitive shape. Let \(c_{(1)}\le c_{(2)}\le\cdots\le c_{(9)}\) count distinct cards with multiplicity in their coefficients. Lean tests \(c_{(2)}\le B\) by two distinct certificates \(D_x=cw^4\) with \(1\le c\le B\). The least positive coefficient in any such decomposition is precisely \(c_x\). [Exact reduced gaps](../lean/WholeSquareRectangleGapClasses.lean) · [Second cofactor in Lean](../lean/WholeSquareSecondRectangleCofactor.lean)

## What the overlap of two shapes determines

For any two cards \(x,y\), put \(d=\gcd(s_x,s_y)\), \(S=s_x/d\), \(T=s_y/d\). A shared root with normalized values \(a,u\) satisfies \(Sa=Tu\), with \(\gcd(S,T)=1\). If the common roots have normalized pairs \((a,b)\) and \((u,v)\), then
\[
 T\mid\gcd(a,b),\qquad S\mid\gcd(u,v),\qquad
 S\gcd(a,b)=T\gcd(u,v).
\]
Thus, writing \(\gamma_x=\gcd(a,b)\), \(\gamma_y=\gcd(u,v)\), the relative scales are \(S=\gamma_y/\gcd(\gamma_x,\gamma_y)\) and \(T=\gamma_x/\gcd(\gamma_x,\gamma_y)\). A single common root also determines the reduced scale ratio. Define
\[
 W=\max(SA_x,TA_y)\le A_xA_y .
\]
This is the maximum of the union of the kept roots in units of \(d\). In the two-root case the sharper upper bound is \(\max(A_x\gcd(u,v),A_y\gcd(a,b))\). [Shared-root and height lemmas](../lean/WholeSquareSecondRectangleCofactor.lean)

If the two cards differ on both axes, then \(d=1\) by primitivity and cube additivity. Their union contains both axes through the shared corner. The full identity at \((2,2)\) gives \(Z^3<2W^3\). The cube values from those five axial roots must match the two other supplied corners. At the two unmarked cells they must be positive integer cubes. This checks the entire completion up to the final order and distinctness tests. [Coprime scales](../lean/WholeSquareRectangleCoprime.lean) · [Two-card reconstruction](../lean/WholeSquarePairedRectangleMenus.lean) · [Explicit cutoff](../lean/WholeSquareSecondRectangleCofactor.lean)

If only the omitted columns differ, the cards share the same two retained rows. Here \(d\) is exactly the gcd of that six-root band. For every omitted root \(g_{ij}\), the reduced denominator of \(g_{ij}/d\) is **exactly \(d\)**. A prime common to the band and one omitted root divides the other two omitted roots by the rectangle identities and would violate primitivity. Every root in the retained band is at most \(dW\). Transfer its last horizontal cube gap to the last row, including the actual corner \(Z\). The positive integral cube step implies
\[
 Z^2<g_{22}^3-g_{21}^3\le(dW)^3 .
\]
The same \(d\) divides the scale of the third card with this omitted row. Its primitive shape height is therefore at most \(W\). For any card \(x\), \(D_x\le A_x^6\), since \(s_x^2\mid M_x\) and its larger opposite product is at most \((s_x A_x)^2\). All three cards on the band thus have \(c_x\le W^6\). They still share the same omitted row. A fourth card with a supplied shape bound would give a crossing pair by the four-mark lemma. All statements transpose to a common omitted column. Thus an effective bound on the shared scale bounds the completion height once the two shapes are supplied, and conversely \(d\le Z\). [Band intersection and primitivity](../lean/WholeSquareNineCornerCharts.lean) · [Four-mark lemma](../lean/WholeSquarePairedRectangleMenus.lean) · [Denominator and cutoff](../lean/WholeSquareSecondRectangleCofactor.lean)

For the row case, use a retained row with normalized entries \(a<b<c\), and let \(X<Y<U\) be the actual omitted row. Its entire completion problem in band units is
\[
 Y^3-X^3=(b^3-a^3)d^3,\qquad
 U^3-X^3=(c^3-a^3)d^3,\qquad \gcd(X,d)=1 .
\]
Fixing the band determines the two gaps and the two retained starts on the shift curve. The omitted row must come from a third positive rational start with all three roots rational. Both selected rectangle cofactors use only cells of the band. With the extra bound \(X\le B_0\), the first equality is a monic Thue equation with noncube coefficient \(b^3-a^3>0\) by FLT at exponent three. It gives \(d\le\mathcal T(b^3-a^3,B_0)\), or the maximum of \(\mathcal T(D,B_0)\) over \(D\le W^3\) when only \(W\) is supplied. The bound for \(Z^2\) then makes enumeration effective. Both \(X,d\) remain variable in the common right-hand side and scale of the two equations when only the band is given. The same applies after transposition. [Third-start equations and their rational-point input](WholeSquareTwoShiftEffectivity.md) · [Monic Thue hypotheses](../lean/WholeSquareSecondRectangleCofactor.lean)

## Exact exhaustion criterion and arithmetic obstruction

Every transversal \(\sigma\) of the nine cards contains at least two cards of coefficient at least \(c_{(2)}\). Multiplying their exact gap equations gives
\[
 c_{(1)}c_{(2)}^2
  \left(\prod_i M_{i,\sigma(i)}\right)^3
  \left(\prod_i w_{i,\sigma(i)}\right)^4
 \ \le\ \Delta,\qquad
 \Delta=\left(\prod_j H_j\right)\left(\prod_i V_i\right).
\]
Write \(M_\sigma=\prod_i M_{i,\sigma(i)}\) and \(w_\sigma=\prod_i w_{i,\sigma(i)}\). The second statistic is at most \(B\) if any one of the six transversals satisfies \(\Delta < c_{(1)}(B+1)^2 M_\sigma^3 w_\sigma^4\). This estimate requires a bound on a stripped matching product. A bound on the fourth-power class of \(\Delta\) does not give that estimate. [Matching budget in Lean](../lean/WholeSquareSecondRectangleCofactor.lean)

The second local table has unit roots at every cell for any prime \(p>7\), including the omitted centre. Thus the local valuations of the nine shape scales, their overlap gcds, and the nine \(M_x\) are all zero. The first marked gap product and the full \(\Delta\) are exact integer fourth powers. All eight other gap products have valuation 2 or 3. Consequently **every** decomposition \(D_x=cw^4\) in the corresponding unit-normalized local model has \(p^2\mid c\) outside the marked card. In the formulation with integer values this is asserted for the raw integer gap products, since normalization by any local unit leaves their depth unchanged. Thus even a clean first card with all those gcd valuations prescribed cannot locally force a second coefficient bounded independently of \(p\). This table consists of integer cube values and roots in \(\mathbb Z_p\). Simultaneous rational cubeness is the remaining global condition. [Local construction and exact products](../lean/WholeSquareRectangleGapLocal.lean) · [All eight divisibilities](../lean/WholeSquareSecondRectangleCofactor.lean)

For a fixed \(B\), reducing the two opposite products to \(u<v\) gives \(v^3-u^3=cw^4\). Darmon–Granville supplies a finite ratio menu, and the genus-four rectangle fibres give a finite primitive shape menu. The two-rectangle theorem joins two distinct cards into a complete primitive line, with shift finiteness handling the remaining starts. In Lean this gives the exact equivalence
\[
 \bigl\{\text{primitive sorted full grids}\bigr\}\text{ finite}
 \quad\Longleftrightarrow\quad
 \exists B\ \forall g,\ c_{(2)}(g)\le B ,
\]
under the three stated finiteness inputs. Hence even a non-effective uniform bound for the second statistic would settle primitive finiteness. The fourth-power decomposition contains the unknown \(w^4\), so bounding \(c\) alone is a homogeneous \((3,3,4)\) restriction. It gives neither a bounded right-hand side for Thue nor a numerical menu of the ratio and shape points. Even with an effective shape menu, the aligned cases still need the band-scale or third-start bound described above. [Two-card finiteness](../lean/WholeSquareTwoRectangleLines.lean) · [Sublevel and equivalence in Lean](../lean/WholeSquareSecondRectangleCofactor.lean)

Changing charts, canceling a shared scale, or clearing rational denominators preserves the projective class of the nine labelled roots. The positive sorted primitive representative of that class is unique, so these moves preserve \(Z\). Two crossing shapes also leave no choice of another full primitive completion with the same labels. For aligned shapes, replacing the omitted row or column would require a new rational point giving all three cubes of that missing line, with a proof that the new primitive height strictly decreases. The overlap gcd compares two descriptions of the current band and supplies no such point. The earlier canonical-model classification also gives height invariance for dominant rational self-maps with its written geometric inputs. Rational choice in a genuinely multivalued correspondence remains a separate arithmetic problem. [Canonical model and descent](WholeSquareCanonicalRigidity.md) · [Normalization and injectivity](../lean/WholeSquareProjectiveUniform.lean) · [No descent under recharting](../lean/WholeSquareSecondRectangleCofactor.lean)

[Source SHA-256 and pinned kernel output](../evidence/WholeSquareSecondRectangleCofactor.kernel.log)
