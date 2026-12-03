# Exact cancellation for all rectangle-defect proportions

Write \(F_e=1-q_e^3\), \(A_e=H_e V_e\) for the product of the horizontal and vertical cube gaps, and \(B_e\) for the product of the two opposite-diagonal roots. Cube additivity gives \(F_e=A_e/B_e^3\). For any pair \((e,f)\), remove \(\gcd(A_e,A_f)\) and \(\gcd(B_e,B_f)\), and let
\[
 a=A_e/\gcd(A_e,A_f),\quad b=A_f/\gcd(A_e,A_f),\quad
 c=B_f/\gcd(B_e,B_f),\quad d=B_e/\gcd(B_e,B_f).
\]
Thus \(F_e/F_f=ac^3/(bd^3)\). The axis gcd removes \(G^2\) in particular. The other gcd removes every physically shared opposite-diagonal root before taking the cube.

Because \(\gcd(a,b)=\gcd(c,d)=1\), the exact remaining cancellation is
\[
 C=\gcd(a,d^3)\gcd(b,c^3),\qquad
 D_{ef} C=\max(ac^3,bd^3),
\]
where \(D_{ef}\) is the multiplicative height of the positive rational proportion. At a prime the two crossed gcds have disjoint support, with depths \(\min(v_p(a),3v_p(d))\) and \(\min(v_p(b),3v_p(c))\). This includes cancellation across both axes for a pair with no common cell. The formula applies to all 36 unordered pairs, with either orientation, independently of any coincidences among the nine \(q_e\). [Lean ledger](../lean/WholeSquareRectangleDefectLedger.lean)

The final factor also has an individual-rectangle bound. Let \(L_e\) be the product of the other diagonal of \(e\). The identity \(A_e=B_e^3-L_e^3\) gives
\[
 \gcd(A_e,B_e^3)=\gcd(B_e,L_e)^3,\qquad
 C\mid \gcd(B_e,L_e)^3\gcd(B_f,L_f)^3.
\]
Thus subsequent cancellation cannot use new primes from other rectangles. It is supported entirely on common root factors across the two diagonals of either rectangle in the pair. [Lean content bounds](../lean/WholeSquareRectangleDefectLedger.lean)

Every opposite-diagonal root is a unit at every prime of \(G\). Indeed, its cube is of the form \(Z^3-G u\), and \(\gcd(G,Z^3)=1\) on a primitive grid. Hence \(G\) is coprime to \(\gcd(B_e,B_f)^3 C\). At these primes the full phase information is compatible with zero cancellation in the root factors. The exact formula confines their contributions to the two reduced axial weights. The earlier full-common-depth sieve gives bounds on the **size of \(G\)**, including \(8G\le Z^3-m^3\) and a sum of roots carrying the balanced phase factors. Those bounds concern a different set of factors from the root-side gcds in this formula. [Primitive grid coordinates](../lean/WholeSquareRectangleDefectShape.lean) · [Common-depth and phase sieve](WholeSquareOmissionSieve.md)

## The twelve shared-cell comparisons on the same axis

On every row band with row index \(i\), compare column box \(0\) or \(2\) to box \(1\), the outer span. With \(h_j=\mathrm{colGap}(g,j)\) the two proportions are
\[
 \frac{F_{i0}}{F_{i1}}=\frac{h_0}{h_1}
    \left(\frac{g_{\operatorname{hi}(i),0}}{g_{\operatorname{hi}(i),1}}\right)^3,
 \qquad
 \frac{F_{i2}}{F_{i1}}=\frac{h_2}{h_1}
    \left(\frac{g_{\operatorname{lo}(i),2}}{g_{\operatorname{lo}(i),1}}\right)^3.
\]
There are six such pairs and six more after transposition. Both the common vertical factor and a shared corner cube cancel. On either comparison let \(A=h_j/G,\ B=h_1/G\), and use \(x,y\) for the remaining numerator and denominator roots. For the reduced positive relation \(a/b=(A/B)(x/y)^3\), let \(u=(Z^3-y^3)/G,\ v=(Z^3-x^3)/G\) and \(P=Z^3\). Then
\[
 (bA-aB)P=G(bAv-aBu).
\]
Both bracketed integers are nonzero since \(x\ne y\). Coprimality gives \(G\mid bA-aB\) and \(P\mid bAv-aBu\). With \(GM=Z^3-m^3\) this gives
\[
 G\le D_{ef}M,\qquad Z^3\le D_{ef}M^2,\qquad D_{ef}\le M Z^3.
\]
In particular \(G\ge Z^2\) forces \(M<Z\) and \(D_{ef}>Z\) on **every** one of these comparisons. This is stronger than the lower bounds from the quadratic equation for a general pair. The upper bound uses the individual surviving roots and the two normalized axial gaps. The exact ledger further divides the two weights by their gcd, the surviving roots by their gcd and the last product by \(C\). [Lean overlap bounds](../lean/WholeSquareRectangleDefectOverlap.lean) · [General quadratic estimate](../lean/WholeSquareRectangleDefectBound.lean)

## An eight-root control for all 36 comparisons

Take the existing ellipse family with layout \((A,D,U;C,B,U_2;S,S_2,*)\) and missing root cube \(W=U^3+S^3-A^3\). All nine cell **values** satisfy the additive equations. The eight explicit integer roots have order \(n^2\), and the algebraic maximum root \(Z=W^{1/3}\) also has order \(n^2\). The opposite diagonal of any rectangle omits the minimum and maximum corners, so its root product always consists of two of the eight integral roots. The certified distinct irreducible reductions modulo 13 give bounded pairwise gcds of those root values by polynomial Bézout. The separate residue certificate for \(W\) bounds its gcd with every integral root value by the same reasoning.

Consequently \(\gcd(B_e^3,L_e^3)\) is bounded for all nine rectangles, including those whose main diagonal uses \(W\). The same-kind root gcd for a pair is its shared cell product times a bounded factor. Two distinct rectangles share at most one opposite-diagonal cell, so each residual root product is at least a constant times \(Z\). Since the axial weights are positive integers and the crossed gcd \(C\) is bounded, the exact ledger gives \(D_{ef}\gg Z^3\) simultaneously for all 36 pairs. In particular their nine \(q_e\) are distinct for sufficiently large \(n\). This written consequence uses the existing checked polynomial residue certificates. The control leaves the ninth root nonrational and supplies no claim about the branch \(G\ge Z^2\). [Ellipse family and Bézout argument](WholeSquareFibreHeight.md#the-branch-with-all-heights-growing) · [Lean residue certificates](../lean/WholeSquareFibreHeightControl.lean)

The outstanding factor on a shared-cell pair is the reduced ratio of one pair of individual roots, cubed, alongside the reduced axial ratio. At \(G\ge Z^2\), the ledger would rule out the branch if one such pair satisfied \(C\ge \max(ac^3,bd^3)/Z\), after removing the same-kind gcds. The common-modulus information does not supply that lower bound for \(C\), whose support is coprime to \(G\). The checked upper bound is \(MZ^3\). It gives neither a contradiction in the large-\(G\) branch nor an absolute \(Z\) bound in the small-\(G\) branch. The nine-ratio distinctness assumption makes every proportion nontrivial and leaves this height question open.
