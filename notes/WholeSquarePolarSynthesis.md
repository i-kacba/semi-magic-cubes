# One small polar coordinate and the scale of a full grid

Work in the sorted additive model of the semi-magic square. Its positive integer roots \(g_{ij}\) are distinct, their cubes have the form \(s_i+t_j\), and the gcd of all nine roots is one. Write \(Z=g_{22}\). A line may be any of the three rows or three columns of this model. [Additive model and exact target](../lean/ThreeRationalTranslates.lean)

## What one polar coordinate controls

For roots \(x<y<z\), put \(A=x^2-yz,\ B=y^2-xz,\ C=z^2-xy\) and \(V=C/\gcd(A,B,C)\). The polar map recovers the original proportions. Indeed, \(A^2-BC=xS\) and its cyclic permutations, with \(S=x^3+y^3+z^3-3xyz>0\). For the primitive line height \(X=z/\gcd(x,y,z)\), the inverse map gives \(X<3V^2\). The forward bound \(V<X^2\) follows by dividing the original roots by their gcd. On the resulting integral triple the last polar numerator is \(X^2-x'y'<X^2\), and the polar gcd is positive. Thus a uniform bound on one line's \(V\) and a uniform bound on one line's \(X\) are equivalent, with the line chosen separately for each grid. [Polar involution](../lean/WholeSquareReverseRowConjugateControl.lean) · [Both strict inequalities and the uniform equivalence](../lean/WholeSquarePolarNumerators.lean) · [Kernel](../evidence/WholeSquarePolarNumerators.kernel.log)

Given \(V\le M\), a finite table of signed primitive polar triples supplies all possible marked line shapes. Each shape has finitely many full rational completions by Faltings on a smooth genus-two quotient. Consequently the existence of one absolute \(M\) for the minimum of the six \(V\)'s is equivalent to finiteness of the primitive grids. The table of shapes is computable for a supplied \(M\). Computing their completions requires more information about rational points. Lean takes rational-point finiteness as an explicit hypothesis. [Finite table](../lean/WholeSquarePolarMenu.lean) · [Equivalence and kernel](../evidence/WholeSquareShiftFinitenessBridge.kernel.log)

## Recovering the scale from three genus-two quotients

Mark one row with primitive roots \(a_0<a_1<a_2\) and divide the whole grid by the gcd \(d\) of that row's roots. The three roots \(x,y,z\) in each other row now have a common reduced denominator \(w\), since their cube differences are integers. Consider the three rational numbers
\[
 u_0=xy/z,\qquad u_1=xz/y,\qquad u_2=yz/x .
\]
Each is the first coordinate of a point on one of three genus-two curves fixed by the marked shape. For the ordering \(x,y,z\), put \(H=y^3-x^3,\ K=z^3-x^3\). The equation is \(v^2=u^6+(4K-2H)u^3+H^2\) with \(v=2x^3+H-u^3\). The other two curves use the corresponding permutations. [Curve and marked coefficients](../lean/WholeSquareSexticDenominators.lean)

The gcd of any two of the three reduced denominators is exactly \(w\). At a prime dividing \(w\), all three roots have the same negative valuation, which each quotient retains. At any other prime the roots have nonnegative valuations. A quotient then has a denominator divisible by that prime only if the valuation of its omitted root exceeds the sum of the other two valuations. At most one root can do this. [Pairwise gcd proof](../lean/WholeSquareSexticDenominators.lean)

Write \(m_j,n_j\) for the projection denominators of the two other rows. Then
\[
 d=\gcd_{0\le j<3}\operatorname{lcm}(m_j,n_j).
\]
For each prime, at most two of the three projections can carry excess from either row. The remaining projection sees exactly the larger of the two row-denominator exponents. Primitivity of the full grid identifies their lcm with \(d\). This last step uses both complete translated rows. [Scale reconstruction](../lean/WholeSquareSingleLineHeight.lean) · [Projection formula and kernel](../evidence/WholeSquareSexticDenominators.kernel.log)

Suppose that, for each projection \(j\), a positive integer \(B_j\) is certified to be a multiple of the denominators of both possible completions under consideration. A complete denominator table gives such a multiple by taking its lcm. Put \(G=\gcd(B_0,B_1,B_2)\). The exact formula gives \(d\mid G\), hence
\[
 Z^2 < (a_2^3-a_0^3)G^3 < (3V^2G)^3 .
\]
These height bounds need no rational-point finiteness assumption. For a finite menu of line shapes, computable covers for every shape give a searchable global range **if every grid has a line in that menu**. Only the common divisor of the three covers enters the range. On a given grid the sharp covers \(B_j=\operatorname{lcm}(m_j,n_j)\) recover the already existing scale \(d\). A uniform estimate must therefore come from information on the allowable points or from the transverse equations. [Height from covers](../lean/WholeSquareSexticDenominators.lean) · [Kernel](../evidence/WholeSquareSexticDenominators.kernel.log)

For a primitive integral line, the same three projections also encode its polar gcd. It equals the gcd of the reduced numerators of \(z-xy/z,\ y-xz/y,\ x-yz/x\) and is coprime to \(xyz\). Indeed, reducing each difference can only cancel a factor of the corresponding root. A prime dividing all three polars and any root would divide all three roots. These numerators describe a part of the shape, while the denominators at the two translated rows recover the physical scale. [Numerator identity](../lean/WholeSquarePolarNumerators.lean) · [Kernel](../evidence/WholeSquarePolarNumerators.kernel.log)

## Crossing the two sets of denominator bounds

Apply the construction once to a row and once to a column. Write \(G_h,G_v\) for the respective gcds of certified covers, and \(K_h,K_v\) for their primitive outer cube gaps. The two physical line contents \(d_h,d_v\) are coprime. A prime dividing both would divide a whole row and a whole column. Cube additivity would propagate that prime to all nine cells, contradicting primitivity. It follows that
\[
 d_hd_v\mid\operatorname{lcm}(G_h,G_v),\qquad
 Z^4<K_hK_v\operatorname{lcm}(G_h,G_v)^3 .
\]
The two one-line inequalities multiply to \(Z^4<K_hK_v(d_hd_v)^3\). A prime power appearing in both covers can contribute to just one of these two actual contents. For example, if the same positive \(G\) covers both contents, it contributes \(G^3\) to the last bound. This retains arithmetic information lost by multiplying the two separate upper bounds. The projected points on both axes still need to come from the same ninth cube. [Coprimality in a primitive grid](../lean/WholeSquareArrangementCross.lean) · [Crossed inequality](../lean/WholeSquarePolarGapCover.lean) · [Kernel](../evidence/WholeSquarePolarGapCover.kernel.log)

The real step next to the largest root gives a second way to use the covers. For a marked row put \(\delta=a_2-a_1\) and \(W=g_{22}-g_{21}\). The terminal cube gap is independent of the row in which it is measured. Therefore
\[
 Z^2 W < Z^3-g_{21}^3=d^3(a_2^3-a_1^3)
 \le 3d^3a_2^2\delta <27G^3V^4\delta .
\]
A certificate \(27G^3V^4\delta\le CZW\) would give \(Z<C\). The formula applies to columns by transposition. An absolute \(C\) and a proof that every grid has a qualifying line are open. [Terminal step and cutoff](../lean/WholeSquarePolarGapCover.lean)

## An unconditional saving from the two axes

On the marked row's axis take the gcd of the two translated row denominators \(w_0,w_1\) and retain its full factors at \(p=3\) and \(p\equiv2\pmod3\). Call the result \(D\). Define \(E\) on the marked column's axis in the same way. These are parts of the two actual scales. Write the complementary rectangle of roots as \(\left(\begin{smallmatrix}a&b\\ c&f\end{smallmatrix}\right)\) in increasing index order. Then
\[
        (DE)^3 \mid 3(b+c-a-f), \qquad 0<(DE)^3<3Z .
\]
The two divisibility conditions combine because the line scales are coprime. The real mixed difference is positive and less than \(Z\). Choosing an outer row and an outer column retains the center among the four roots. This estimate holds on every full grid and uses no Faltings input. Further work must account for primes present in only one translated denominator and for the split factors, particularly where the root-of-unity choices on the two sides disagree. [Mixed difference, prime powers and remaining factors](WholeSquareSexticCrossOverlap.md) · [Lean kernel](../evidence/WholeSquareSexticCrossOverlap.kernel.log)

## Six denominator gcds in every transversal

For row \(i\), let \(o_i\) be the gcd of the reduced denominators in the two other rows after dividing by the full content of row \(i\). Define \(o'_j\) in the same way for column \(j\). Set \(P=\prod_i o_i\prod_j o'_j\), including powers of all primes. Let \(d_i,e_j\) be the full row and column contents. The residual cell factor \(c_{ij}=g_{ij}/(d_i e_j)\) is a positive integer. For every permutation \(\sigma\), the same \(P\) occurs in the exact identity

\[
 A_\sigma=\frac{\prod_i g_{i,\sigma(i)}}{G_0^2}
          =P\prod_i c_{i,\sigma(i)},
\]

where \(G_0\) is the gcd of the eighteen products of pairs in different rows and columns. To see the connection with denominators, write \(r_j\) for the gcd of the six roots outside row \(j\). For the two indices \(j,k\) other than \(i\), the exact row scale is \(d_i=r_jr_k o_i\). The corresponding column formula and the transversal factorization by strip contents give the identity. [Four kernel-checked declarations](../lean/WholeSquareTransversalWidths.lean) · [Verification](../evidence/WholeSquareTransversalWidths.kernel.log)

In particular \(P\mid k\) for \(k=A_{\rm id}\). For every prescribed matching \(\sigma\), the product of its three factors \(o_i o'_{\sigma(i)}\) equals \(P\). At one of its crossings, \((o_i o'_{\sigma(i)})^3\le k\). The same crossing works for every prime. Thus bounded \(k\) bounds all six gcds and all three residual diagonal cells, even when the choices of cubic roots of unity differ at split primes. The strip scales and the six off-diagonal residual cells still require bounds. Another inequality that needs the same crossing must retain that choice. [Matching bound](../lean/WholeSquareTransversalWidths.lean)

On that same crossing, define \(S=(d_i/o_i)(e_j/o'_j)\), the product of the two remaining strip scales, and \(K_h,K_v\) as the outer cube gaps after dividing each line by its own content. The mixed-rectangle estimate applies to every crossing, so it remains valid at the one selected by the full denominators. Lean proves there simultaneously
\[
  (DE)^3\mid3\delta,\qquad \min(D,E)^6<3Z,\qquad
  Z^4 < k K_hK_v S^3.
\]
The last inequality substitutes the complete overlap product into the height estimate. Thus the comparison still needed for a numeric cutoff on this crossing is \(k K_hK_v S^3\le C Z^3\), which would imply \(Z<C\). The sixth-power estimate alone permits \(D=E=1\) at every height. [Precise joint theorem](../lean/WholeSquareSelectedCrossing.lean) · [Kernel](../evidence/WholeSquareSelectedCrossing.kernel.log)

## The ninth cube in the remaining step

In the written control construction the two outer rows have the same pair of cube gaps. The middle row has the same gap ratio and a different first gap, even with arbitrarily large polar coordinates on all six lines. For synchronized outer rows and a common gap ratio, Lean proves that equality of the middle cube with its value imposed by additivity is equivalent to additivity of the whole grid. This singles out a condition one can impose on the two allowable genus-two points together when bounding \(G\). A uniform bound obtained this way remains open. [Control family](WholeSquarePolarMiddle.md) · [Formal center condition](../evidence/WholeSquarePolarMiddle.kernel.log)

## Cancellation in the projective transversal coordinates

Put \(J_\sigma=\prod_i c_{i,\sigma(i)}\). Every transversal \(T_\sigma\) contains each full row and column content exactly once. Dividing the six positive products by their common gcd therefore gives
\[
  \frac{T_\sigma}{\gcd_\tau T_\tau}
  =\frac{J_\sigma}{\gcd_\tau J_\tau}.
\]
All six shared denominator gcds cancel from this vector, along with the strip scales. For every fixed \(B\), only finitely many primitive grids admit a nonidentity \(\sigma\) with the displayed coordinate at most \(B\). Bounding \(J_\sigma\) itself also suffices. The two geometric inputs are Faltings's theorems for the genus-four rectangle curves and for integral points on the complement of an ample divisor in an abelian surface. Lean checks the reduction with both inputs stated as hypotheses. This finiteness is ineffective. A uniform bound on one of the five coordinates for every grid remains open, as does finiteness assuming only the identity coordinate is bounded. [Projective finiteness and geometric inputs](WholeSquareProjectiveTransversalFiniteness.md) · [Exact cancellation and bounded-cell corollary](../lean/WholeSquareProjectiveCellFactors.lean) · [Kernel](../evidence/WholeSquareProjectiveCellFactors.kernel.log)

## Small fourth-power cofactors in the nine rectangles

Each of the nine rectangles omits one row and one column. Let \(u/v<1\) be the reduced ratio of the smaller to the larger product of its two opposite roots. Write \(v^3-u^3=c z^4\) with \(c\) fourth-power-free. For every fixed \(B\), only finitely many primitive grids have **two distinct rectangles** with \(c\le B\). Thus at least eight of the nine have \(c>B\) outside that finite exceptional set. Equivalently, the second smallest cofactor tends to infinity along any sequence of primitive grids whose heights tend to infinity. The exceptional set depends on \(B\); its height is ineffective here. [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean) · [Kernel](../evidence/WholeSquareTwoRectangleLines.kernel.log)

For fixed \(c\), Darmon–Granville gives finitely many reduced pairs from \(v^3-u^3=c z^4\). For each resulting ratio, Faltings gives finitely many normalized shapes on the genus-four rectangle curve. If two rectangles omit different columns, choose a row and a column belonging to both. Normalize by their common entry on that row. The two rectangles together supply all three entries on the row, each from a finite menu of edge ratios. A fixed normalized row admits finitely many completions by genus-two shift finiteness. If the rectangles omit the same column, transpose the grid and use their different omitted rows. The declarations `finite_two_distinct` and `at_most_one` expose these finiteness inputs as hypotheses. [Finite edge menu](../lean/WholeSquarePairedRectangleMenus.lean) · [Kernel](../evidence/WholeSquarePairedRectangleMenus.kernel.log) · [Shift reduction to smooth sextics](../lean/WholeSquareShiftFinitenessBridge.lean) · [Darmon–Granville, Theorem 2](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/paper.pdf) · [Faltings](https://doi.org/10.1007/BF01388432)

For two rectangles with both omitted indices different, the same pivot determines a complete row and a complete column. Additivity determines every remaining cube, and primitivity fixes the physical scale. This version only needs Darmon–Granville and genus-four finiteness. With these two inputs, `concentration` shows that outside a finite set all qualifying rectangles omit one common row or all omit one common column. [Incidence proof](../lean/WholeSquarePairedRectangleMenus.lean) · [Kernel](../evidence/WholeSquarePairedRectangleMenus.kernel.log)

There is an arithmetic alternative when only one corner shape has been fixed. In the inversion chart with corner \(s(a,b;c,d)\), opposite cell \(e\), exterior pairs \((X,Y),(U,V)\), set \(h=\gcd(s,X,Y)\), \(j=\gcd(s,U,V)\), \(N=es/(hj)\). Let \(L\) be a positive common multiple of \(a,b,c,d\) and \(K\) the crossed transversal divided by the common gcd of all six. Lean proves
\[
 Nbc\mid KLq_xq_u,\qquad q_x^3\mid b^3-a^3,\qquad q_u^3\mid c^3-a^3.
\]
Every prime of the integral section \(N^3\) outside \(L(b^3-a^3)(c^3-a^3)\) therefore divides \(K\). Fix a finite prime set \(S\) and a bound \(B\). Only finitely many primitive grids admit a nonidentity transversal with \(K\) supported on \(S\) and an inversion whose rectangle has \(c\le B\) in the fourth-power decomposition above. Indeed its ratios give finitely many shapes, and on each shape \(N^3\) is a unit outside one fixed finite set. The additional geometric input is the fixed-ring integral-points theorem on the complement of an ample divisor in an abelian surface. This allows unrestricted exponents in \(K\). A proof that every full grid supplies any two distinct rectangles with a uniform cofactor bound, or one qualifying inversion with uniform prime support on its transversal, remains open. [Divisibility and fixed-corner support](../lean/WholeSquareProjectiveSectionSupport.lean) · [Kernel](../evidence/WholeSquareProjectiveSectionSupport.kernel.log) · [Fixed-ring theorem](../lean/WholeSquareProjectiveSupportFiniteness.lean) · [Combined criterion](../lean/WholeSquarePairedRectangleMenus.lean)
