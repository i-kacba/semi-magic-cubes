# One square class on either transversal tie

Let \(\Delta>0\) be the product of the three vertical and the three horizontal differences of cube values in a sorted primitive grid. If two transversal products of the roots coincide, a finite menu for the **square class** of \(\Delta\) suffices for finiteness of the grids. The result permits all positive root heights, all mixed cube classes, and both possible ties. It strengthens the fixed-square-class argument that also restricted the numerator of one score ratio. It is an ineffective application of Mordell–Lang and Faltings. The formal theorem exposes the geometric inputs described below. [Earlier fixed-square-class criterion](WholeSquareScoreDoubleBranch.md) · [Grid transfer](../lean/WholeSquareTieTorus.lean) · [Geometric inputs and global alternative](../lean/WholeSquareTieTorusCover.lean)

## Three rational points with canonical signs

Use the raw integer transversal products. Label the parity containing the tie \(k,u,u\) and the other parity \(p,q,r\). Write \(I\) for the second elementary symmetric function of \(k^3,u^3,u^3\) minus that of \(p^3,q^3,r^3\). Then \(I=\Delta\) for the tie between the two cycles and \(I=-\Delta\) for the tie between the two adjacent swaps. Dividing every transversal by their common gcd divides \(I\) by a sixth power and preserves its square class. The strict product comparisons ensure that \(k,p,q,r\) are positive and that \(p,q,r\) all differ from \(u\). [Signed physical invariant](../lean/WholeSquareTieTorus.lean) · [Primitive normalization](../lean/WholeSquareMixedCubicTransversals.lean)

For \(s=p,q,r\) put \(h_s=s^3-u^3\). The equal product and equal sum of cubes of the two parity triples give
\[
 s^3 I=(s^3-k^3)h_s^2,\qquad h_p h_q+h_p h_r+h_q h_r=-I .
\]
Choose \(e\in\mathbb Q^\times\) with \(I=D e^2\). Put \(x_s=k/s\), \(y_s=e/h_s\). All three points belong to the same elliptic curve \(E_D:x^3+D y^2=1\), and
\[
 y_p+y_q+y_r+D y_p y_q y_r=0.
\]
Over the splitting field write \(z_s=\sqrt D\,y_s\) and \(t_s=(1+z_s)/(1-z_s)\). Then \(t_p t_q t_r=1\). Each \(x_s>0\) and \(y_s\ne0\). The curve equation gives \(z_s\ne\pm1\), so every denominator in this relation is nonzero. The sign of \(D\) can be negative. [Canonical ordinates and multiplicative identity](../lean/WholeSquareTieTorus.lean)

Equivalently, on both ties normalize the repeated score to one and call the three opposite scores \(p,q,r\) in these units. The remaining score is \(pqr\). Its sum-of-cubes equation is exactly
\[
 \frac{1}{1-p^3}+\frac{1}{1-q^3}+\frac{1}{1-r^3}=1 .
\]
This gives a symmetric test for a candidate score profile before attempting its nine rational roots. [Both directions in Lean](../lean/WholeSquareTieTorusCover.lean)

## The elliptic cosets

Take the Zariski closure of the eligible rational triples in \(E_D^3\). Mordell–Weil and Mordell–Lang express it as a finite union of translates of abelian subvarieties. Each relevant component is defined over \(\mathbb Q\) and contains a rational base point, since its rational points are dense. The multiplicative identity holds on the portion where the three functions are defined. A component with a constant projection provides one fixed ordinate. The following argument addresses a component on which all three projections vary. [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7)

The connected subgroup is \(\mathbb Q\)-isogenous to a power of \(E_D\) by complete reducibility over \(\mathbb Q\). Its three nonconstant projections therefore admit a common \(\mathbb Q\)-defined direction \(E_D\to E_D^3\) on which all three vary. Choose an integer combination of the factors outside the three proper kernels. Rational endomorphisms of \(E_D\) are integers, since its complex multiplication is imaginary quadratic and conjugation fixes only the integers in its endomorphism ring. Starting the direction at any admissible rational point gives three functions \(t([m_i]P+c_i)\) on one elliptic curve, with nonzero integers \(m_i\). Negating a point inverts \(t\) and preserves \(x\).

On \(z^2=1-x^3\) with origin at infinity, let \(A=(0,1)\). It is a flex of order three. The identity \((1-z)(1+z)=x^3\) gives the divisor \(3(-A)-3(A)\) of \(t=(1+z)/(1-z)\). The coordinate \(x\) is a uniformizer at both flexes. At infinity \(t\) has value \(-1\). Normalize the multiplication coefficients to be positive and retain their signs as exponents. A term of largest coefficient \(m\) contributes one full fibre of \([m]\) on each side of the divisor identity. For that fixed coefficient, describe a term as a directed edge between the zero and pole targets on the common \([m]\)-line. They differ by \(2A\) up to sign. If a target is unbalanced among the maximal terms, its entire fibre of \(m^2\) points must be covered by at most two smaller opposite-sign fibres. A fibre of \([n]\), \(0<n<m\), meets it in at most \(\gcd(m,n)^2\le m^2/4\) points. This is impossible. The maximal edges thus balance on their own. A single term cannot balance. A pair of balanced terms would leave a lone nonconstant smaller term, also impossible. All three are maximal and balanced. With three nonloop edges this requires a triangle; its vertices belong to a coset of the three-element subgroup generated by \(A\). The three translated arguments, after permissible negations, are \(P,P+A,P-A\) in some order. Indeed the midpoint specifying each translation is the third point of the same three-element orbit. The argument applies on a direction through the chosen admissible point. [Common-kernel count](../lean/WholeSquareMixedCubicDivisors.lean)

In the Weierstrass coordinates \((X,Y)=(-x,z)\) the curve is \(Y^2=X^3+1\). The chord formulas for the other two arguments give
\[
 x(P+A)=-2(1-z)/x^2,\qquad
 x(P-A)=-2(1+z)/x^2.
\]
Their sum is \(-4/x^2<0\), contradicting positivity of all three rational abscissae. This works over the imaginary splitting field as well, since the sum itself is rational. Consequently every relevant component supplies a constant coordinate. [Flex identities and positive exclusion](../lean/WholeSquareTieTorus.lean)

## The fixed-coordinate curve

Fix one nonzero ordinate \(a\); it satisfies \(1-Da^2\ne0\). For any other ordinate \(b\), write \(c\) for the remaining ordinate and \(x,y,z\) for the corresponding positive abscissae. From \(a+b+c+Dabc=0\) one obtains
\[
 z^3(1+Dab)^2=(xy)^3 .
\]
It follows that \(1+Dab\) is itself a rational cube. The cube root is \((1+Dab)/(xy/z)\). Thus \(b\) lies on the curve
\[
 y^3=1-Db^2,\qquad h^3=1+Dab .
\]
The first equation is a smooth elliptic curve. Its map to the \(b\)-line has three distinct points over \(-1/(Da)\), since \(1-Da^2\ne0\). The second radicand has a simple zero at each, and a single pole of order three at infinity. Its cubic cover is connected and ramifies just at those three points. Riemann–Hurwitz gives \(2g-2=6\) and \(g=4\). Faltings gives finitely many \(b\), hence finitely many abscissae. For the even tie the ratios \(a(g)/x(g),a(g)/y(g)\) give two distinct physical rectangles. For the odd tie use \(b(g)/z(g),c(g)/z(g)\), the reciprocals of two of the three abscissae. The earlier two-rectangle theorem gives finiteness of primitive grids. [Pair cube and finite-coordinate transfer](../lean/WholeSquareTieTorusCover.lean) · [Two rectangles](../lean/WholeSquareTwoRectangleLines.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

## Consequence for all grids

A sufficient global criterion is a uniform bound for the fourth smallest cube-free mixed coefficient off the ties and a uniform bound for the squarefree part of \(\Delta\) on the two ties. The latter already suffices with zero marked mixed classes. For an individual tied grid one can instead use the previous five-mark theorem, or four marks and a finite menu for the **cube** class of \(\Delta\). The choices may vary between grids as long as their menus are shared. The formal implication ends in an absolute bound on one axial gap of each primitive grid. The hypotheses giving these uniform bounds and an effective search limit both remain open. [Global gap criterion](../lean/WholeSquareTieTorusCover.lean) · [Earlier cubic alternatives](../lean/WholeSquareFourMixedInvariant.lean)

On the paired four arms with cube classes \(d,e,d,e\), the cube-class identity also has a direct form. If \(m\) is the central mixed coefficient, the product of the four physical arms equals \(m\Delta\) at any pivot. In the aligned coordinates the two physical central differences multiply to \((R-S)\{b^2/(r a_1a_2 c_1c_2)\}^3\), where \(a_i,c_i\) are the four axial roots. Sorting the axes changes only signs, which are rational cubes, and changing the pivot scale multiplies the labels by cubes. Therefore
\[
 [\Delta]_3[R-S]_3=[d e]_3^2 .
\]
For fixed arm classes, the two proposed cubic menus determine one another. The square-class alternative above requires neither. [Exact arm and centre factors](../lean/WholeSquareTieTorusArms.lean) · [Content of the central class](WholeSquareMixedCubicTieContent.md)

The kernel checks the signed point construction from both physical ties, the multiplicative identity, the flex-coordinate arithmetic, the fixed-fibre cube extraction, and the reductions to grid finiteness and a uniform gap. The directional identity on the abstract group implies a constant projection or exactly two flex translates (`three_translations`). For three marked points on the split complex curve with positive tie abscissae, `constant_projection` eliminates the translated triple, and `projection_cover` feeds the remaining constant coordinate into the fixed-fibre theorem. [Composition in Lean](../lean/WholeSquareTieTorusDirections.lean) · [Kernel](../evidence/WholeSquareTieTorusDirections.kernel.log)

Mordell–Lang, the passage to an integer direction, the geometric pullback of the divisor and Faltings on the fibres remain external inputs. [Group and divisor calculation](WholeSquareTieTorusDivisors.md) · [Group law on the actual curve](WholeSquareTieTorusFlexPoints.md) The declarations \(\texttt{projectionCover}\) and \(\texttt{ordinateFibre}\) locate the two geometric inputs for \(\texttt{finite_locus}\). [Base kernel](../evidence/WholeSquareTieTorus.kernel.log) · [Finiteness kernel](../evidence/WholeSquareTieTorusCover.kernel.log) · [Arm kernel](../evidence/WholeSquareTieTorusArms.kernel.log)

