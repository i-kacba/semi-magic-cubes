# Geometry and height of the common Heron boundary

Use the **original** semi-magic table \(m_{ij}=x_{ij}^3\), with common sum \(S\). Let \(X\) be the projective root fourfold, \(D=(J=0)\) its common Heron divisor, and \(H_S=(S=0)\). The value space is \(\mathbb P^4\) with coordinates \((S,a,b,c,d)\), where the northwest block is \((a,b;c,d)\). Cubing is finite and is étale on the nonzero-cell torus in characteristic zero. All geometric statements below are in characteristic zero. The chamber estimates use primitive positive integral roots and \(Z=\max x_{ij}\). [Original order and common Heron identity](WholeSquareUnitaryCubes.md) · [Root fourfold](WholeSquarePhysicalDivisors.md#class-group-and-adjunction)

## The dense boundary is an ample divisor in four Fermat factors

With \(S\ne0\) and all cells nonzero, write \(A_j=x_{ij}x_{kj}\) for a pair of rows. The Fermat ratio construction applied to that pair gives \(\eta_{ik,j}\), \(j=0,1,2\), with
\[
\eta_{ik,2}=1,\qquad \sum_j\eta_{ik,j}^3=0,\qquad
\eta_{ik,j}^{\,2}=A_j/A_2 .
\]
For example \(p=(1+(A_0/A_2)^3-(A_1/A_2)^3)/2\) gives \(\eta_{ik,0}=-p/(A_0/A_2)\) and \(\eta_{ik,1}=-(1-p)/(A_1/A_2)\). These are rational functions on the boundary. Their cubes are the unique signed square roots of the normalized value products with last term one and sum zero. Uniqueness follows because two choices of sign with the same last term and the same sum would force a term to be zero.

The signs for the three pairs are compatible. Over algebraically closed constants, take square roots of the entries of two rows of \(m/S\) that make the rows orthogonal, using their signed product relation. Their squared norms are one. Complete by the cross product. The Lagrange identity gives squared column norms one, and hence the third row has exactly the required entry squares. Divide each orthogonal row by its last entry and apply the sign uniqueness just proved. Write the three Fermat triples in pair order \(01,02,12\) as \((p_j),(q_j),(r_j)\), all with last coordinate one. The orthogonal ratios squared and the original pair products then give
\[
\frac{x_{0j}}{x_{02}}=\frac{p_jq_j}{r_j},\qquad
\frac{x_{1j}}{x_{12}}=\frac{p_jr_j}{q_j},\qquad
\frac{x_{2j}}{x_{22}}=\frac{q_jr_j}{p_j}.
\]
In detail the pair products give equality of squares on each displayed ratio. Compatibility with the normalized orthogonal lift gives equality of cubes, so the ratios themselves agree. This argument proves the rational reconstruction even though the orthogonal matrix was chosen over the algebraic closure. [Original unitarity criterion](https://arxiv.org/abs/0909.0116) · [Orthogonal completion and sign arithmetic](../lean/WholeSquareHeronBoundary.lean)

Put \(P=p_0^3,\ Q=q_0^3,\ R=r_0^3\). For the first row the sum of its cubes after dividing by \(x_{02}^3\) is
\[
 L_0=1+\frac{PQ}{R}-\frac{(P+1)(Q+1)}{R+1}
     =\frac{(R-P)(R-Q)}{R(R+1)} .
\]
The other levels \(L_1,L_2\) are the same expression with the denominator variable \(Q,P\), respectively. They are nonzero since \(S\ne0\); thus \(P,Q,R\) are distinct. As \(R(R+1)=-(r_0r_1)^3\), the actual two row scales recover a fourth Fermat point
\[
 U=-\frac{x_{12}}{x_{02}}\frac{r_0r_1}{q_0q_1},\qquad
 V=\frac{x_{22}}{x_{02}}\frac{r_0r_1}{p_0p_1},\qquad
 U^3=\frac{R-P}{Q-P},\qquad V^3=\frac{R-Q}{Q-P}.
\]
In particular \(U^3-V^3=1\). These equations recover the two projective row scales in the other direction. To check sufficiency, from three Fermat triples form the row cube ratios by the displayed formulas. Square roots of each column of these cube ratios can be chosen to realize exactly the three specified pair products \(p_j^3,q_j^3,r_j^3\): for the first row take a square root of \(p_j^3q_j^3/r_j^3\) and divide the two specified products by it to get the other two. Thus the original rows have scalar products zero. Their squared norms are \(L_i\). Normalizing the rows by square roots of \(L_i\) gives column squared norms one. The fourth Fermat triple gives the two actual cube ratios of row scales needed to realize this value table, not just its orthogonal lift. This proves an isomorphism of the indicated dense charts. [Level factors, scale recovery and fourth cubic](../lean/WholeSquareHeronBoundary.lean)

The value quartic itself has the rational coordinates \(P,Q,R\): the signed square-root ratios are rational functions of the cube values on that quartic, and the inverse value table uses just the three levels and the corresponding row ratios cubed. Each of the three Fermat factors has cube-coordinate degree nine. The fourth projection supplies the remaining factor nine, giving total geometric degree \(9^4=3^8\) over the value boundary, consistent with the complete projective root cover.

The resulting boundary is birational over \(\mathbb Q\) to the closure of
\[
 R-P=(Q-P)U^3
\]
in \(F^4\), where \(F\) is the projective Fermat cubic and the fourth chart uses \(U^3-V^3=1\). This is geometrically integral. Over the function field of \(F^3\), the two displayed radicands have private simple zeros along generic components of \(R=P\) and \(R=Q\), with \(Q-P\ne0\). Those zeros are simple since the first cube coordinates are étale at a general point of each equality. This gives geometric Kummer degree nine. In \((\mathbb P^1)^4\) the relation in the cube coordinates is a divisor of type \((1,1,1,1)\). Homogenizing gives its irreducible closure, because no coordinate denominator divides the equation. Pulling back by the four finite cube-coordinate maps gives a Cartier divisor. Each component must dominate the base relation by dimension and finiteness. The function field calculation gives just one component, with multiplicity one by generic étaleness. The divisor in \(F^4\) is ample. Its stabilizer lies in the finite kernel of its polarization, and the Kawamata–Ueno theorem gives general type on its smooth model. This uses the abelian image and applies even when the original boundary is nonnormal. [Kummer theory](https://stacks.math.columbia.edu/tag/09I6) · [Kawamata, characterization of abelian varieties](https://www.numdam.org/item/CM_1981__43_2_253_0/) · [Birational comparison for subvarieties of abelian varieties, §5](https://arxiv.org/html/2002.11981)

There are no other geometric threefold components of \(D\). The quartic is irreducible in the value space: as a polynomial in \(d\) it has leading coefficient \(-(S-a)^2\) and discriminant \(16Sabc(S-a-b)(S-a-c)\). The six pairwise distinct linear factors make this a nonsquare even over algebraically closed constants. The polynomial is primitive since the constant term is \(-[ac-(S-a-b)(S-c)]^2\) and is not divisible by \(S-a\). In particular it is generically reduced. Its restriction to \(S=0\), and to any one zero-cell hyperplane, is a nonzero negative square. Those intersections have dimension two downstairs and upstairs by finiteness. All components of the Cartier divisor in the root model must therefore meet the dense chart. Étaleness there gives the reduced multiplicity one. [Quartic discriminant and restrictions](../lean/WholeSquareHeronBoundary.lean)

## Smaller strata and all rational boundary points

On \(S=0\), put \(\Delta=ad-bc\). The identity \(J=-\Delta^2\) there shows that the value tables of \(D\cap H_S\) have rank one. On the nonzero-cell torus fix \(x_{22}=1\). Every such root table is the product of its last column and row, with independent cube-root-of-unity factors on the four remaining cells. The row and column factors each have cube sum zero. This gives \(3^4=81\) geometric components of the torus stratum, each an open of \(F\times F\). The formula also classifies its rational points at zeros. A rank-one rational value table factors using any nonzero cube pivot; the two factor vectors are rational cubes up to the pivot scale. Fermat at exponent three forces a zero in each factor's zero-sum triple. In a nonzero factor the other two entries are opposite. Thus the projective rational points with \(S=0\) are precisely the nine signed checkerboard squares, supported on one pair of rows and one pair of columns. [Zero-sum Fermat product](WholeSquareValueDeterminant.md#literature-comparators) · [Restriction formula](../lean/WholeSquareHeronBoundary.lean)

On \(S\ne0\) with \(m_{00}=0\), cyclic permutations of rows and columns account for any other zero position. Normalizing the values by \(S\) gives exactly
\[
\begin{pmatrix}
0&u&1-u\\
1-t&(1-u)t&ut\\
t&(1-u)(1-t)&u(1-t)
\end{pmatrix}.
\]
Indeed \(J=0\) at this zero forces equality of the other two pair products. This gives \(d/S=(1-u)t\) for \(u=b/S,\ t=1-c/S\). On the single-zero stratum, \(s=x_{01}x_{20}/x_{12}\) is a cube root of \(S\). Dividing all roots by \(s\) gives Fermat triples for \(u,1-u\) and \(t,1-t\). The top row and first column fix these roots, and \(x_{12}/s\) is their specified product by the choice of \(s\). The other three product cells have independent phases. Thus the single-zero stratum has \(3^3=27\) geometric components for each zero position, each birational to \(F\times F\). At a generic point of this stratum the equation of \(D\) in the root model is \(w^2=u_0x_{00}^3\) for a unit \(u_0\): take \(w\) the trace term and use \(J=4abcd-w^2\). The two variables are local coordinates because the coefficient of \(d\) in \(w\) is \(S-a\). The normalization has contact orders two and three in \(x_{00},w\).

For rational roots the same zero chart forces **both** \(u\) and \(t\) to be endpoints, even if additional zeros are already present. If \(t\ne0\), divide the cubed entries \(ut,(1-u)t\) by \(t\); if \(t=0\), use the analogous unscaled pair in the last row. Exponent-three Fermat gives \(u\in\{0,1\}\). Using \(u\) or \(1-u\) in the same way gives \(t\in\{0,1\}\). The result is a projective permutation matrix, giving six distinct rational points with \(S\ne0\). These and the nine signed checkerboards exhaust \(D(\mathbb Q)\). [Zero-cell equation and all endpoint implications in Lean](../lean/WholeSquareHeronBoundary.lean)

## Poles and cancellation after primitive normalization

Write \(j=J/S^4\) as a rational function on \(X\). The two sections have root degrees twelve and three, so the divisor on the normal projective model is \(D-4H_S\). In particular the pole order is four at the generic point of \(H_S\). The value section \(S=0\) meets the root torus, where the covering is étale. Its pullback is reduced generically and it has no component in a coordinate zero hyperplane, since their intersections in value space have codimension two. This explains the divisor statement without requiring a global choice of a cube root of \(S\).

The intersection at infinity is tangent. For \(B=a+b+c+d\),
\[
 J=-\Delta^2+S\,\big(2(ad+bc)(B-S)-S(B-S)^2\big).
\]
At \(\Delta=S=0\) on the nonzero-cell torus the parenthesis is the unit \(4ad B\), since \(a B=(a+b)(a+c)\). There \(S,\Delta\) are independent parameters in the value chart and in the étale root chart. Thus \(D\) is smooth with order-two contact along \(H_S\). The blowup of \((S,\Delta)\) gives \(v(J)=v(S)=1\) and pole order three. In the chart \(S=\Delta t\), the strict zero, pole and exceptional divisors meet at \((t,\Delta)=0\). Blowing up that locus gives \(v(S)=2,\ v(J)=2\), hence pole order six on the second exceptional divisor. These are geometric orders on the torus of the intersection. The zero-entry strata can have nonunit coefficients. [Local unit and tangent expansion](../lean/WholeSquareHeronBoundary.lean)

For a primitive integral positive root table let \(g=\gcd(|J|,S^4)\). Then the reduced denominator of \(j\) is \(S^4/g\), and its height is \(\max(|J|,S^4)/g\). Positivity bounds each entry by \(S\), so the two nonnegative terms in the Heron difference are each at most \(4S^4\). It follows that \(Z^{12}\le gH(j)\le324Z^{12}\). To use this reading to bound \(Z\), one would need a strict saving in the combined upper budget for \(g\) and \(H(j)\). If \(p\ne2\) and all entries are \(p\)-units, a prime with \(v_p(S)>0\) and \(\Delta\) a unit does not cancel the pole. If \(\Delta\) also vanishes modulo \(p\), the displayed parenthesis is a \(p\)-unit by the same calculation with \(a+b,a+c\). For \(v_p(S)\ne 2v_p(\Delta)\),
\[
 v_p(J)=\min(v_p(S),2v_p(\Delta)),\qquad
 v_p(S^4/g)\ge3v_p(S).
\]
When the two valuations agree, no analogous bound follows from geometry. For an explicit local control at five, set \(a=b=c=1,\ d=1+z\) and take \(z\in5\mathbb Z_5\) nonzero. Near \(S=z=0\) all nine value entries are units with cube roots over \(\mathbb Q_5\), since the cube map on \(\mathbb F_5^\times\) is bijective and its derivative is a unit. The derivative of \(J\) in \(S\) at that centre is \(16\). Hensel's lemma gives \(S_0(z)\) of valuation \(2v_5(z)\) with \(J(S_0(z),z)=0\). Replacing it by \(S_0(z)+5^L\), \(L\ge8v_5(z)\), leaves \(v_5(S)=2v_5(z)\) and gives \(v_5(J)=L\). This cancels the entire local pole even with unit roots. Small further perturbations can separate all entries and preserve these finite valuations. Thus the tangent cancellation, zero-entry reductions, and the prime two require global arithmetic if the reduced denominator is to control the integer scale. [Tangent control and pole arithmetic in Lean](../lean/WholeSquareHeronBoundary.lean)

## Repulsion and the precise height gap

The boundary maps to \(F^4\) are genuinely nonconstant. None of their nonconstant coordinates can extend to a rational map from the whole fourfold to \(F\): the smooth projective resolution of \(X\) has \(H^1(\mathcal O)=0\), and a rational map from a smooth variety to an abelian variety extends and factors through the Albanese. Mordell–Weil or Mordell–Lang for these Fermat factors therefore governs the boundary itself. It gives no corresponding height bound on the two open sign chambers. [Irregularity and absence of ambient maps](translated_pencil_review.md#irregularity-and-invariant-maps-theorem-1) · [Extension to abelian varieties](https://www.jmilne.org/math/CourseNotes/AV.pdf)

There is an exact measure of the defect in the Fermat map. For one pair's three root products \(A,B,C\), set \(T_0=A^3+C^3-B^3,\ T_1=B^3+C^3-A^3\). Then
\[
(B T_0)^3+(A T_1)^3-(2ABC^2)^3
=-J(B^3T_0+A^3T_1).
\]
On a real compact set of normalized values away from coordinate zeros, the affine residual of this Fermat equation is \(O(|j|)\). Near a compact piece of the nonzero boundary the comparison is two-sided: on \(J=0\) the displayed coefficient is \(2C^6p(1-p)\), with \(p=T_0/(2C^3)\) and neither \(p\) nor \(1-p\) vanishing. The three homogeneous approximating coordinates have root degree eight. The coefficient on the right is nonzero for rational \(A,B,C\ne0\) anywhere in the chart. Its vanishing would force both \(T_i\ne0\), since \(T_0+T_1=2C^3\), and would then give an exact nonzero Fermat triple. For integral roots the nonzero residual is an integer, and using it with this coefficient of root degree twelve gives a weaker lower bound than \(|J|\ge1\). Since \(Z^3\le S\le3Z^3\), the latter gives \(|j|\ge(81Z^{12})^{-1}\) on both chambers. Any uniform positive lower bound on \(|j|\) would still need an **upper** saving for \(|J|\). For example \(|j|\ge\epsilon>0\) and \(|J|\le C Z^{12-\eta}\) together give \(Z^\eta\le C/\epsilon\). A different route would be a uniform upper proximity estimate \(|j|\le C Z^{-12-\eta}\), which would give \(Z^\eta\le81C\) directly. Both upper estimates remain open. [Exact residual and primitive bounds](../lean/WholeSquareHeronBoundary.lean)

Both signs reach the same positive distinct smooth real boundary. An explicit boundary control is the entrywise square of the integral orthogonal frame with rows \((-111,-4,48),(36,-87,76),(32,84,81)\), rescaled by \(121\) to obtain the orthogonal matrix. The squared table has common sum \(14641\), positive distinct entries, and \(J=0\). The discriminant in \(d\) is nonzero there, so varying \(d\) in the value chart gives both signs arbitrarily close. This also supplies a precise finite-place limitation. In the chart \(a=1\), at each of any fixed finite list of primes choose the four rational value parameters close to the all-ones value table, so all entries are in a unit cube neighbourhood. Use a large common denominator prime to the selected primes. The Chinese remainder theorem prescribes a residue class for each numerator, and the real interval for each numerator grows with the denominator until it contains a representative. This realizes the local conditions and arbitrarily small prescribed real neighbourhoods on either side of the displayed boundary. The rational value heights can tend to infinity, by removing any finite height ball. The resulting grids lift over the reals and each selected local field. Their full rational cube lift is outside this argument. Keeping the real neighbourhood fixed in either open sign chamber instead also permits unbounded rational value height and a positive lower bound on \(|j|\). These comparisons isolate the missing arithmetic beyond any fixed list of local tests and the geometry of \(D\). [Exact real boundary in Lean](../lean/WholeSquareHeronBoundary.lean)

Lean verifies the orthogonal completion identity, the level and fourth Fermat equations, the quartic and tangent identities, the zero-cell chart and its rational endpoint test, the homogeneous Fermat residual, the primitive lower estimate, the pole arithmetic and the exact boundary control. Irreducibility and reconstruction on function fields, the stratum counts, ampleness and birational general type, extension of maps, divisor valuations and local or real approximation use the written geometric or arithmetic inputs. [Lean](../lean/WholeSquareHeronBoundary.lean) · [Pinned axiom audit](../evidence/WholeSquareHeronBoundary.kernel.log)
