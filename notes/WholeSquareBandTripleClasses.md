# Three band marks, their common shift, and tripling

Take \(h>0\), and let \(E_h\) be the projective cubic \(x^3-y^3=h\) with flex origin \([1:1:0]\). A band at third-line offset \(s\) has three marks \(P_j=(x_j,y_j)\) with \(z_j^3=y_j^3+s\). A second band obtained from a common elliptic operation has marks \(Q_j=\epsilon P_j+T\), \(\epsilon\in\{1,-1\}\), with the same third-root equation on all \(Q_j\). The parameters are nondegenerate when \(hs(s-h)\ne0\).

The index contains the generic affine-lift classification, the height reduction from two difference labels, and isogeny congruences for marked score triples on a transversal tie. The phase data on partial grids includes both dependent and independent axial marks. The results here concern the full simultaneous lift of one band before and after a moving elliptic offset, and the centering operation on the three marks. [Affine lift classification](WholeSquareBandAffineLifts.md) · [Line-difference heights](WholeSquareLineDifference.md) · [Tie congruence](WholeSquareTieDemjanenko.md) · [Partial-grid ranks](axial_marked_rank.md)

## What common translation preserves

Write \(V=E_h(\mathbb Q)/3E_h(\mathbb Q)\) and use bars for its classes. Then
\[
 \overline{Q_i-Q_j}=\epsilon\overline{P_i-P_j},\qquad
 \overline{Q_0+Q_1+Q_2}=\epsilon\overline{P_0+P_1+P_2}.
\]
A combination with coefficient sum zero in \(\mathbb F_3\) is independent of the translation class. This includes the sum with coefficients \((1,1,1)\). There is an exact center in the rational group if and only if \(P_0+P_1+P_2\) is a triple. Thus independent labels rule out exact centering already in the group. If the two difference labels are independent, their span \(D\) has dimension two. The shifted labels span the same space as \(D\) and \(\epsilon\bar P_0+\bar T\). Their rank drops from three to two exactly when \(\bar T\in-\epsilon\bar P_0+D\). This classifies possible rank drops in the quotient. Physical realizability of a shift in that affine coset still requires all three cubical lifts. [Lean group identities](../lean/WholeSquareBandTripleClasses.lean)

Even when the sum is a triple, exact centering leaves the physical locus. On the positive arc \(x>y>0\), any secant through two different points has slope \(0<m<1\) when written as \(x=my+b\). Factor the differences of cubes between the two points to obtain
\[
 m\bigl(x_1^2+x_1x_2+x_2^2\bigr)=y_1^2+y_1y_2+y_2^2.
\]
For three distinct intersections on that arc, the cubic \((my+b)^3-y^3-h\) has three distinct positive roots \(u,v,w\). Comparing the linear coefficient gives
\[
 3mb^2=(m^3-1)(uv+uw+vw),
\]
which has opposite signs on the two sides. Vertical lines have at most one point of the positive arc. With the flex origin, a zero sum of three distinct points is equivalent to collinearity. No positive band therefore has group sum zero. This applies to centered outputs of either sign and needs no condition on their third roots. [Secant obstruction in Lean](../lean/WholeSquareBandTripleClasses.lean)

## The exact simultaneous lift has no generic relation

Fix \(h,s\) and work on \(E_h^4\) with coordinates \(P_0,P_1,P_2,T\). Let \(f(P)=y(P)^3+s\). The six cubical lift equations adjoin cube roots of
\[
 f(P_i),\quad f(\epsilon P_i+T)\qquad (i=0,1,2).
\]
Over the algebraic closure, each of the six functions has simple zero divisors from the nine points over \(y^3=-s\). The four projections and the three maps \((P_i,T)\mapsto\epsilon P_i+T\) in use are smooth homomorphisms with connected fibres. For the six argument maps in the display, the kernels are distinct. Their fibres cannot share a divisor component. All poles have orders divisible by three. Thus one may pick a private simple divisor for each function, where all other functions are units. The resulting order matrix is the identity modulo three. Every nontrivial character of the degree-\(3^6\) Kummer cover ramifies at some private divisor. Its function field has no nontrivial unramified intermediate extension. [Order-matrix lemma in Lean](../lean/WholeSquareBandTripleClasses.lean)

The multiplication-by-three cover of \(E_h^4\) is étale. Its pullback to the simultaneous lift is geometrically connected since any intersection of the two function fields would be unramified. In particular \(P_0,P_1,P_2,T\) have independent classes modulo triples over the function field of the simultaneous lift, even after extending the constant field to an algebraic closure. Every nonzero linear combination has a connected degree-nine division cover, because the corresponding coefficient map of the geometric group \(E_h[3]^4\) onto \(E_h[3]\) is surjective. Thus the six classes \([P_i],[Q_i]\) have exactly the relations dictated by \(Q_i=\epsilon P_i+T\), and neither triple separately has a generic dependence. This rules out a rational formula witnessing a further tripling relation on the incidence variety. It leaves open a relation that holds only at physical rational points.

On a fixed band without the second lift, one can also see the obstruction by degree on a single varying mark. The genus-ten lift has degree three over \(E_h\) and cannot factor through a map of degree nine. Where the offset is a fixed nonidentity rational operation, the genus-55 double lift has degree nine. Factoring through tripling would give a degree-one map from genus 55 to genus one. [Degree implication in Lean](../lean/WholeSquareBandTripleClasses.lean) · [Genus and ramification](WholeSquareBandAffineLifts.md)

## A full algebraic control with independent classes

Use the fixed rational data \(h=3367\), \(s=721\). The positive points \(A=(15,2)\) and \(B=(16,9)\) lie on \(E_h\), and both have positive third values at this same shift. Take a small real neighbourhood of \(T_0=B-A\) and three disjoint small intervals of \(y(P_i)^3\) near \(2^3\). All nine roots before and after translation can be taken real and positive. The intervals can be chosen to keep the nine values distinct in each grid. Indeed the three row values at \(A\) and at \(B\) are separately distinct, and on the real affine cubic a value of \(y^3\) determines the two real roots uniquely. Translation is injective. The two grids differ because their starts lie near different values. [Exact rational seed in Lean](../lean/WholeSquareBandTripleClasses.lean)

Project the simultaneous lift to four independent coordinates \(y(P_i)^3,y(T)^3\). This is generically finite, of degree \(9^4 3^6\). The local real branch around the specified data provides a real lift on an open product in these coordinates. For the fourth coordinate, \(T_0\) is a nonidentity rational point and both affine roots are nonzero by Fermat, so \(y(T)^3\) is a local coordinate there. Apply Hilbert irreducibility with weak approximation to this map and to the finitely many composite maps with the degree-nine division covers for nonzero coefficient vectors. Choose four rational values in that open product such that all the fibres are fields of the generic degrees. The field of the grid embeds in \(\mathbb R\) via the chosen positive real lift. Over that single real field, each division cover still has degree nine and supplies no rational division point. Both grids have all nine roots in the field with the same fixed \(h,s\), and \(P_0,P_1,P_2,T\) are independent modulo three there. This uses the classical Hilbert theorem. It supplies full algebraic grids in real number fields of bounded degree with exact common offset, while the corresponding all-rational case remains open. [Hilbert irreducibility with weak approximation, Serre, *Topics in Galois Theory*, §3](https://www.numdam.org/item/AST_1992__205__1_0/)

## The height budget and its concrete limit

For the Néron–Tate height \(q\), put \(S=P_0+P_1+P_2\). The symmetric pairing identity is
\[
 3\sum_i q(P_i+T)=\sum_{i<j}q(P_i-P_j)+q(S+3T).
\]
Changing the common offset affects only the last term. Even an unrestricted real center can save at most \(q(S)/3\) from the sum of input heights. For a strict contraction by a uniform factor below one, one must bound \(q(S)\) from below relative to that sum. Linear independence alone supplies no such inequality.

For \(A=3n+1\), take the Euclidean lattice vectors
\[
 (A,0,0),\qquad(0,A,0),\qquad(-A,-A,1).
\]
Their three residues are independent in \(\mathbb F_3^3\). The total is \((0,0,1)\), the sum of squared lengths is \(4A^2+1\), and the maximal possible saving is \(1/3\). For every \(\rho<1\), some \(n\) makes every real shift have energy greater than \(\rho\) times the starting energy. This is a countermodel to a uniform contraction from a common group offset and independent labels alone. The lattice model has no cube equations. [Lean height identity and lattice control](../lean/WholeSquareBandTripleClasses.lean)

The canonical-height failure also has a full algebraic model. First fix \(T=T_0\) at the rational seed above. The two branch sets are disjoint by the fixed-offset result. Applying the same order-matrix and Hilbert argument over \(E_h^3\) gives independent positive input marks \(A_0,A_1,A_2\) in a real number field \(K_0\), with all lifts before and after \(T_0\). Put \(S=A_0+A_1+A_2\); its class in \(E_h(K_0)/3E_h(K_0)\) is nonzero.

Now let \(P_0,P_1\) vary on \(E_h^2\) and set \(P_2=S-P_0-P_1\). The three argument directions have different kernels. In each direction the two branch sets before and after \(T_0\) are disjoint, so the six-function cover remains geometrically integral with no unramified intermediate extension. A coefficient vector whose entries are not all equal still has a connected degree-nine division cover, because its two moving coefficients are the differences from the coefficient of \(P_2\). For equal nonzero coefficients the division cover is constant, with components of degree greater than one over \(K_0\) since \([S]\ne0\). Each component remains integral over the function field by geometric integrality of the six-function cover. Hilbert specialization over \(K_0\) of all these integral covers therefore preserves independence over the resulting grid field. Use the real open near \((A_0,A_1)\) to retain all positivity and distinctness. The fields have bounded degree over \(K_0\). Infinitely many distinct pairs of parameters in \(K_0\) have unbounded height by Northcott, hence the input canonical-height sum is unbounded on this family. The saving from any common shift is bounded by the fixed \(q(S)/3\).

This last construction keeps the two exact cube grids and independent labels over real number fields of bounded degree. It concerns canonical height and does not give a counterexample to a primitive-height estimate on full rational grids. [Fixed-offset branch disjointness](WholeSquareBandAffineLifts.md)

The Lean checks cover the group identities, secant obstruction, order matrix, degree cases and explicit lattice control. The elliptic group-law interpretation, Kummer covering argument and Hilbert specialization are written proofs. [Pinned audit](../evidence/WholeSquareBandTripleClasses.kernel.log)
