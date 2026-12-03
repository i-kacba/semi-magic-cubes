# Boundary constraints on the moving Heron cross

Let \(Y\subset V\) be an irreducible surface in a translate of an abelian fourfold \(M\subset E^9\) that meets the physical locus. The six packet hyperplanes on \(M\) are distinct and have rank three. The projection of \(Y\) to each packet is dominant onto the packet surface \(W\). For any perpendicular pair, denote its centre by \(Q\), its row arms by \(X,U\), and its column arms by \(Y_1,Y_2\). The cross map of the ambient translate is isogenous to a component of one translated relation. Use primitive Eisenstein coefficients and write it as
\[
 [q]Q+[a]X+[a']U+[b]Y_1+[b']Y_2=T.
\]
At least one coefficient in each arm pair is nonzero. The results here force \(T=O\) and restrict the coefficient ratios by the boundary of the actual surface. They use the full six-packet incidence through the column of each nominated pole arm. [Fourfold geometry and cross incidence](WholeSquareHeronFourfoldSurface.md#the-surviving-cross-incidence)

## At most one nonelliptic phase at a pole

Choose \(U\) as pole. On the row packet, each of the three curves \(U=O,\ X=-[\rho]Q\), with \(\rho\in\mu_3\) acting by multiplication by \(\rho\) on \(x\), is in the boundary of \(W\). One obtains them by extending \(w(X)=1/(w(Q)w(U))\) to \(w(U)=1\). Over general \(Q\) the inverse Cayley value is unramified and its three lifts are \(-[\rho]Q\). Equivalently, on the finite nonzero Cayley torus the packet is the finite flat inverse image of the product-one torus, so all three boundary curves belong to the same closure. Since the row image of \(Y\) is all of \(W\), for each \(\rho\) some curve of \(Y\) dominates this branch. Such a curve lies in the translate of the two-dimensional subgroup with slope kernel cut out by \(U=O\) and \(X+[\rho]Q=O\). Denote its direction by \(B_\rho\). The two constraints are independent by rank three of the row.

Suppose a lift \(Z_\rho\) spans \(B_\rho\). Let \(P,P'\) be the two other entries of the column through \(U\). Both vary on \(Z_\rho\). In fact if one is constant, \(w(U)\) specializes to one and \(w(P)w(P')=1/w(U)\) makes the other constant. This uses divisorial orders if a constant is a flex: a zero of one Cayley function requires a pole of the other, so their two specializations are opposite flexes. For a finite nonzero constant Cayley value the other reduces to its reciprocal. Both constant arms would make both their forms vanish on \(B_\rho\), as does the pole form, contradicting rank three of this column. At a general point of \(Z_\rho\) the two arms are now in the finite nonzero-abscissa chart. There \(P'=-[\eta]P\) for a fixed \(\eta\in\mu_3\), because the Cayley map identifies exactly the cubic rotations after taking the inverse. The form of \(P'+[\eta]P\) therefore vanishes on \(B_\rho\).

On the normalization of \(Y\), take a divisorial valuation over this branch and let \(m>0\) be the order of the elliptic logarithm of \(U\) at \(O\). The pole mark has \(w(U)-1\) of order \(3m\). The row identity then gives
\[
 \operatorname{ord}\log(X+[\rho]Q)\ge3m,
\]
because the Cayley map is unramified at its two general nonpole readings. The column identity gives \(\operatorname{ord}\log(P'+[\eta]P)\ge3m\) in the same way. In local elliptic logarithms the forms are linear. Since the last form annihilates \(B_\rho\), it is a linear combination of the forms of \(X+[\rho]Q\) and \(U\). Looking at order \(m\) forces the coefficient of \(U\) to vanish. This proof includes ramification of the row projection at the branch.

It follows that the nonzero form of \(X+[\rho]Q\) belongs to the slope hyperplane of the column through \(U\). The row and this column already share \(U\), and their hyperplanes intersect in dimension two. If a second distinct phase gave a spanning lift, the forms of \(U,X+[\rho]Q,X+[\rho']Q\) would give three independent common forms, by rank three in the row. Therefore at most one phase has any lift spanning \(B_\rho\). For the other two phases all dominating components are elliptic translates. [Cayley logarithm and packet geometry](WholeSquareHeronHabegger.md#cayley-torus-and-quotient-rank) · [Lean transverse coefficient and phase determinant](../lean/WholeSquareHeronCrossBoundary.lean)

## Exact linear conditions from the elliptic branches

On an elliptic lift \(Z_\rho\), the column packet through \(Q\) is an elliptic translate with a moving \(Q\). Its generic point must lie in the packet boundary by the geometric exclusion of elliptic translates on the nonzero-abscissa chart. Since \(Q\) is generically in that chart, the two other slots are either opposite flexes, or one origin paired with the other slot \(-[\sigma]Q\) for some \(\sigma\in\mu_3\). For the origin case this follows by inverting the Cayley value of \(Q\). For the flex case, a zero or pole on the boundary requires the opposite pole or zero in the other slot, as follows from the limiting product relation. Thus for at least two distinct \(\rho\) one has the following alternatives:
\[
\begin{array}{c|c|c}
 (Y_1,Y_2) &\text{coefficient equation}&\text{translation}\\ \hline
 (F,-F)\ \text{or}\ (-F,F) &q-\rho a=0&T=\pm[b-b']F\\
 (-[\sigma]Q,O)&q-\rho a=\sigma b&T=O\\
 (O,-[\sigma]Q)&q-\rho a=\sigma b'&T=O .
\end{array}
\]
Here \(F=(0,4)\). These identities follow by substitution into the relation on the whole moving branch. A nonzero endomorphism of \(E\) cannot be constant along a varying \(Q\). Choose the surviving arm \(X\) with \(a\ne0\), which is possible on at least one of the two row arms. Then the flex coefficient equation can hold for at most one of the phases. One of the two elliptic phases must use the origin pattern, and hence \(T=O\) in the original group equation. These arguments apply with either arm chosen as pole and either side chosen as the row. For any flex pattern that occurs the further condition \([b-b']F=O\) now holds. [Lean flex phase and group translation](../lean/WholeSquareHeronCrossBoundary.lean)

Consequently, for each arm coefficient \(d\), at least two \(\rho\in\mu_3\) satisfy
\[
 q-\rho d\ \in\ \{0\}\ \cup\ \mu_3 e\ \cup\ \mu_3 e',
\]
with \(e,e'\) the two coefficients on the other side. If \(q=0\), the nonzero arm orbits on one side are exactly the negatives of the nonzero orbits on the other. A relation with just one nonzero arm per side would then have primitive unit coefficients and identify two off-axis ordinates, so its support is impossible physically.

## Finite coefficient menu at a nonzero centre

For \(q\ne0\) divide by \(q\). Treat the nonzero \(\mu_3\)-orbits of the arm coefficients on the two sides as vertices of a bipartite graph, with at most two vertices on each side. Each allowed pair \(x\) on one side and \(1-x\) on the other gives an edge between their labelled phase points. If \(x=1\) is allowed, its complement zero gives an anchor at that vertex. A nonzero orbit has at least two allowed phase points. Distinct edges incident with a vertex use distinct phase points, because complementation is injective and repeated orbits on the same side are merged.

In a component with an anchor, all coefficients are determined from 1 by complementations and cubic rotations along a path. A component without an anchor has minimum degree two. It contains a cycle of length two or four, where two parallel edges are counted as a cycle. Along a cycle every intervening rotation is a nonidentity cubic root of unity. A two-edge cycle yields
\[
                   (s-r)x=1-r,\qquad r\ne1 .
\]
In particular its denominator is nonzero. A four-edge cycle yields
\[
        (u-rst)x=1-r+rs-rst,\qquad r,s\ne1 .
\]
The right side cannot vanish. If it did, equality of the sums \(1+rs=r+rst\) of cubic roots of unity would identify the unordered pairs. Since \(r\ne1\), this would give \(rs=r\), contrary to \(s\ne1\). To see the asserted uniqueness of a pair from its sum, the sum is nonzero and the cube of that sum together with the sum of the two cubes fixes the product. Thus both cycle equations determine \(x\) by nonzero denominators. All other coefficients of the component follow by paths of length at most three. This gives a finite explicit menu of allowed coefficient ratios by listing the cubic rotation choices in these displayed equations and the short paths. The original matching conditions must still be checked on that menu. This algebraic filter uses no degree or height search. [Lean cycle and cube-root identities](../lean/WholeSquareHeronCrossBoundary.lean)

## A zero-centre four-unit relation is necessary beside a nonzero centre

The transverse alignment proof gives information on the cross *centred at the pole slot \(U\)*. If one phase at \(U=O\) has a nonelliptic lift then the unique relation of that cross has zero centre coefficient. The two row arm coefficients have ratio in \(\mu_3\), and the two column arm coefficients have ratio in \(\mu_3\), since the aligned forms are \(X+[\rho]Q\) and \(P'+[\eta]P\). The zero-centre menu matches their common orbits up to the minus sign between sides. Primitivity makes all four nonzero coefficients units. This is a homogeneous equality between two sums of phase-adjusted arm points. It is an actual elliptic group relation, with phase adjustments preserving each ordinate. The exception can be matched between neighbouring crosses with its phase. If \(q-\rho a\) misses the coefficient menu when \(U\) is the pole and \(X\) survives, then no elliptic lift can dominate that phase. The primitive relation centred at \(U\) must then have the coefficient of \(Q\) equal to \(\rho\) times the coefficient of \(X\). Thus the permitted omissions at the original cross are controlled by the prescribed arm ratios of its neighbours.

If none of the four neighbouring centres of a cross has such a relation, every pole phase at those neighbouring slots has only elliptic lifts. Hence all three phases qualify for each nonzero arm orbit of the original cross. Let \(S_L,S_R\) be the two nonzero arm-orbit unions. The complement \(x\mapsto q-x\) now bijects \(S_L\setminus\{q\}\) with \(S_R\setminus\{q\}\). Both original sizes are positive multiples of three and both sums are zero. Equality of the reduced sizes shows \(q\) was removed on both sides or on neither. In the latter case summing complements gives \(|S_L|q=0\). In the former, the reduced sums are both \(-q\), and summing complements gives \((|S_L\setminus\{q\}|+2)q=0\). Both force \(q=0\). Thus every nonzero centre has a neighbouring zero-centre four-unit relation of the specified form. Here neighbours are the four other slots of its row and column. [Lean sum of complements](../lean/WholeSquareHeronCrossBoundary.lean)

## Remaining incidence and scope

These constraints apply to all nine crosses of the same four-dimensional translate, including mixed elliptic arm maps. Their relations are homogeneous on \(Y\). If the nine forms span the full annihilator of \(M\), the containing translate is a torsion translate, since it is then a connected component of the common group kernel. The coefficient argument does not require that spanning condition.

The remaining geometric cases are simultaneous zero-centre cross relations with matched opposite arm orbits, or nonzero-centre crosses from the finite ratio menu adjacent to the specified four-unit relation. The simultaneous rank and fibre argument forces a phase-adjusted four-unit arm equality at some cross of every physical surface. After fixing a generic centre the chosen component of the elliptic fibre product must still satisfy the other four Cayley packet equations. [Compulsory arm equality](WholeSquareHeronCrossRank.md) The boundary argument constrains which such component can carry a physical surface, while leaving its existence and the occupation of a low-genus scalar quotient of the terminal parameter curve unresolved. The Lean module checks the coefficient, phase and cycle algebra. The extension to the boundary, elliptic-translate classification and application to the fourfold are written proofs. [Surviving cross geometry](WholeSquareHeronFourfoldSurface.md#the-surviving-cross-incidence) · [Terminal fixed-lift criterion](WholeSquareHeronTerminalOffset.md#restricting-the-scalar-subgroup-by-the-actual-fibres) · [Lean](../lean/WholeSquareHeronCrossBoundary.lean) · [Pinned audit](../evidence/WholeSquareHeronCrossBoundary.kernel.log)
