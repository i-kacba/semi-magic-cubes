# A triple-point loss and two-pencil height data

A pencil whose marked zero fibres are at least four distinct restricted cell lines exists precisely when at least four of those lines meet at its base point. The loss of the ambient \(7/2\) comparison can already occur with only triple points. Even when two four-line pencils exist, their pointed projective configurations do not control the raw cell ratios. There is a separate elementary height transfer from **raw** ratios in two groups of four cells. [Rank-loss formula](WholeSquareArrangementLinear.md#the-rank-formula-after-restriction)

## A loss without any four-line pencil

Use the following plane, with coordinates \([a:x:y]\):
\[
 \begin{pmatrix}
 a&x&a+8x-y\\
 y&x+y-a&8x\\
 a-x+8y&8y&a+7(x+y)
 \end{pmatrix}.
 \tag{1}
\]
It is additive and positive, distinct and sorted at \((1,4,5)\). Its seven distinct lines are given by \(a,x,y,b=x+y-a,c=a+8x-y,d=a-x+8y,e=a+7(x+y)\). The only triples are \((a,b,e)\), \((x,b,c)\), and \((y,b,d)\). At the first one the three zero cells are a diagonal matching, so their ambient rank is three and their ambient cycle correction is zero. At the other two, one form is doubled and the four ambient zeros make a rectangle. Their restricted and ambient corrections cancel. The sole uncompensated correction is minus one at \(F=[0:1:-1]\). The complete finite certificate checks the 21 line pairs and excludes a fourfold point. It gives
\[
 K_Y+D_Y+C_Y\sim 4H-E_F,\qquad
 h_{K_Y+D_Y}+B=3h+h([a:x+y])+O(1).
 \tag{2}
\]
Unlike the earlier fourfold example, \(F\) is outside the positive real closure. The loss in (2) is visible at finite primes.

To realize the loss with full local cube tests, choose a large \(p>3\) at which \(9\) is a unit cube and write \(P=p^{3k}\). Put \(a=P,\ x=m,\ y=9P-m\) with \(m\equiv1\bmod p\) and \(m/P\) close to 4. The diagonal entries are \(P,8P,64P\), all exact rational cubes. The other entries are units at \(p\); up to the factor \(8\) their residues are \(1,-1,9,-9\), hence are cubes in \(\mathbb Q_p\). At any other finite list of primes one may also prescribe \(m/P\) close to 1. The normalized table at \((a,x,y)=(1,1,8)\) has rows constant \(1,8,64\), so all its entries are nonzero cubes at every place. The congruences for \(m\) at the finitely many places can be retained as \(k\) grows, with \(m/P\) in the same fixed real interval about 4. The integer table is primitive because \(\gcd(P,m)=1\), and its maximum is \(64P\). The ratio \([a:x+y]=[1:9]\) stays fixed, so the slope in (2) tends to 3. This defeats deduction of a four-line pencil from the incidence and finite-place cube conditions. Some of these examples could fail cube tests at other primes, so the construction supplies no positive distinct full rational grid. [Lean incidence certificate and unit-table identities](../lean/WholeSquareArrangementPencils.lean)

There is an actual arithmetic obstruction to obtaining a finite menu from the first triple alone. The projected triple \((a,b,e)\), normalized by the cube \(b\), has equation
\[
 E^3-(2A)^3=7,\qquad A^3=a/b,\quad E^3=e/b.
\]
The known nontorsion point \((E,2A)=(2,1)\) on the difference-seven cubic gives infinitely many rational readings near the fixed positive reading \((x+y)/a=9\). The first triple has genus one, and its parameter is unbounded in height even in a compact real interval. At a fixed \(\alpha=(x+y)/a>2\), normalizing \(a=1\) leaves four affine cube tests in \(u=x/a\):
\[
 u,\quad \alpha-u,\quad 1+9u-\alpha,\quad 1+8\alpha-9u .
\]
They have four distinct private zeros and a common pole at infinity. Their connected degree-\(81\) cover has genus \(55\), since all five inertia orders are three. Thus the fixed reading has finitely many rational lifts, with no bound from the first triple for the readings that lift. [Known point and its real density](single_gap_limits.md)

For this **particular** plane there is nevertheless a separate qualitative finiteness argument. Normalize \(b=1\) instead. The three triple readouts land on the cubics of sum \(7\) and sum \(9\) twice, writing a difference of cubes as a sum with a signed second coordinate. The two latter equations are \(C^3+1=9U^3,\ D^3+1=9V^3\), where \(U^3=x/b,V^3=y/b\). The exact remaining equation is \(U^3+V^3-A^3=1\). These cubics are elliptic curves over \(\mathbb Q\). The sum-seven curve has bad reduction at 7, and the sum-nine curve has good reduction there. Indeed on the short models \(Y^2=X^3-432d^2\) their discriminant depths at 7 are 4 and 0, and a depth of 4 is already minimal. Hence the curves are not \(\mathbb Q\)-isogenous.

Apply Mordell–Lang to the closure of the readout surface in this elliptic product and the finitely generated group of rational points. A coset with dense rational points can be taken over \(\mathbb Q\) and translated by a rational point. By nonisogeny, a rational abelian subvariety that projects nontrivially to the sum-seven factor contains that factor. Such variation is impossible on a coset meeting the finite-coordinate locus of \(U^3+V^3-A^3=1\), since it varies \(A^3\) while the other coordinates stay fixed. Thus \(A^3\) is fixed on each coset contributing physical points. The fixed-reading genus-55 calculation gives finiteness on those cosets. This does not decide existence on (1), compute the finite set, or handle arbitrary planes with triple-point loss. [Mordell–Lang and finite-readout context](WholeSquareFixedSixGapClass.md) · [Faltings](https://doi.org/10.1007/BF01388432)

## Two fixed pointed configurations with moving heights

Parametrize the additive base by \((A,H,V,X,Y)\) with value array
\[
 \begin{pmatrix}
 A&A+H&X\\
 A+V&A+H+V&X+V\\
 Y&Y+H&X+Y-A
 \end{pmatrix}.
\]
Fix \(A=1,H=728,V=999\), so the four northwest entries are the cubes of \(1,9,10,12\). Let \(Q=(1,0,0,0,0)\). For \(t\ge0\), use the plane spanned by \(Q\), \(P_t=(0,0,0,p_t,q_t)\), and \(R_t=(1,728,999,X_t,Y_t)\). Start with \((p_0,q_0,X_0,Y_0)=(1,2,1,1)\), and set
\[
 \begin{aligned}
 p_t&=(1+t)(1+1000t),&
 X_t&=1+1000t,\\
 q_t&=2(1+t/2)(1+729t/2),&
 Y_t&=1+729t/2.
 \end{aligned}
\]
At \(P_t\) the four northwest forms give one pencil. At \(Q\) the four arm forms \(X,X+V,Y,Y+H\) give the other. In the plane coordinates \([u:v:w]\) along \(P_t,Q,R_t\), the two parameters are \(v/w\) and \(u/w\), whose values at the marked physical table \(R_t\) are both 0. The northwest branch positions are constant. The arm branch positions are
\[
 -X_t/p_t,\quad -(X_t+999)/p_t,\quad -Y_t/q_t,\quad -(Y_t+728)/q_t.
\]
They are obtained from the four distinct initial positions by \(z\mapsto z/(1-tz)\), which fixes 0. Thus the two pointed configurations, including every cross-ratio defined by their marks, are constant in moduli. The plane intersects the ambient zero flat of the northwest rectangle at exactly \(P_t\), and \(p_t/q_t\) is nonconstant, so infinitely many planes occur.

For large even integers \(t\), the table \(R_t\) is positive, distinct, sorted and primitive as an integer value table, with height tending to infinity. At \(t=0\) all nine values are nonzero cubes, albeit with repetitions. Taking \(t\) divisible enough at any specified finite list of places preserves full local cubeness. Thus neither two marked branch configurations nor the pointed moduli after marking the evaluation point bound the height in the real chamber with arbitrary finite local cube tests. This is a geometric loss of calibration. The construction fixes the projective markings, without certifying a fixed arithmetic twist of the cube cover or global cubeness of the moving values. [Exact moving coordinate identity in Lean](../lean/WholeSquareArrangementPencils.lean)

## What two raw ratio groups do determine

Take two distinct pencils and choose four distinct cell lines of each. The two sets of cell labels have at most one common member. Suppose all raw ratios within each group have multiplicative height at most \(R\ge1\) on a positive distinct rational additive table. Let \(H_{\rm val}\) be the primitive projective height in cube values.

If the groups share a cell, normalize its value to one. The seven known cell ratios form a connected graph on the six labels because removing at most two edges of \(K_{3,3}\) cannot disconnect it. After multiplying by the product of their denominators, every known edge has integral value of magnitude at most \(R^7\). The remaining values are signed sums along paths of length at most five in a spanning tree. This gives \(H_{\rm val}\le5R^7\).

The disjoint case gives \(H_{\rm val}\le4R^6\) for any two groups. An available rectangle has a nonzero partial signed sum on the second group. Its two signed partial sums glue the integral representatives of the groups before reduction. The bound includes the ninth cell and holds for arbitrary pivots. It gives \(Z^3\le4R^6\) for full primitive cube grids. [Stronger disjoint-group bound and Lean proof](WholeSquareArrangementPacketHeight.md)

A global bound through raw ratios still needs an arithmetic saving on full rational grids. A strategy deriving such a saving from pencils also needs separate information on the strata without two suitable pencils. Lean checks the triple incidence and plane identities and the moving coordinate and cycle formulas. The disjoint-group height transfer is verified in the linked module. The local lifting and the genus and Mordell–Lang applications are written. [Lean](../lean/WholeSquareArrangementPencils.lean) · [Pinned audit](../evidence/WholeSquareArrangementPencils.kernel.log)
