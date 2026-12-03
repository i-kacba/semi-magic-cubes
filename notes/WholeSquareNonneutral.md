

## Verification scope

Lean checks the marked coordinate and rectangle formulas, deck multipliers and commutator criterion, the split-phase and ramified residue algebra, the seed, cubic-cover branch counts, all 288 modular character evaluations and both matrix left inverses. The relative descent proof uses mathlib's Hilbert 90 with a cyclic Galois generator; the concluding criterion takes the three-conjugate norm formula as input. The written identifications of the concrete fields and curves, the isogeny descent theorem, the Kummer and residue-field interpretations, the Weil and Hensel applications, Riemann–Hurwitz, Faltings and the passage to positive primitive arrays are external steps. [Pinned kernel transcript and SHA-256 source hashes](../evidence/WholeSquareNonneutral.kernel.log)# Nonneutral marked classes on the two axes

Let \(z_{ij}>0\) be distinct rational roots with \(z_{ij}^3=t+A_i+B_j\). Write \(H_{jl}=B_l-B_j,\ V_{ik}=A_k-A_i\). There are three horizontal and three vertical twists, each carrying three marked rational points. All cube classes below live in \(K^\times/K^{\times3}\) for \(K=\mathbf Q(\omega)\), \(\omega^2+\omega+1=0\). Orient each pair once.

* Over the cubic field obtained by adjoining a nonrational ninth root, the four incident classes modulo the original field have exactly the relation space of the four adjacent gaps modulo the missing value. One explicit positive cubic completion has six independent triple products and sixteen independent marked classes.
* On the generic nine-cell curve, all 18 axial isogeny classes are independent even after allowing arbitrary functions of the translated base. The six products of parallel classes are independent as well.
* For actual rational marks there is an exact weighted rectangle relation at every split prime, including the variable primes of bad reduction. It constrains the valuations of products and leaves their unit characters at good split primes free in the geometric family.
* The positive rational eight-cell controls can have twelve independent marked isogeny classes, with every one of the six twists of rank at least two. This holds outside finite exceptional sets in successive choices on two fixed elliptic curves. The missing value can simultaneously be a cube at any prescribed finite set of places and a noncube over \(\mathbf Q\).

There is no absolute height bound or obstruction to every full rational grid here.

## The marked isogeny coordinate and the actual gluing law

Take \(a,b\) with \(d=b^3-a^3\ne0\), \(q=b^2+ba+a^2\), \(s=1+2\omega\). The nonconstant pair gives
\[
 P_{ab}=(12q,36(a+b)q)\in E_d^-:Y^2=X^3-432d^2 .
\]
The inverse affine formula is \(a=(Y-36d)/(6X),\ b=(Y+36d)/(6X)\). On \(E_d^+:y^2=x^3+16d^2\) take the 3-isogeny \(\phi_d(x,y)=((x^3+64d^2)/x^2,y(x^3-128d^2)/x^3)\), extended at its kernel \(O,(0,\pm4d)\). The isogeny descent on \(E_d^-(\mathbf Q)\) sends \(P\) to \([Y-12sd]\), sends \(O\) to 1, and has kernel \(\phi_d E_d^+(\mathbf Q)\). Since \(d\ne0\), \(X=0\) gives no real point of \(E_d^-\). This is one quotient of \(E_d^-(\mathbf Q)/3E_d^-(\mathbf Q)\). It gives classes in the isogeny Selmer group through its Mordell–Weil subgroup. [Cohen–Pazuki, Definition 1.3 and Proposition 2.2](https://doi.org/10.4064/aa140-4-6)

The following identity computes the marked class without constructing a covering:
\[
 \Theta(a,b)=\frac{b-\omega a}{a-\omega b},\qquad
 Y-12sd=\big(2(1-\omega)(b-\omega^2 a)\big)^3\Theta(a,b).
\]
Its norm is 1. Reversing the arrow inverts \(\Theta\), and common scaling fixes it. Each of the six products of three parallel elements represents the sum of the three marked points on its own \(E_d^-\).

The actual representative remembers \(b/a=(\Theta+\omega)/(1+\omega\Theta)\) for \(a\ne0\). Consequently, for a triple,
\[
 \Theta_{ac}(\Theta_{ab}+\Theta_{bc}-\Theta_{ab}\Theta_{bc})
 =\Theta_{ab}+\Theta_{bc}-1 .
\]
Around every rectangle the inverse Möbius ratios have equal products along its two paths. Conversely, for admissible representatives (finite nonzero inverse ratios), the four basic rectangles for adjacent steps reconstruct a common matrix of endpoint roots up to a scalar; the triangle compositions also recover the long arrows. The cube-value rectangle equations and positivity must still hold. The addition and subtraction in this law require actual representatives. [Coordinate algebra](../lean/WholeSquareNonneutral.lean) · [Vélu and curve equations](../lean/WholeSquareNonneutralControl.lean)

## Independence with all nine roots present

Fix any nine distinct offsets \(c_v=A_i+B_j\) in an algebraically closed characteristic-zero field \(k\). Let \(F=k(t)(z_v:v),\ z_v^3=t+c_v\). Valuations at the distinct \(-c_v\) prove the nine radicands independent in \(k(t)^\times/k(t)^{\times3}\). Kummer theory gives commuting automorphisms \(\sigma_v:z_v\mapsto\omega z_v\) fixing every other cell. For each of the 36 unoriented pairs choose an orientation \(a,b\) and a constant \(u\) with \(u^3=b^3-a^3\).

For \(f=\Theta(a,b)\), the ratios by which \(\sigma_a,\sigma_b\) change \(f\) are the cubes of
\[
 A=(b-\omega^2a)/u,\qquad B=u/(b-\omega a).
\]
The multiplier for every other cell is 1. The endpoint commutator is
\[
 \frac{\sigma_b(A)B}{\sigma_a(B)A}=\omega.
\]
For a different edge this commutator is 1 since at least one endpoint rotation fixes both its function and the multiplier for the other rotation.

Suppose \(\prod f_e^{n_e}=c g^3\), \(c\in k(t)^\times\). For any rotation, \(\sigma(g)/g\) differs from its product of multipliers by a constant cube root of unity. The two rotations commute on \(g\) and fix those roots of unity. Taking their commutator gives \(\omega^{n_{ab}}=1\) for the selected edge. Repeating for all edges proves independence. In particular, all 18 axial classes and the six disjoint triple products admit no nonzero linear relation with coefficients in \(\mathbf F_3\) modulo the indicated base functions. One can include all six twist constants in the base. This does not require the existence of rational points on the fixed-shape curve. [Kummer theory](https://stacks.math.columbia.edu/tag/09I6) · [Pair rotations](../lean/WholeSquareNonneutral.lean) · [Abstract commutator criterion](../lean/WholeSquareNonneutralCharacters.lean)

There is also a Mordell–Weil consequence over this function field. Normalize each constant twist to \(E_1^-\) by \((X,Y)\mapsto(X/u^2,Y/u^3)\); its descent coordinate changes by the cube \(1/u^3\). All 36 normalized marked points are linearly independent in \(E_1^-(F)/E_1^-(k)\). Indeed every constant point has trivial isogeny class, and the quotient by constant points is torsion-free since every division point of a constant point is defined over the algebraically closed constant field. In a hypothetical integral relation divide out the highest common power of three and apply the character calculation. This rank lower bound concerns a function field and gives no upper bound for ranks over \(\mathbf Q\).

For fixed rational offsets the simultaneous cubic-root cover of the 18 elements has geometric degree \(3^{18}\). Over a number field containing the displayed constants it extends, after deleting finitely many primes, to a geometrically integral smooth curve on its free affine open. At every sufficiently large rational prime splitting completely in that field, all \(3^{18}\) cubic character patterns occur on actual nonsingular residue grids. For each pattern, twist the 18 root equations by units of the appropriate characters. Over the algebraic closure this gives the same curve. On the smooth projective model the Weil lower bound \(p+1-2g\sqrt p\) eventually exceeds the fixed number of removed points, uniformly over these twists. Hensel at an affine point lifts to the same shape over \(\mathbf Q_p\). At the conjugate prime the two residue values of \(\Theta\) are inverses in the same \(\mathbf F_p^\times\). The character digits are opposite if one uses the same generator there, or equal if one uses the conjugate generator. This argument leaves all small or bad primes to the exact tests below and gives no rational specialization of a full grid.

## Actual arithmetic at variable bad primes

At a split \(p\equiv1\bmod3\), fix \(\pi\mid p\) or equivalently choose the residue of \(\omega\). Write \(k_e=v_\pi(\Theta_e)\bmod3\), \(u_s=v_p(d_s)\bmod3\) for its axial gap. All 18 edges at that prime share nine vertex labels \(h_v\in\mathbf F_3\) satisfying
\[
 k_{ab}=u_s(h_b-h_a).
\]
To construct them, split the nonzero rational roots into clusters \((m,\overline{(p^{-m}z)^3})\) for \(m=v_p(z)\). In each cluster pick one unit residue; the other unit residues differ by a unique \(\bar\omega^{h_v}\). If endpoint valuations differ, \(v_p(d_s)=3\min(v_p a,v_p b)\) and \(k_{ab}=0\). At equal valuations and different unit cubes both digits vanish. Within a cluster, divide out the common \(p^m\) and factor \(B^3-A^3=(B-A)(B-\omega A)(B-\omega^2A)\). Exactly one factor has positive order. The denominator of \(\Theta\) is \(-\omega(B-\omega^2 A)\). Thus the signed valuation is respectively zero, the gap valuation, or its negative modulo 3. This also covers positive common endpoint valuations and denominators.

For every rectangle, with orientations right/down, one obtains the prime-independent rule on the valuation coordinates
\[
 u_V(k_{\rm top}-k_{\rm bottom})=u_H(k_{\rm left}-k_{\rm right}).
\]
Zero gap digits require no division. On active edges (\(u_s\ne0\)) normalized digits \(k/u_s\) lie in the incidence image of the active grid graph. If the two 3-vertex axis graphs have \(c_H,c_V\) components, that graph has potential-image dimension \(9-c_Hc_V\).

For the *six aggregate classes*, their normalized active valuations are differences of the three column sums or the three row sums of \(h\). When both axis graphs are connected the two triangle completions and the equality \(H_{01}^\prime+H_{02}^\prime=V_{01}^\prime+V_{02}^\prime\) give dimension at most three. A missing normalized long digit here is inferred by summing along any active path. The identity follows since in characteristic three the two sides each sum all nine entries of \(h\). The dimension three is attained for abstract potentials (\(H_{01}^\prime,H_{12}^\prime,V_{01}^\prime\) arbitrary). More generally the linear image has dimension \(6-c_H-c_V-\mathbf1_{c_H=c_V=1}\). Indeed row and column marginals are attainable exactly when their totals agree; one can vary a marginal total without changing its active differences iff some connected component has size nonzero modulo three. These are exact images at a split prime for any fixed rational shape and local translate with nine nonzero local roots: multiplying each local root independently by a power of the chosen cube root of unity changes its cluster phase independently. Global rational roots have no such independent rotations. A prime private to one gap contributes to that single twist. The prime-by-prime dimensions do not bound the global span by three. [Local phase calculation and aggregate algebra](../lean/WholeSquareNonneutralGrid.lean)

For a global signed unit coordinate choose each split generator \(\pi_p\equiv1\bmod 3\); \(\mathbf Z[\omega]\) is a PID and the six units represent the six residue units modulo 3. Since \(N\Theta=1\), every inert and ramified valuation is zero and
\[
 [\Theta]=[\omega^{k_3}]\prod_{p\ \rm split}[\pi_p/\bar\pi_p]^{k_\pi}.
\]
The sign is a cube. At \(\lambda=1-\omega\), first scale \(a,b\) to \(3\)-integral \(A,B\) with at least one unit. If \(3\nmid B-A\), then \(k_3=-(A+B)/(B-A)\bmod3\) by expanding \(-\Theta=(B-A+\lambda A)/(B-A-\lambda B)\bmod\lambda^2\). If \(B-A=3t\), then \(A\) is a unit and \(k_3=-t/A\bmod3\). Indeed \(3=-\omega^2\lambda^2\), giving \(\Theta=(A-\omega^2\lambda t)/(B+\omega^2\lambda t)\). In both branches \(\omega^k\equiv1-k\lambda\bmod\lambda^2\). In terms of \(u_s\), if \(u_s=0\) the digit is \(\operatorname{sgn}(v_3 b-v_3 a)\); if \(u_s=1\) it vanishes; if \(u_s=2\) the endpoints have equal valuations and equal leading residues, and the digit is the negative relative unit coefficient \(-((B/A)-1)/3\bmod3\). These follow from \(v_3(B^3-A^3)=v_3(B-A)+1\) for units congruent modulo 3.

For the *full local cube* test at \(\lambda\), remove the residue sign and test congruence to 1 modulo \(\lambda^4=(9)\). Indeed \(U_1=\mu_3 U_2\) for \(U_i=1+\lambda^i\mathcal O_{K_\lambda}\), and the local logarithm on \(U_2\) identifies its cubes with \(U_4\). Away from 3 the exact test is order divisible by three and cubic leading residue by Hensel. At inert \(p\), including 2, the residue has norm one and is cubical exactly when its \((p+1)/3\) power is 1: the norm-one group has order \(p+1\) and \(3\nmid(p-1)\). At split \(p\) apply the ordinary residue test in \(\mathbf F_p\) at either conjugate place. \(K\) has only a complex archimedean place. Positivity on the rational roots separately specifies the real chamber. The ramified numerator and denominator expansions are verified in the residue ring. [Ramified charts](../lean/WholeSquareNonneutralRamified.lean)

The global unit digit modulo \(\lambda^2\) and the full local test modulo \(\lambda^4\) have different purposes.

## Exact relative descent at the ninth root

Consider any eight rational marks with nonzero noncube missing value \(N\). Put \(z^3=N,\ E=K(z),\ \sigma z=\omega z\). For the four row/column neighbors \(c_j\) let \(d_j=N-c_j^3\ne0\), \(f_j=\Theta(c_j,z)\). The relation spaces agree exactly:
\[
 \prod_{j=1}^4 f_j^{n_j}\in K^\times E^{\times3}
 \quad\Longleftrightarrow\quad
 \prod_{j=1}^4 d_j^{n_j}\in N^{\mathbf Z}K^{\times3}.
\]
Thus the dimension contributed by the four incident classes modulo the base equals the dimension of their four actual axial gaps modulo \([N]\). The same holds for the four corresponding parallel triple-products, since the other two factors in each are in \(K^\times\). The two remaining triple-products already belong to the base. Reversing an orientation changes the corresponding sign.

Indeed \(\sigma f_j/f_j=d_j/(z-\omega c_j)^3\), and \(\mathrm N_{E/K}(z-\omega c_j)=d_j\). Write \(F=\prod f_j^{n_j},D=\prod d_j^{n_j},G=\prod(z-\omega c_j)^{n_j}\). If \(F=cV^3\) for \(c\in K^\times\), then \(D=(G\sigma V/V)^3\). Any cube root \(q'\) of an element of \(K^\times\) in \(E\) satisfies \(\sigma q'/q'=\omega^r\); hence \(q'/z^r\in K^\times\) and \(D=q^3N^r\). Conversely, given this last identity, \(Y=qz^r/G\) has norm 1 and \(Y^3=\sigma F/F\). Hilbert 90 gives \(Y=\sigma V/V\), proving \(F/V^3\in K^\times\). For \(N\in\mathbf Q^{\times3}\) the extension is trivial and this generator does not exist. Requiring all four \(d_j\) to be cubes in this split case would be invalid. [Rotation and cyclic descent](../lean/WholeSquareNonneutralRelative.lean)

## Twelve independent marked classes on positive rational eight-cell controls

Use the fixed root core \(\bigl(\begin{smallmatrix}1&10\\9&12\end{smallmatrix}\bigr)\). The two horizontal \(\Theta\)'s correspond by scaling to \((1,10),(3,4)\); the vertical ones to \((1,9),(5,6)\). At 7 and 13 choose residues \(\omega=2,9\), respectively. The two vertical columns of split valuations are read from rows \((1,-1),(1,1)\); the horizontal valuations there vanish. At 37 take \(\omega=10\) and the two horizontal digits are \((1,-1)\). An exact calculation gives \(\Theta(1,10)\Theta(3,4)=-\omega^2\), a noncube since \(K\) has no primitive ninth root of unity. Therefore all four classes are independent. The gaps 999 and 728 each give rank at least two. More generally, for a distinct positive rational pair \(b>a>0\), \(d=b^3-a^3\) cannot be a rational cube by Fermat's theorem at exponent three. The 3-division polynomial \(3X(X^3-1728d^2)\) and \(X\ne0\) exclude rational 3-torsion on \(E_d^-\). Thus two independent marked isogeny classes imply Mordell–Weil rank at least two. [Seed coordinate certificate](../lean/WholeSquareNonneutralControl.lean) · [Rank and torsion background](eight_cube_gap_exclusion.md)

Fix any finite subgroup \(W\) in \(K^\times/K^{\times3}\) containing the four seed classes. Add a third column \((l,m)\) on the elliptic curve \(m^3-l^3=728\). The four transverse functions are \(\Theta(1,l),\Theta(10,l),\Theta(9,m),\Theta(12,m)\). Each has a private simple zero on the geometric curve where the other three are units. For the seed column \((a,c)\), use \((l,m)=(\omega a,c)\) for the top function and \((a,\omega c)\) for the bottom. The unchanged endpoint gives value 1 for its function, and the other seed column has different cubes in both positions. Both coordinates are nonzero, so either coordinate is a local parameter after subtracting its value, by the implicit function theorem for smooth curves. For the third row \((h,k)\) on \(k^3-h^3=999\), exactly the same proof applies to \(\Theta(1,h),\Theta(9,h),\Theta(10,k),\Theta(12,k)\).

For any nonzero exponent vector modulo three and any representative \(w\) of \(W\), the cubic-root cover of \(\prod f_i^{n_i}/w\) thus has a branch point with valuation prime to three. More precisely, over each of the two seed pairs there are nine phase points indexed by \((i,j)\in\mathbf F_3^2\). The valuation modulo three of the product there is \(n_{\rm top}i+n_{\rm bottom}j\). A nonzero pair of weights produces exactly six branch points. The two sets of nine are disjoint, and the functions have finite nonzero limits at infinity. A nonzero exponent vector therefore gives a geometrically integral cubic cover of genus \(1+6r\), where \(r=1,2\) counts the nonzero pairs of weights. This follows from full tame ramification at each of its \(6r\) branch points and Riemann–Hurwitz. Faltings over \(K\) shows that all but finitely many rational points \((l,m)\) yield four classes independent modulo \(W\). Fix any such point avoiding collisions. Enlarge \(W\) by the four attained classes. All but finitely many \((h,k)\) now supply four independent classes modulo the enlarged space. The missing cube equation is \(z^3=h^3+l^3-1\). On this last elliptic curve its right side has a simple zero when \(l^3\notin\{1,1000\}\): at a zero both \(h,k\ne0\), and \(3h^2\ne0\). Faltings excludes a rational ninth root outside another finite set. This last finite-set argument coincides with the earlier ninth-cover calculation; the eight transverse marked classes supply the new eight independent dimensions. [Faltings](https://doi.org/10.1007/BF01388432) · [Ninth cover](WholeSquareNinthCornerCover.md) · [Private-valuation implication](../lean/WholeSquareNonneutralCharacters.lean)

For any finite set \(S\) of rational primes, choose the added column close to \((1,9)\) and added row close to \((1,10)\) at \(S\), so the missing value is close to \(1\) and is a nonzero cube over each \(\mathbf Q_p\), including \(\mathbf Q_3\). Such conditions pull back to translates of finite-index subgroups in the rational Mordell–Weil groups by compactness of the local elliptic groups and their open subgroup bases. The chosen cosets have infinitely many points in any real open arc: both curves have connected real locus and positive rank, and nonzero multiples of a nontorsion rational point are dense on that circle. One may simultaneously keep each old-twist added mark in its corresponding seed coset modulo \(3E(\mathbf Q)\) by taking multiples of three; other prescribed cosets work whenever the finite conditions are compatible at a rational point. Choose real arcs with \(l>10,h>9\) away from the finite coincidences of cube values and with positive missing value. Removing the successive finite exceptional sets preserves infinitely many choices. Clearing denominators and dividing by the content of all eight roots produces positive primitive integral eight-root arrays, with integral missing value. Common scaling leaves the marked classes fixed. Fixing the core ratios gives infinitely many distinct primitive arrays. The four moving axial twists each have two independent rational marks, in addition to the two original twists of rank at least two.

A stronger family keeps these ranks after adjoining the ninth root. The four moving axial gaps are \(l^3-1,l^3-10^3,h^3-1,h^3-9^3\). On the first elliptic strip, each new gap has nine simple zeros at its seed-column rotations, disjoint from the other gap. The valuation at phase \((i,j)\) of a product with exponent \(m\) of that gap and transverse exponents \(u,v\) is \(m+ui+vj\bmod3\). It vanishes identically precisely if \(m=u=v=0\). Thus the same Faltings argument enforces independence for the gap and marked classes together modulo any finite subgroup at the first selection. After fixing \(l\), use the analogous two seed-row blocks on the second strip; also include \(N=h^3+l^3-1\). Its simple zeros lie off those blocks when \(l>10\). All exceptions still lie in finitely many genus-at-least-two covers for each selection. Consequently the four moving gaps remain independent modulo \([N]\). The four incident classes add four dimensions modulo \(K^\times E^{\times3}\) by relative descent. The twelve rational classes remain independent in \(E\): the kernel of \(K^\times/K^{\times3}\to E^\times/E^{\times3}\) is \(\langle[N]\rangle\), fixed by complex conjugation, whereas those twelve classes are negated by it. The two wholly rational triple-products are independent when the two added old-twist marks are in their respective first seed cosets modulo 3 as above. All six triple-products are therefore independent. Under the real embedding the resulting full grids over \(\mathbf Q(\sqrt[3]{N})\) have rank at least three on each of the four moving twists (its three marked classes are independent and its gap remains a noncube in the cubic field), and at least two on each old twist.

## One explicit cubic completion

Use the primitive eight roots and missing integer \(N=163575115673822232681040437575006616515312060713\) in the existing control. It has a positive distinct ninth value, and \(N\) is a noncube modulo 97. Put \(L=\mathbf Q(\sqrt[3]{N})\) in its real embedding. The completed grid has **six independent triple-product classes and at least sixteen independent marked classes in \(L(\omega)^\times/L(\omega)^{\times3}\)**. Both independence statements persist after quotienting by the image of \(L^\times\). Conjugation fixes that image and negates every marked class, and these two eigenspaces intersect trivially in characteristic three. [Primitive control](../lean/WholeSquareTwistCouplingControl.lean)

At each listed prime the cubic residue character of a unit \(t\) is the digit \(e\in\{0,1,2\}\) satisfying \(t^{(p-1)/3}=\omega^e\). Hensel at the specified \(\omega,z\) gives an embedding \(L(\omega)\hookrightarrow\mathbf Q_p\). In order \(H_{01},H_{02},H_{12},V_{01},V_{02},V_{12}\), the six rows for the triple products are

| \(p\) | \(\bar\omega\) | \(\bar z\) | Six digits |
|---:|---:|---:|---|
| 67 | 29 | 34 | 2,0,0,0,2,1 |
| 103 | 46 | 38 | 2,1,1,2,0,0 |
| 271 | 28 | 141 | 0,1,0,1,0,2 |
| 283 | 44 | 20 | 2,0,1,0,0,2 |
| 331 | 31 | 105 | 1,0,2,0,1,2 |
| 367 | 83 | 184 | 1,2,2,2,0,0 |

They have a left inverse modulo 3. Ten further primes give a 16-by-16 invertible minor on the twelve rational marks and the four edges incident to the new corner. All numerators and denominators are units at every chosen place, so any global relation among those classes would vanish in every residue row. A separate local witness for each gap shows that none becomes a cube in \(L\). The three marked points on each of the four moving twists give rank at least three over \(L\). The twelve rational marks already give ranks at least two on all six original rational twists. [Kernel certificate for all 288 digits, both inverse matrices and all six gap tests](../lean/WholeSquareNonneutralSample.lean)

The earlier fixed-shape results concern the twist of a genus-ten three-point curve, the Picard tag \(r(1-r^3)\), fixed menus of axial gaps, or adelic points near neutral boundary fibers. Here the twist point itself is measured in its nonneutral isogeny quotient. The geometric independence rules out a fixed multiplicative coset identity; the eight-cell theorem rules out a rank-one premise using those eight cells even with any prescribed finite local ninth-cube checks. To exclude the positive *full* grids would still require an arithmetic restriction on rational ninth roots on the **varying** two-axis family, or another relation which survives both results. A Cassels–Tate value on a single twist cannot detect these marked classes in its own Tate–Shafarevich quotient, since they lift to rational points. No cross-twist pairing supplying such a restriction has been established. [Three-point twist](three_point_twist.md) · [Gap and Picard-tag controls](WholeSquareTwistCoupling.md) · [Neutral reciprocity](WholeSquareJointReciprocity.md) · [Brauer–Manin scope](translated_pencil_review.md) · [Fixed Jacobian rank controls](h3_rank.md)

