# Four mixed cube classes on two disjoint stars

The marked cards are the two other entries in one row and the two other entries in one column of the omitted-index table. Their intersection is unmarked and serves as a pivot in the physical grid. With exactly four marked cards, one rectangle completion gives either a band or a block with its complementary card, unless the original marks are a complete \(2\times2\) block or two disjoint stars. For example, the table \((110;100;001)\) closes to \((110;110;001)\), with no full band. The latter is covered by the five-mark criterion using the enlarged menu. [Four-mark classification and counterexample](../lean/WholeSquareMixedCubicStarsMarks.lean) · [Five-mark criterion](../lean/WholeSquareMixedCubicBlock.lean)

In the bipartite graph on three row and three column indices, a cycle on four edges is a complete block. Otherwise the four edges form a forest with two components, counting isolated vertices. Component sizes \((5,1)\) give a band since every opposite-side pair in the tree has distance at most three. Sizes \((4,2)\) give three corners of a block and a disjoint edge, and sizes \((3,3)\) give two stars oriented toward opposite sides. The kernel checks the placement disjunction using the existing \(\texttt{count}\), \(\texttt{reach}\) and \(\texttt{band}\). [Completion rule](../lean/WholeSquareMixedCubicMarks.lean)

For any fixed finite class menu, at least four marked positions give only finitely many primitive grids satisfying \(b\ne c\) and \(x\ne y\), where \(b,c\) are the two cycles and \(x,y\) are the two adjacent swap products. With five original marks use the five-mark theorem. For exactly four, the shared completion theorem covers every placement whose completion contains a band or a block. This includes the block-and-point completion. The remaining placement uses the star argument below. The class of the six-gap product is unrestricted. [Four-position theorem](../lean/WholeSquareFourMixedClasses.lean) · [Band and block completion](../lean/WholeSquareThreeConnectedClasses.lean) · [Five-mark theorem](../lean/WholeSquareFiveMixedClasses.lean)

## The two pairings

Put the pivot first on both physical axes. Orient each remaining pair of endpoints by its two labels 1 and 2. If \(Q(i,k;j,l)=g_{ij}g_{kl}/(g_{il}g_{kj})\), write
\[
 A=Q(1,2;0,1),\quad B=Q(1,2;0,2),\quad
 C=Q(0,1;1,2),\quad D=Q(0,2;1,2).
\]
The signed monomial is \(BC=AD\). Each physical ratio is its directed value or its reciprocal, chosen to lie in \((0,1)\). In the directed monomial the opposite-sign pairings are \(A=C, B=D\) and \(A=D^{-1}, B=C^{-1}\), after translating back from physical ratios and their signs. Pairing within each star would instead give \(A=B, C=D\) and would force the fifth, unmarked rectangle ratio to be one. Strict additivity and nonzero gaps rule this out. If exactly one pivot index is the middle index in the sorted grid, the physical monomial has three exponents of one sign and one of the other, so two cancelling pairs are impossible.

Swapping column endpoints 1 and 2 exchanges \(A,B\) and inverts \(C,D\). Thus align the paired endpoints and use \(A=C,B=D\). Either equation alone is equivalent to
\[
 g_{02}g_{10}g_{21}=g_{01}g_{12}g_{20}.
\]
In this ordering these are the two cyclic transversal products, of the same parity. In the sorted ordering, the identity product is strictly below both adjacent swap products, which are strictly below both cycle products, which are strictly below the reversal product. Hence the only coincidences are the two cycles or the two adjacent swaps. The first pairs each physical row with the column of the same rank and requires identical pivot ranks. The second pairs each row with the column of reverse rank and requires pivot ranks adding to two, indexed from zero. The permutation argument holds in both directions. Coincidence of opposite-parity transversal products is excluded by the strict layers in the sorted grid. [Directed cancellation and parity classification](../lean/WholeSquareMixedCubicStars.lean) · [Strict product layers](../lean/WholeSquareCyclicGrowth.lean)

For a fixed menu, the four-factor Mordell–Lang argument gives finiteness away from these exact coincidences. Each nonconstant coordinate on a relevant coset belongs to a cancelling pair by the maximal-divisor argument for at most four factors. A coset with fewer than two such pairs fixes at least two of the four physical ratios, so the two-rectangle theorem applies after taking the finite union over cosets, coefficients and marked placements. A coset with two pairs consists of the matching cases above. In particular this gives finiteness for placements with exactly one middle pivot. [Four-factor divisor cancellation](WholeSquareMixedCubicBlock.md#four-cards) · [Two distinct rectangles](../lean/WholeSquareTwoRectangleLines.lean)

## The finite cover used in Lean

The explicit input \(\texttt{StarCosetPairing}\) concerns four tuples \((A,B,C,D)\) that are positive, have rational nonzero ordinates on \(E_{d_k}\colon X^3+d_kY^3=W^3\), and satisfy \(BC=AD\). The coefficients are positive noncubes. The finite cover assigns a permutation of the four indices of order dividing two and a rational value at each fixed index. At a paired index, the two coefficients represent the same cube class and the product of the two signed terms is one. The signed terms in index order are \(1/A,B,C,1/D\). [Exact input and incidence](../lean/WholeSquareMixedCubicStarsCover.lean)

Use the closure of the eligible rational points on the product of the four elliptic curves. Mordell–Lang gives finitely many rational cosets, as in the five-card proof, whose connected subgroups split over \(\mathbf Q\) by cube class. Within each class use the isomorphism scaling \(Y\), which preserves the abscissa. Choose a generic elliptic direction in the isogeny from powers of that curve to the coset subgroup. Avoid the kernels of nonzero projections and of all their nonzero pairwise sums and differences. This makes equality up to sign on the direction detect equality up to sign on the subgroup. [Isogeny and direction argument](WholeSquareMixedCubicBlock.md#elliptic-data-over-the-rationals) · [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7)

On the direction, the four abscissae are constant or are translates of multiplication maps. Inversion replaces the abscissa by its reciprocal. Use it to make each nonzero multiplication coefficient positive, changing the sign of its monomial term when necessary. Equal coefficients with distinct rational translates have disjoint support, since an overlap would give nonzero rational three-torsion. Each smaller coefficient covers at most a quarter of the support of a maximal one by the common-kernel count. With at most three smaller factors, a maximal group of identical functions must balance its positive and negative terms. Remove such pairs and repeat. The generic direction makes the cancellations identities on the original coset. The original signed terms cancel even when the original abscissae are reciprocal. This yields exactly the cover above, with constant abscissae at the fixed indices. [Divisor-support bound](WholeSquareMixedCubicBlock.md#pair-cancellation-and-the-extremal-multiplicities)

The four physical marks supply the directed points because reversing one rectangle orientation replaces \((r,z)\) by \((r^{-1},-z/r)\). Rational Fermat excludes cubic coefficients. Lean checks the directed product relation and all three fixed-point-free involutions. The two cross matchings give \(\texttt{cancellation_iff}\), the second after exchanging the two column endpoints. The within-star matching would make the central cross ratio one. If at least three of the four marked classes are distinct, any fixed-point-free pairing is also impossible because its two pairs use at most two classes. This gives the star finiteness result even on the two transversal ties for that case. Constant directed ratios and their inverses give a common finite physical ratio menu, so two fixed indices suffice. [Kernel reduction](../lean/WholeSquareMixedCubicStarsCover.lean) · [Physical rectangle finiteness](../lean/WholeSquareTwoRectangleLines.lean)

For the supplied sorted real cube-value grid \((1,5,10;3,7,12;4,8,13)\), the even transversal products of the cube values are \(91,240,240\) and the odd products are \(195,96,280\). The matching is the identity on the in-order ranks and uses the middle pivot. The four physical cubes of arm ratios are \(2/5,13/16,2/5,13/16\) when the arms along each axis are listed in increasing order. The roots are real and pairwise distinct. This also supplies an exact rational computation on the cube values. [Real control](../lean/WholeSquareMixedCubicStars.lean)

The reversal is also feasible with real distinct roots. With both pivots in the middle, take the normalized sorted cube values
\[
 \begin{pmatrix}38/63&8/9&11/9\\ 5/7&1&4/3\\ 27/28&5/4&19/12\end{pmatrix}.
\]
They are additive and pairwise distinct. The pivot-aligned signed row offsets are \(x=-1/9,y=1/4\), and the column offsets in reversed rank order are \(z=1/3,w=-2/7\). The coordinate relation below holds with \(\lambda=-2\). Neither control gives a positive rational root grid.

## The exact axis condition and the remaining cube equations

Divide cube values by the cube at the pivot, so the first entry is 1. In the paired order, the other row shifts are \(x,y\) and the other column shifts are \(z,w\). The common transversal equality becomes
\[
 (1+x)(1+y+z)(1+w)=(1+y)(1+z)(1+x+w).
\]
Write \(X=x/(1+x),Y=y/(1+y),Z=z/(1+z),W=w/(1+w)\). Then the equation is exactly \(XW=YZ\). Hence \(Z=\lambda X,W=\lambda Y\) with \(\lambda=Z/X\ne0\). The sign of \(\lambda\) is positive for the rank-preserving matching and negative for reversal. Dividing every entry by the two pivot-axis entries in its row and column gives
\[
 \frac{1+x+z}{(1+x)(1+z)}=1-XZ.
\]
These normalizations are by rational cubes on any full rational grid. Set \(T=Y/X\) and \(L=XZ=\lambda X^2\). The normalized nontrivial cube values are exactly
\[
 1-X,\quad1-TX,\quad1-Z,\quad1-TZ,\qquad
 D_0=1-L,\quad E_0=1-TL,\quad F_0=1-T^2L.
\]
The two normalized off-diagonal entries are both \(E_0\). This equality after division is compatible with distinct physical roots. The original signed offsets are recovered by \(x=X/(1-X)\) and the analogous formulas. Thus the rational cube conditions together with positivity, order and distinctness describe the whole aligned grid, up to scale. [Axis factorization and normalization](../lean/WholeSquareMixedCubicStars.lean)

Here \(T\ne0,1\) and \(L\ne0\) by distinctness of the axes. The value \(T=-1\) would put \(1-X,1,1+X\) in a nonconstant rational cubic arithmetic progression. The value \(\lambda=-1\) does the same with a pair of matched axis values. The value \(\lambda=1\) makes matched axis values coincide in the physical grid. More generally, a coincidence between vertical and horizontal axis values occurs precisely when some \(\lambda X_i=X_j\) for \(X_i,X_j\in\{X,Y\}\), so the four values \(1,T,T^{-1},0\) for \(\lambda\) are excluded by axis injectivity and nonzero gaps. Other physical coincidences are tested in the reconstructed additive matrix. [Cubic progression classification](../lean/CubeProgressions.lean) · [Lean degeneracy test](../lean/WholeSquareMixedCubicStars.lean)

The directed cubes of the two ratios are \(R=A^3=C^3=E_0/D_0\) and \(S=B^3=D^3=F_0/E_0\). Since \(D_0,E_0,F_0\) are positive and \(L(T-1)\ne0\), both ratios differ from one. The equations give
\[
 R(1-S)=T(1-R),\qquad
 1-R=L(T-R),\qquad
 E_0=\frac{1-2R+RS}{S-R}.
\]
In particular \(R\ne S\). Also \(RS=1\) would give \(D_0=F_0\), hence \(T^2=1\). Thus the two physical arm ratios on a full rational cube grid are distinct, even after allowing inversions. [Middle cube equation](../lean/WholeSquareMixedCubicStars.lean)

Let \(d,e\) represent the two matched positive mixed classes. Inversion replaces \(1-r^3\) by \(-(1-r^3)/r^3\), leaving its rational cube class unchanged. Accordingly \([1-R]=[d]\) and \([1-S]=[e]\). The equations give
\[
 [T]=[e/d],\qquad [L(T-1)]=[d].
\]
The remaining five mixed classes can be read from \([L]\) and \([T]\). The four cards of the unmarked block carry \([L], [LT], [LT], [LT^2]\), and the centre carries \([L(T-1)^2]\). For these identities, each normalized signed difference \(X,Y,Z,W\) differs from its unnormalized axial gap by a rational cube. The same holds for \(Y-X\) and \(W-Z\), since their denominators are products of two cubical pivot-axis values. Thus finite menus for \([1-T]\) would suffice to get a new marked card and a full band. The two original matched classes give the class of \(T\) and the product class \([L(T-1)]\).

At any prime \(p>3\) with \(p\equiv2\pmod 3\), take a small positive rational \(h\) with \(v_p(h)=1\), and set \(X=h,Z=2h,T=1+h\). The other paired axis coordinates are \(Y=TX,W=TZ\). Recovering the cube values gives a positive additive real grid with distinct entries for sufficiently small \(h\). The four interior entries are distinct because \(w-z>y-x>0\), and their values are separated from the axis values by the terms of order \(h\). Every entry is in \(1+p\mathbb Z_p\) and has a \(p\)-adic cube root. Both marked classes have valuation three, while \(v_p(L)=2\), \(v_p(T-1)=1\) and the centre has valuation four. At such a prime every unit is a cube, so the four marked local tests also agree with any prescribed coefficients that are units at \(p\). This imposes no rationality on the nine roots over \(\mathbb Q\). It shows that the stated equations cannot exclude new class primes by those local tests alone.

## Curves at fixed axis parameter and a remaining surface

For fixed \(T\in\mathbf Q\setminus\{0,1,-1\}\), the three normalized interior cubes give
\[
 U^3=(1-L)(1-TL)(1-T^2L)^2.
\]
The zeros \(1,1/T,1/T^2\) and infinity have orders \(1,1,2,-4\), so the degree-three cyclic cover of the \(L\)-line has genus two. Faltings gives finitely many \(L\), and the two directed mark ratios are then determined. The two-rectangle theorem gives finiteness of primitive grids, with no bound assumed on any physical transversal product. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432) · [Two distinct rectangles](../lean/WholeSquareTwoRectangleLines.lean)

For fixed \(\lambda\ne0,1\) there is independently a genus-nineteen curve. The pair of conditions \(u^3=1-X,v^3=1-\lambda X\) gives the smooth elliptic cubic \(v^3-\lambda u^3=1-\lambda\), with a degree-nine map to the \(X\)-line. The additional condition \(w^3=1-\lambda X^2\) branches at the eighteen distinct points above \(X=\pm1/\sqrt\lambda\). These values avoid \(1,1/\lambda\), since an equality would imply \(\lambda=1\). The three points above infinity have \(X\) of pole order three, so the new condition adds no ramification at infinity. Riemann–Hurwitz gives \(2g-2=36\). Finiteness of the possible \(X\) and \(Y\) determines the normalized cube grids. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432)

Without a fixed axis parameter, the additional necessary cube condition is
\[
 r^3+d u^3=1,\qquad s^3+e v^3=1,\qquad
 e_0^3(s^3-r^3)=1-2r^3+r^3s^3,
\]
where \(R=r^3,S=s^3,E_0=e_0^3\). This is a finite Kummer cover on the open defined by \(s^3\ne r^3\) in the two-dimensional product of the two elliptic curves. Its projection to the two elliptic factors is dominant over the algebraic closure, since the last equation introduces a cube root of a rational function. At a generic ratio pair the equations recover \(T,L\), and the four remaining pivot-axis conditions still allow a free algebraic parameter \(X\) with \(Z=L/X\), after adjoining roots. The displayed cube equations do not place the two varying ratios on a fixed curve. No finiteness result for rational points on the surface, and no finite menu of \(T\), \(\lambda\) or \([1-T]\), follows from the present argument. That is the remaining part of the four-star pairing case. [Lean equation for the middle cube](../lean/WholeSquareMixedCubicStars.lean)
