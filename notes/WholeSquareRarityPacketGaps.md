# Small within-packet gaps on the real semimagic family

In the original semimagic order, a row-pair packet records the three products of the two roots in each column. The column-pair packets are their transposes. For two products \(b,c\) in one packet set \(L=b^3-c^3\). All eighteen signed readings, with one orientation for each pair, are accounted for by the two readings on each of the nine original rectangles. The signed difference of the corresponding raw Heron ordinates is \(8L\). The estimates use the raw \(L\) and the largest root \(Z\), so the small parameter is the scale-invariant ratio \(|L|/Z^6\). [Packet dictionary](WholeSquareHeronFixedTwist.md#the-physical-bridge) · [Lean](../lean/WholeSquareRarityPacketGaps.lean)

## Two readings at one crossing

Write the four original cube values as \(\left(\begin{smallmatrix}x&y\\z&w\end{smallmatrix}\right)\), and let
\[
 A=x+w,\quad B=y+z,\quad d=x-w,\quad e=z-y,\qquad
 L=xz-yw,\quad L'=xy-zw .
\]
Then
\[
 2L=Bd+Ae,\qquad 2L'=Bd-Ae,\qquad
 2\max(|L|,|L'|)=B|d|+A|e|.
 \tag{1}
\]
The smaller absolute reading is \(\tfrac12\big|B|d|-A|e|\big|\). The two small readings in (1) control separate differences even when one is exactly zero. A single small reading gives a comparison of the two weighted differences.

Pass from original indices \(i,j\) to additive indices \(1-i-j,\ j-i\) modulo three. This is a bijection. Each original row or column becomes a transversal of the additive array. The reindexing gives an additive array from a semimagic value array, as follows by substitution in the four-free-cell fixed-sum chart. In any original rectangle one opposite pair is in a common additive row and the other is in a common additive column. The two gaps \(|d|,|e|\) span the additive rectangle omitting the row and column of the image of the complementary original position. Its gap product is \(|de|\). The bijective reindexing of complementary positions therefore gives each of the nine pairs of axial gaps once. [Additive reindexing](../lean/WholeSquareHeronPacketIncidence.lean) · [Crossed factors and index check](../lean/WholeSquareRarityPacketGaps.lean)

## Volume on the entire real chart

Normalize the common sum to one. In \(A,B,d,e\) the nonnegative chart is given by
\[
 A,B\ge0,\quad 1\le A+B\le2,\quad |d|\le A,\quad |e|\le B,\quad
 |d|+|e|\le 2-A-B.
 \tag{2}
\]
This follows from the four corner values, four side complements and the corner-sum identity. The change from the four free value coordinates is linear with constant Jacobian. Passing to the largest cube value equal to one has piecewise smooth bounded Jacobians in both directions. The original maximum is between \(1/3\) and \(1\) on the section of common sum one.

On a slice of \(A,B\), one of \(A,B\) is at least \(1/2\). For the other gap coordinate fixed, the inequality \(|L|\le t\) gives an interval of width at most \(8t\) in the corresponding coordinate with large coefficient. The same holds for \(L'\). Integration proves \(O(t)\) for any selected gap or for the union of eighteen. A fixed positive box through either plane of cancellation gives a matching lower bound. If both readings are small at the same rectangle, their slice has area
\[
 O\!\left(\min\{AB,\ t^2/(AB)\}\right)
\]
by (1) and the corner constraints in (2). For \(A,B>0\), integrate where one is at least \(1/2\). The smaller variable gives \(O(t^2\log(2/t))\). This order is attained by taking \(B\) in a compact subinterval of \((1,3/2)\), \(A\) between a large constant times \(t\) and a small constant, and \(|d|\le t/(2B),\,|e|\le t/(2A)\). The faces \(A=0\) or \(B=0\) have ambient measure zero and are included in the limiting estimate. Ties in the maximum or in the cells lie on a finite union of linear walls.

Every positive point, including repeated-symbol Latin tables, has a smooth value chart and bounded inverse cube Jacobians on a sufficiently small compact neighborhood. In particular exact single-gap zeros are null there, and exact paired zeros require \(d=e=0\). At the boundary the two product degeneracies with \(A=0\) or \(B=0\) are included in (2). The weighted boundary needs the next calculation. [Slice-width certificate](../lean/WholeSquareRarityPacketGaps.lean)

## Weighted sublevels at the two critical faces

Use the sorted additive coordinates and the Jacobian weight of the earlier real boundary calculation. On the section where the largest value is one, impose minimum value at least \(\epsilon>0\) and optionally pairwise real root spacing at least \(\delta>0\), taking \(\delta=0\) if absent. Put \(u=\max(\epsilon,\delta)\). Let \(\mathcal E_t\) be any one selected gap sublevel, the union of all eighteen sublevels, or the intersection \(|L|,|L'|\le t\) at a selected crossing. Selections may be made in any labelled original order. Put \(\mathcal A=\mathrm B(1/3,1/3)^3/6\). With the Jacobian factor \(3^{-9}\) omitted, the truncated normalized shape mass satisfies, uniformly for sufficiently small \(t,u>0\),
\[
 M(\mathcal E_t)=2\mathcal A\log_+(t/u)+O(1),\qquad
 M(\mathcal E_t)\ll (t/u)^{1/12}\quad(0<t\le u).
 \tag{3}
\]
Here \(\log_+(v)=\max(0,\log v)\). The constant in (3) is uniform over the finitely many labels and all thresholds in the range. On the complement of the critical neighborhoods the sharper individual and paired upper bounds are \(O(t^{1/12})\) and \(O((t^2\log(2/t))^{1/12})\). [Critical support profiles, angular coefficient and integrability](WholeSquareRarityRealBoundary.md)

To see (3), take \(\rho=1-y_q\) at the face with six low entries. In the notation of the real boundary calculation the weight is \(F(\theta)(1+O(\rho))\,d\theta\,d\rho/\rho\), with \(\int F=\mathcal A\) and \(F\in L^{12/11}\). The three high entries in the original order occupy a permutation transversal. Every two-by-two original rectangle meets it in one or two entries, with two always opposite each other. Every product in \(L,L'\) uses at least one low entry. Hence every reading is \(O(\rho)\), and \(\rho\le c t\) forces all the sublevel conditions.

For each reading its quotient by \(\rho\) has a leading affine form in the angular variables plus an error \(O(\rho)\) in \(C^1\). With exactly one high entry, the leading form is the signed normalized value of the low cell paired with it in that reading. This is a nonempty sum of angular coordinates. It either equals the constant one up to sign or has a derivative of absolute value one in a coordinate direction of the angular simplex. With two high entries, each product has one high factor. The difference of their low factors is the gap between the two low rows in the common additive column missing from the high pair, giving leading form \(\pm\theta_p\). Thus every nonconstant case has a derivative bounded away from zero for all sufficiently small \(\rho\). In the constant case the magnitude is bounded below. For fixed \(\rho\) the angular Lebesgue measure of any tested sublevel is \(O(\min(1,t/\rho))\). Hölder gives the bound \(O(\min(1,(t/\rho)^{1/12}))\) in \(F\,d\theta\). The bounds apply to a finite union by summation and to an intersection by one factor. The transposed cusp has the same proof. The remaining annulus belongs to the bulk because the weight is \(L^{12/11}\) off arbitrarily small fixed neighborhoods of those two faces. Hölder and the unweighted bounds prove the bulk estimates.

In either cusp the minimum and spacing imply \(\rho\gg u\). For the spacing, use any pair in the high row, whose root gap is \(O(\rho)\). Conversely, on \(\rho\ge C u\) the angular mass discarded by the two cuts is
\[
 O\big((\epsilon/\rho)^{1/4}+(\delta/\rho)^{1/12}\big).
\]
The minimum bound uses the angular inverse moment of \(\theta_a\). The spacing bound uses the linear angular gap slabs and Hölder. Low-low root differences use scale \(\rho^{1/3}\), which only improves this upper bound. Pairs in different groups have fixed separation in a sufficiently small critical neighborhood. Integrating the discarded angular mass against \(d\rho/\rho\) above \(C u\) costs \(O(1)\). The entire automatic part \(\rho\le ct\) therefore contributes \(\mathcal A\log_+(t/u)+O(1)\) per cusp. The angular power bound makes the tail above \(ct\) bounded, and gives \(O((t/u)^{1/12})\) down from the fixed cusp radius when \(t\le u\). The \(O(\rho)\) correction to the measure contributes \(O(1)\) to the log asymptotic and satisfies the same upper bound for small \(t/u\). These arguments include all nested zero faces. With neither cutoff, the mass is infinite for every \(t>0\), because the automatic part reaches \(\rho=0\). Exact \(t=0\) sublevels have measure zero in the positive shape space, also under its untruncated absolutely continuous weight. [Angular cutoff and gap slab estimates](WholeSquareRarityRealBoundary.md#uniform-neighborhoods-of-zero-values-and-coincidences)

On the raw dyadic root shell \(H\le Z<2H\), with minimum root and all pairwise root gaps at least one, the measure is
\[
 \frac{7\mathcal A}{4\cdot3^9H^3}\log_+(tH)+O(H^{-3}).
 \tag{4}
\]
For \(t\le H^{-1}\) it is \(O(H^{-3}(tH)^{1/12})\). Indeed \(u\) is comparable to \(H^{-1}\) uniformly in the shell's normalized radial variable \(v\in[1,8)\), and \(\int_1^8 v^{-2}dv=7/8\). The factor \(H^{-3}\) is the homogeneity of the five-dimensional cube-weight measure. If the root spacing is omitted but the minimum retained, the same statement uses \(tH^3\). With root spacing, at \(t=H^{-\eta}\) for fixed \(0<\eta<1\), the small-gap region has a limiting fraction \(1-\eta\) of the cube-weight shell mass. The same leading fraction applies to one prescribed paired crossing. The joint bulk codimension does not remove the critical logarithm. [Unconditioned shell asymptotic](WholeSquareRarityRealBoundary.md)

## Integer incidence and the zero-gap sector

Let \(m\) be the smallest root of the additive rectangle spanned by the two opposite differences in (1). For positive distinct integer roots its mixed deficit is a positive multiple of six, and the earlier exact mixed-deficit estimate gives \(|de|\ge27m^5\). Applying the arithmetic-geometric mean inequality to the right of (1) proves on **every** distinct positive integral square, for each crossing,
\[
 \max(|L|,|L'|)^2\ \ge\ AB|de|\ \ge\ 27ABm^5.
 \tag{5}
\]
For example, if the four original roots and \(m\) are all at least \(\kappa Z\), a paired relative tolerance \(t\) requires \(t^2 Z\ge108\kappa^{11}\). Without comparability the exact restriction is \(27(A/Z^3)(B/Z^3)(m/Z)^5\le t^2 Z\), leaving the indicated small-weight and small-root residual. It also applies when one signed reading is zero. [Integer gap floor and deficit estimate](../lean/WholeSquareRarityResidualShapes.lean) · [Transfer in Lean](../lean/WholeSquareRarityPacketGaps.lean)

There is an all-shell conditional saving on the comparable paired family. If the two readings are at most \(t Z^6\) in magnitude, then \(|de|\le t^2Z^{12}/(AB)\). For \(H\le Z<2H\) and the preceding comparability, the same earlier deficit bound gives the raw positive mixed deficit \(s\ll_\kappa t^2H\). If its upper bound is below six the family is empty. Otherwise \(d_{\rm end}\le 2H\) and \(s\ll_\kappa t^2H\) give \(O_\kappa(t^2H^2)\) endpoint-deficit labels. The divisor count and additive completion cost \(O_\varepsilon(H^\varepsilon)\) per label. In particular \(t\le H^{-3/8}\) gives \(O_{\kappa,\varepsilon}(H^{5/4+\varepsilon})\) over all nine possible crossings. [Deficit divisor label and proof](WholeSquareRarityResidualShapes.md#mixed-root-deficit-and-a-divisor-label) · [Additive rectangle completion](WholeSquareDeterminantCount.md#a-rectangle-bound-with-an-exact-transfer-to-the-full-grid)

For a single **nonzero** reading the original corner-product bound gives \(bc>Z^2\) for the packet products \(b,c\), so \(|b^3-c^3|>\max(b,c)^2\ge bc>Z^2\). This applies to either axis. A fixed signed nonzero integer \(L\) has \(O_\varepsilon(H^\varepsilon)\) possible pairs \(b,c\), since their positive difference divides \(|L|\) and determines the lower root by a strictly increasing quadratic. Factoring \(b,c\) gives the four original roots with another subpower cost. Once these four are fixed, the difference between the two remaining roots' cubes in their rows is fixed and nonzero by distinctness. The same divisor argument gives subpower choices for this pair and its common line sum, which determines the rest of the table on a full grid. Thus \(O_\varepsilon(tH^{6+\varepsilon})\) is a uniform one-reading bound for the nonzero part. On shells with \(t\le (2H)^{-4}\) that part is already empty. In the feasible range this label estimate alone does not beat the \(H^{4/3+\varepsilon}\) bound. [Original integer corner product](WholeSquareRarityCornerProduct.md) · [Single-gap floor in Lean](../lean/WholeSquareRarityPacketGaps.lean)

If \(L=0\), the two packet products are equal as positive integers. With \(x=X^3,y=Y^3,z=U^3,w=W^3\), the relation \(XU=YW\) implies \(U^3d=-W^3e\). Hence the two *positive* perpendicular gaps have the same rational cube class. The transposed zero condition gives the same conclusion. Both readings cannot vanish at one physical crossing, by (1). Since the three positive gaps on either axis are \(h,k,h+k\), Fermat's theorem at exponent three forbids all three classes on one axis from agreeing. At most five of the nine gap pairs can have equal classes, so at most five of the eighteen readings can be exactly zero. A uniform saving for the occupation of those equal-class fibres is still needed. [Oriented class count](WholeSquareNinthFieldPair.md#intersection-and-discriminants-of-the-two-center-fields) · [Zero identity](../lean/WholeSquareRarityPacketGaps.lean)

## Local compatibility and the discrete remainder

Take a positive cyclic Latin table with three pairwise distinct cube symbols. In every packet the three products are pairwise distinct. This gives a positive distance from all eighteen zero-gap walls, persisting throughout an open real neighborhood. The zero-sum perturbation of a Latin table used in the fixed-sum local argument can be made arbitrarily small at the real place and any prescribed finite set of primes. It preserves positive distinctness for generic nonzero perturbation. Local cubeness persists because all starting symbols are nonzero and the cube map is locally open at their roots, also at three. The \(p\)-adic perturbation conditions and real complement can therefore hold together. Using a constant Latin cube table and a small nonzero perturbation gives the same local compatibility inside arbitrarily small sublevels, including the paired sublevels. These are statements about real values and prescribed local roots; the perturbations give no global rational roots. In particular finite-place tests and the real identities cannot alone force any small-gap threshold on every primitive square. [Fixed-sum local perturbation](common_sum_incidence.md#fixed-sum-local-tests)

For the one-gap event a sufficient discrete comparison would be
\[
 N_H^{\rm prim}(\mathcal E_t)\le K_H M_H(\mathcal E_t)+E_H,\qquad
 K_H H^{-3}\Psi(tH)=o(1),\qquad E_H=o(1),
\]
where \(M_H\) is the real mass in (4) and \(\Psi(v)=v^{1/12}\) for \(v\le1\), \(1+\log v\) for \(v\ge1\). No such arithmetic transfer is currently available. A comparison pursued via (5) needs to cover separately a lone signed cancellation, a small-weight or small-root paired crossing, the exact zero class fibres and the region where no gap is small. The bound \(5/4\) supplies a count only on the comparable paired family and still allows arbitrary occupied heights there. The real estimates and finite local compatibility give neither an upper bound on the conditioned integer occupation nor coverage of every primitive square by the paired family. [Previous integer transfer target](WholeSquareRarityRealBoundary.md#what-is-needed-on-the-discrete-shell) · [All-box baseline](WholeSquareDeterminantCount.md)

Lean checks the crossed factorization, exact maximum criterion, perpendicular index alignment, slice width, mixed-deficit transfer, single nonzero integer floor and equal-product identity. The volume integration, local perturbation application and asymptotic divisor counts are written arguments. [Pinned audit](../evidence/WholeSquareRarityPacketGaps.kernel.log)
