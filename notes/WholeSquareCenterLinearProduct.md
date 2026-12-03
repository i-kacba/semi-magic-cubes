# The ninth root and products of linear forms

Let \(c=x_{11}\) be the centre of a primitive integral root grid, let \(u_1,\ldots,u_8\) be the border roots and put \(Z=\max(c,u_1,\ldots,u_8)\). All nine roots are positive and distinct. A product of nine independent linear forms that uses the centre admits an unconditional all-place estimate \(P_{\mathrm{all}}\le 3^8 Z^{-2}\). For a **fixed** set of finite primes \(S_f\), the exact estimate needed by the Subspace Theorem is instead
\[
  C_{S_f}^{\,b}>E_{S_f}^{\,b}Z^a,\qquad a,b\in\mathbb Z_{>0}.
\tag{1}
\]
Here \(C_{S_f}\) retains split-prime parts of eight reduced quadratic norms, and \(E_{S_f}\) retains the parts of the centre and the eight rational differences outside \(S_f\). A uniform inequality (1) on full rational grids remains open.

The arithmetic starts with the additive cube-value model and the near misses in the literature audit. The new comparison takes place in the **root** coordinates and uses phases of the centre-to-border differences. It differs from products of cell forms in the five-dimensional cube-value space. [Literature audit](WholeSquareLiterature.md) · [Cube-value arrangement and its dependencies](WholeSquareArrangementHeight.md)

## Linear independence and the archimedean place

Use \(K=\mathbb Q(\zeta_3)\). At each place allow the first form \(X_c\) and eight forms \(X_c-\eta_i X_i\), independently choosing \(\eta_i\in\{1,\zeta_3,\zeta_3^2\}\). The inverse to the form map is \(X_c=L_c\), \(X_i=(L_c-L_i)/\eta_i\), so every selection is independent in dimension nine. In the cube-value space there are only five dimensions, and the nine cell forms satisfy rectangle dependencies. The root-space forms avoid that particular rank defect. At the complex place the minimizing phase is \(1\), by the reverse triangle inequality and positivity. The real contribution to the product is therefore
\[
 A=c\prod_i D_i,\qquad D_i=|c-u_i|.
\tag{2}
\]
There are no zero forms on a positive distinct grid in this family of bases.

All eight cube differences are prescribed by the border. With \(Y_{ij}=x_{ij}^3\), additivity gives
\[
 \Delta_{ij}:=Y_{11}-Y_{ij}
 =(Y_{10}-Y_{i0})+(Y_{01}-Y_{0j}).
\]
In particular each of the four adjacent comparisons is an axial difference also realized on the perimeter. The four diagonal comparisons use signed sums of two such differences. Each \(\Delta_{ij}\) is nonzero. This uses all eight entries of the border without assigning independent variables to the cube differences. [Independence, archimedean minimum and exact incidence](../lean/WholeSquareCenterLinearProduct.lean)

## Exact comparison at every finite place

For one pair write \(u=u_i\), \(g=\gcd(c,u)\), \(D=|c-u|\), and
\[
 B=(c/g)^2+(c/g)(u/g)+(u/g)^2.
\]
Use ordinary valuations above \(p\) with \(v(p)=1\) for the calculation. After grouping all places of \(K\) above the same rational prime, the normalized absolute values have total weight one. Thus the grouped contribution is \(p^{-\max_\eta v(c-\eta u)}\). The maximum equals
\[
 v_p(D)+
 \begin{cases}
 v_p(B),&p\equiv1\bmod3,\\
 0,&p=3\ \text{or}\ p\equiv2\bmod3.
 \end{cases}
\tag{3}
\]
To see this, remove the common \(p\)-power of \(c,u\). If the two remaining valuations differ, every phase gives valuation zero. For two units and \(p\ne3\), the three roots of unity have distinct reductions, so at most one factor has positive valuation. The product of the three factors is \(c^3-u^3\). The product of the two nonidentity factors, after removing common content, is \(B\). For \(p\equiv2\bmod3\), a nonidentity phase cannot equal the ratio of two rational units in the residue field, so the extra depth is zero. At \(3\), the nonidentity phases have \(v(1-\zeta_3)=1/2\). For the reduced units congruent modulo 3, the rational phase has valuation at least one, both other factors have valuation \(1/2\), and \(v_3(B)=1\). In all other cases \(v_3(B)=0\) and the maximum is still the rational-phase depth. This gives (3) including primes in the common content. [Exact factorization and maximum calculation](../lean/WholeSquareCenterLinearProduct.lean)

Write \(N_S\) for the part of a positive integer \(N\) supported on the rational primes of \(S\). Set
\[
 C_{S_f}=\prod_i (B_i)_{\{p\in S_f:p\equiv1\bmod3\}},\qquad
 E_{S_f}=A_{S_f^c}.
\]
Multiplying (3) and the centre form over \(S_f\), then including (2), gives the optimized unnormalized product
\[
 P_{S_f}=\frac{E_{S_f}}{C_{S_f}}.
\tag{4}
\]
For \(S_f\) containing all primes contributing to these integers, the numerator equals one. In particular
\[
 P_{\mathrm{all}}=\prod_i\frac{3^{v_3(B_i)}\gcd(c,u_i)^2}{c^2+cu_i+u_i^2}.
\]
Primitivity implies \(\prod_i\gcd(c,u_i)\mid c^7\). At each prime of \(c\), at least one border root is a unit. In the product of the eight raw norms, seven factors are at least \(c^2\) and the remaining factor is at least \(Z^2\), since it can be chosen at a maximum border entry. If the centre is maximal, any choice works. Therefore \(P_{\mathrm{all}}\le 3^8 Z^{-2}\). This upper bound uses only positivity, distinctness and primitivity, so it holds even for unrelated nine-tuples. For example \((1,n,\ldots,n^8)\), assigning one coordinate as centre, meets the variable-place analogue of (1) for every \(0<a/b<2\) and all sufficiently large integers \(n\). A nonzero linear form on this vector is a nonzero polynomial in \(n\), so no finite union of proper linear subspaces covers it. This disproves the variable-place analogue of this linear Subspace Theorem application in its ambient space. [Checked primitive norm budget, full-product bound and threshold](../lean/WholeSquareCenterLinearProduct.lean)

## What the actual approximation theorems require

In Evertse–Ferretti's formulation, \(S\) is a fixed finite set of places of one number field, and each \(v\in S\) has a fixed independent \(n\)-tuple of forms. The normalized product must be at most \(H(\mathbf x)^{-n-\epsilon}\). Here take the archimedean place and all places above \(S_f\). The primitive rational vector has finite sup norms one, and its archimedean sup norm is \(Z\), so the condition is precisely \(P_{S_f}\le Z^{-\epsilon}\). One can optimize phases at each of these places by taking the finite union over selections from the \(3^8\) possible bases. Equation (1) is the corresponding strict threshold for \(\epsilon=a/b\). The theorem supplies a finite union of proper subspaces for points satisfying this threshold. The quantitative result gives bounds on the number of subspaces under its stated fixed-system hypotheses. Coverage of the full grids and bounds on the points inside those subspaces are additional steps. With a single unchanged basis at every place, the unnormalized all-place product is one by the product formula. The power saving above comes from switching phases. The absolute version allows algebraic coordinate vectors over extensions while retaining the fixed ground field for the systems and a fixed finite set of places of that field. In Quang's moving-form statement the places remain fixed, the forms must have small height, and the points must be linearly nondegenerate over the field generated by their coefficient functions. A point-dependent exact zero from the centre ratio fails this last hypothesis. [Subspace Theorem and quantitative statement, Evertse–Ferretti §1.1 and Theorem 2.1](https://arxiv.org/html/1008.2340#S1) · [Moving forms, Quang Theorem 2.4](https://arxiv.org/abs/1610.08391)

The two-dimensional test also has a specific threshold. For a reduced pair \((m,n)\), \(n>0\), use \(m-\alpha n,n\) at infinity and coordinates \(m,n\) at \(S_f\). With a fixed real algebraic \(\alpha\), the raw product is
\[
 n^2|m/n-\alpha|\prod_{p\in S_f}|mn|_p.
\]
Thus the sufficient strict condition is that this quantity be less than \(\mathcal H(m/n)^{-\epsilon}\). For approximants near a fixed \(\alpha\), \(n\asymp\mathcal H(m/n)\), which recovers the usual exponent \(2+\epsilon\) in Ridout's weighted real error. Prescribing a fixed finite-place target \(\alpha_p\) with basis \(m-\alpha_p n,n\) replaces its factor by \(|n|_p^2|m/n-\alpha_p|_p\). Taking the supposed target from the border, for example \(\alpha=(Y_{11}/u_i^3)^{1/3}\), changes the target with the grid and may change its number field on partial grids. At a full grid \(\alpha=c/u_i\), the form is zero in a kernel depending on the point. In that two-coordinate system the coefficient height equals the point height, so equality supplies no small-moving-form argument. At the scale of the full root vector at least one of the eight targets has height \(\mathcal H(c/u_i)\ge Z^{1/8}\): the product of the eight heights is \(\prod_i\max(c,u_i)/\prod_i\gcd(c,u_i)\ge Z\). All eight coefficients cannot simultaneously be of sublinear logarithmic height. [Ridout, the \(p\)-adic generalization](https://doi.org/10.1112/S0025579300001339) · [Real factor identity](../lean/WholeSquareCenterLinearProduct.lean)

## Duplication coordinates and the partial-grid controls

The identity \(R_A=4x([2]Q)\) applies to a line with cube values \(A,B,C\). The expression \(R_A=(AB+AC-BC)^2/(ABC)\) is already rational when \(A,B,C\) are rational values. The point on the twist can be defined using \(f(A)=ABC\) as twist coefficient even when the centre root is irrational. In the common grid scale the two trace arrays have entries \(L_i+4Y_{ij}\) and \(M_j+4Y_{ij}\). Their differences and all rectangle dependencies therefore hold on the value model before ninth cubeness. A forced zero linear form from these identities holds on the whole model and has to be removed by restricting to its linear span. The field of the *individual* elliptic image can still distinguish actual ninth rationality, as the earlier trace-field criterion shows. The rational duplication coordinate by itself supplies no gain in (4). [Duplication, trace arrays and exact ninth-field criterion](WholeSquareShiftDisk.md#a-common-duplication-map-for-the-three-coordinate-traces)

On the known centre-missing family keep the four corners \((1,10;9,12)\), and let \(k^3-h^3=999,\ m^3-l^3=728\). The missing value is \(h^3+l^3-1\). Choose compact real intervals for \(h,l\) with the nine real roots pairwise separated by positive constants after normalization. Choose the certified starting pairs modulo \(73\) keeping the ninth value a noncube. For an arbitrary finite prime set \(S_f\), require in addition that both pairs stay in small \(p\)-adic neighborhoods of the starting pairs for \(p\in S_f\cup\{73\}\). This is compatible with unbounded rational pairs in the real intervals. On each elliptic cubic, an open subgroup of the compact group of local points has finite index, so a common arithmetic progression of multiples retains every specified local neighborhood. The real irrational rotation on that progression visits the chosen interval infinitely often. [Original family, real density and modulus 73](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large)

Clear the eight root denominators with \(D\). The positive real centre and all eight archimedean centre-to-border differences now have size \(\asymp D\). At each specified \(p\), the valuations of \(D\), the centre cube and all eight nonzero cube differences are fixed by taking the neighborhoods sufficiently small. In any extension pick a local cube root of the centre cube. All three of its phase factors against each border root are integral, so the valuation of any single phase factor is at most that of the corresponding cube difference. The finite-place part of the unnormalized product is consequently bounded above and below by positive constants. The total fixed-place product is of order \(D^9\). One may hold \(h\) fixed, so the original marker \(T\) stays fixed. Varying \(l\) gives distinct rational quotient values already in the lower middle cell and hence unbounded \(R\). One may also vary both pairs. This measures the cost before rationality of the centre is imposed.

For the all-large regime, the ellipse family has eight rational roots and an algebraic ninth root, with \(R\asymp Z^2\) and every \(T\asymp Z^3\) in absolute height. The missing cell there is southeast. The same nine-form comparison can mark that missing cell. The real leading root sizes there are distinct, and the lower bounds on the eight linear differences have the same order as the raw root sizes. For any fixed \(S_f\) one freezes the valuations of the nine cube values and the eight missing-cell cube differences by restricting the polynomial parameter to an arithmetic progression through a specialization with all these integers nonzero. This gives again a fixed-place product of order \(Z^9\), while the all-large height regime persists. For a proposed system on rational reciprocal trace coordinates, clear the fixed rational functions of the polynomial parameter to a coprime polynomial vector. Its integer gcd at specializations is bounded by an integral Bézout identity. Each nonzero restricted linear form is a polynomial over the fixed coefficient field, with bounded-below magnitude for large positive real parameters at each archimedean embedding. A progression freezes its valuations at the finite places. Such fixed systems also lack a power saving on this control unless a form vanishes identically on the curve, in which case that curve is already in its kernel. These tests use partial grids. They leave open a global consequence of requiring the last root to be rational. [Ellipse height and residue calculations](WholeSquareFibreHeight.md#the-branch-with-all-heights-growing)

## Coverage and verification

An absolute bound \(T\le T_0\) already gives a computable finite union of root hyperplanes \(bX_{10}-aX_{00}=0\). Enumerate reduced \(a>b>0\) with \(a^3\le T_0\), since the marked axial root ratio \(a/b\) has cubed height \(T\). If both \(R,T\) have absolute bounds, the existing height bridge gives a computable search box. An absolute bound on \(R\) alone gives a finite shape menu and ineffectively finite lifts by Faltings on the ordered fibres. In the unrestricted family the exact missing input for this application is a **single** finite \(S_f\) and a positive \(\epsilon\) forcing \(C_{S_f}>E_{S_f}Z^\epsilon\) on the points at issue, or a separately proved exceptional family. The all-place inequality supplies neither. [Height bridge](WholeSquareFibreHeight.md) · [Finiteness on fixed ordered fibres](WholeSquareRectangleTorus.md#height-cones-and-the-remaining-rational-lift)

The Lean module checks the independent form system, difference factorization, archimedean minimum, exact perimeter incidence, local maximum arithmetic, primitive norm inequality, full-product bound and both threshold calculations. The local valuation interpretation, ellipse and elliptic-group arguments, Subspace Theorem and Ridout are written inputs. All nine audited declarations passed in the original environment with the pinned Lean 4.33.1, Formal Conjectures and mathlib. Their axiom lists contain only subsets of `propext`, `Classical.choice`, and `Quot.sound`. [Lean](../lean/WholeSquareCenterLinearProduct.lean) · [Source SHA-256 and kernel output](../evidence/WholeSquareCenterLinearProduct.kernel.log)
