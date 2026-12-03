# The complement of the axial short-vector windows

For an axial cube gap write \(D=s^3d\) with \(d\) cube-free, and put \(\kappa=3^6\,12^{10}\). The new short-vector window is exactly
\[
  \kappa D^9\le d^{10}\quad\Longleftrightarrow\quad
  \kappa s^{27}\le d\quad\Longleftrightarrow\quad
  \kappa s^{30}\le D.
\]
A known cube divisor \(u^3\mid D\) suffices to close the window when \(D<\kappa u^{30}\), because \(u\mid s\). At \(D\asymp Z^3\), a scale of degree greater than \(1/10\) in the largest root \(Z\) closes the window. The previous all-axis secant budget tests upper bounds on products of the cube-free parts and on slope denominators. Its necessary conditions do not cap \(s\). [Window lemmas](../lean/WholeSquareAxialWindowComplement.lean) · [Earlier secant budget](WholeSquareAllAxisSecantBudget.md)

## Pruning the two additive triples

On either axis the adjacent and outer gaps have the form \(D_0,D_1,D_0+D_1\). After removing \(g=\gcd(D_0,D_1)\), the three quotients are pairwise coprime. Write \(s(a)\) for the largest integer whose cube divides \(a\). For an original gap \(g a\), the exact exponent of the pruned scale \(s(ga)/s(g)\) at \(p\) is
\[
  \left\lfloor\frac{v_p(a)}3\right\rfloor
  +\left\lfloor\frac{(v_p(g)\bmod 3)+(v_p(a)\bmod 3)}3\right\rfloor.
\]
The second term is zero or one and can occur on at most one gap on that axis at any prime. The three pruned scales are pairwise coprime. The overall gap gcd removes only the part shared by the two axial gcds. If one also removes the six root-strip contents, the earlier ledger gives \(s(D)=c_s q_s\) and \(q_s=k_s\prod_{t\perp s}c_t\). An all-unit prime hitting just one gap on an axis survives both the axial gcd and the strip-content pruning on that axis. [Valuation formula](../lean/WholeSquareAxialWindowComplement.lean) · [Axial gcd](../lean/WholeSquareCofactorContentSplit.lean) · [Strip-content ledger](../lean/WholeSquareIntegralTwistContent.lean)

For the product \(S_A\) of the three scales on an axis and its gap product \(\Delta_A\), three closed windows require \(\Delta_A<\kappa^3 S_A^{30}\). For six closed windows use the strict geometric floor \(Z^{40}<\Delta^3\), where \(\Delta\) is the product of all six gaps. With \(S=S_{
m vert}S_{
m horiz}\) this gives
\[
  Z^{40}<\kappa^{18}S^{90}.
\]
In particular, an independent bound \(S\le B Z^{4/9-\epsilon}\) forces at least one open window once \(Z^{90\epsilon}\ge \kappa^{18}B^{90}\). More generally, if any \(r\) windows close, the known \(600Z^4<\min(D)^3\) gives \(600^r Z^{4r}<\kappa^{3r}S^{90}\). A bound \(S\le B Z^\theta\) with \(90\theta<4r\) forces fewer than \(r\) closed windows at large height. After pruning the axial gcds, \(S=(s(g_{\rm vert})s(g_{\rm horiz}))^3\) times the product of the six pruned scales. [Aggregate inequality](../lean/WholeSquareAxialWindowComplement.lean) · [Whole-grid product floor](../lean/WholeSquareTransversalSumHeight.lean) · [Minimum gap floor](../lean/WholeSquareSharpAxialGap.lean)

## Three simultaneous retained crossings on primitive value grids

Use primes \(p_0=67,p_1=163,p_2=571\). Fix a positive \(e\) congruent to \(7,52,-21\) at these primes, respectively. A single CRT parameter \(r\) works on both axes with
\[
  m=e\prod_i p_i^{3k_i+1},\qquad
  x=r+Lm,\qquad y=r+8Lm,\qquad 0\le r<m,
\]
for any \(k_i\ge1\) and integer \(L\ge1\). The two gap triples are \((a,2a+e,3a+e)\) for \(a=x,y\). The parameter has residue one modulo \(e\). Each gap of index \(i\) has residue \(p_i^{3k_i}\) modulo \(p_i^{3k_i+1}\), by inverting its coefficient \(1,2,3\) at its assigned prime. Each triple is pairwise coprime and both axial gcds equal one. This prescribes an exact cubic depth on every gap even if the remaining prime factors also supply cubes. A separate CRT family with \(e=1\) and cube divisors \(n^3,(n+1)^3,(2n+1)^3\) directly gives two primitive triples with all six windows closed, for every positive multiple \(n\) of six. [CRT and exact depths](../lean/WholeSquareAxialWindowCrossing.lean) · [Direct failure of all six windows](../lean/WholeSquareAxialWindowComplement.lean)

Build the common integer value array by adding a base \(B\) and the two node lists \((0,x,3x+e)\) and \((0,y,3y+e)\). Choose \(B\) in \([Lm,(L+1)m)\), with residues \(1,1+e,1\) at the three marked primes. The arrays are positive and distinct since \(y>3x+e\). After permuting the two colliding rows and columns to endpoints at each prime, the repeated level is one and the three cube values read \(1,b^3,c^3\). They form an arithmetic progression in the residue field, with \((b,c)=(2,6),(3,6),(2,12)\), respectively. The middle repeated pair at \(163\) starts at node \(-e/2\) on both axes, which explains the shift in \(B\). The two remaining cases have repeated node zero.

At each marked prime the seed of integral local roots can be taken as
\[
  \begin{pmatrix}1&b&1\\ b&c&\zeta b\\ 1&\zeta b&\zeta\end{pmatrix}.
\]
The verified \(\zeta\) values are \(37,104,461\). All cells are units so simple-root Hensel lifting gives the nine simultaneous roots in each \(\mathbb Z_{p_i}\) of the **same integer value array**. Both determinants and all six affine minors are units. Each active gap has exactly one ordinary agreement and each of the two indicated ordinary minors receives depth \(3k_i\). The other minors are units. The step depth follows from the unit quadratic norm at an agreement. For a minor use \((bc-ad)Q(ad,bc)=HV\). The two marked boxes each contain exactly one active gap and their complementary norm is a unit. Permuting either set of labels changes determinant signs and permutes the affine minors up to sign, so it preserves unit status. The Desnanot–Jacobi identities hold on the full local matrices. The two marked ordinary cofactors form a partial matching, with unit Smith content. [Residue and cofactor audits](../lean/WholeSquareAxialWindowCrossing.lean) · [Full single-crossing lift and norm identities](../lean/WholeSquareAffineJointCollision.lean) · [Desnanot–Jacobi](../lean/WholeSquareAdjugateCofactorBudget.lean)

With \(P=\prod_i p_i^{3k_i}\), the exact contribution on the marked support is
\[
  E_{\rm mark}=C_{\rm mark}=P^2,\qquad U_{\rm mark}=N_{\rm mark}=1.
\]
Here \(E=CU\), \(C\) is the part covered by ordinary minors and perpendicular gap gcds, and \(N\) is the unused determinant numerator. A split prime meeting both axes is outside every eligible single-axis removal. Both determinant valuations vanish, so its entire two-gap depth survives in \(E\). The two ordinary minors already carry both copies of the depth. [Exact transfer on full grids](../lean/WholeSquareAxialWindowCrossing.lean) · [Cofactor cover](../lean/WholeSquareRectangleCofactorCover.lean)

Take the powers \(p_i^{k_i}\) between \(T\) and \(p_i T\) as \(T\) grows. Then \(m\asymp T^9\), all six gaps are \(\asymp m\), and the real positive root grid has \(Z^3\asymp m\) for fixed \(L\). All six windows close because \(T^{30}\) outgrows \(m\). Also \(E_{\rm mark}\asymp Z^6\). In the integer height comparison, \(Z>76 L e p_0p_1p_2\) suffices for \(P^2>4Z^4\) by \(Z^3\le38 L m\). The real roots and gaps stay in the separated comparable chamber and satisfy the minimum-gap floor for large \(T\). Each ordinary step receives at most one marked depth and each ordinary minor receives at most two, because a marked box at \(p_i\) uses exactly one gap of label \(i\). These costs have degree at most one and two, respectively. Any fixed multiplicative loss against the real capacities can be met by increasing the fixed \(L\). This enlarges every real step and ordinary minor by at least constant multiples of \(L^{1/3}\) and \(L^{2/3}\) relative to \(m\), uniformly for the displayed intervals. Affine and determinant costs at the three marked primes are zero. This construction couples the additive triples and the marked local cofactors with the same archimedean values. Its nine positive real roots need not be integral, and the construction prescribes no cofactor accounting outside the three marked places.

## The remaining full-grid estimate

The earlier five-family allocation is ruled out by the affine budgets on all shapes. Including the two-axis collision of the preceding audit, the symmetric boundary allocation instead has per-gap masses \(5/11\) from the three-distinct phase and \(13/22\) from the nontrivial repeated phase. Assigning cube-multiple depths to these two split families gives pruned scale exponents \(5/33\) and \(13/66\) on each gap. Either family by itself closes all six windows in the logarithmic allocation, even after pruning all axial gcds and strip contents. The allocation respects the nine ordinary minor degrees and the six recorded affine lower charges. It gives \(E\) exponent \(75/11\) and \(N\) exponent \(4/11\), hence \(E/N\) exponent \(71/11\). This last calculation concerns the degree and lower-charge constraints of the augmented profile. The exact primitive value family above gives a simultaneous certificate on the marked support. [All-shape exclusion](WholeSquareAdjugateShape.md) · [Augmented profile](WholeSquareAffineJointCollision.md) · [Per-entry scales and paid factor arithmetic](../lean/WholeSquareAxialWindowComplement.lean)

For a prospective full-grid cutoff \(E/N\ll Z^{4-\epsilon}\), a marked block with \(E_{\rm mark}\asymp Z^6\) and \(N_{\rm mark}=1\) requires a net contribution \(N_{\rm other}/E_{\rm other}\gg Z^{2+\epsilon}\) from the remaining places, or a full-grid constraint excluding such a marked block. The ordinary step and minor capacities, the two axis gcds, and the six affine unit tests allow the marked block. In this chamber \(\Delta\asymp Z^{18}\) and \(DK\ll Z^5\), so the identity \(E/N=\Delta/(DKR)\) requires \(R\gg Z^{9+\epsilon}\) for this cutoff. The entire depth in \(R\) must lie outside the marked places. A bound on the pruned product of scales as above would also force windows. Either approach needs a global restriction linking the nine **integral** cube roots to the remaining support. The previously checked local prime restrictions and the real shape estimates do not supply it.

Lean checks the window algebra, the valuation carry, the product lower bound, the closed-window additive family, both prime schedules and depth arithmetic, the three residue tables, the exact marked credit under the full-grid hypotheses, and the profile arithmetic. The Hensel assembly and the comparison of the real sizes are the written application of these declarations. [Pinned audit](../evidence/WholeSquareAxialWindowComplement.kernel.log)
