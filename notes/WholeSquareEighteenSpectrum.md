# The ten smallest height eigenvalues of the eighteen actual marks

Let \(Z\) be the largest root of a primitive full grid. Number the horizontal and vertical pair marks \(1,\ldots,18\) and use the fixed Mordell model \(E_1:Y^2=X^3-432\). Use \(q=3\widehat h\), let \(G\) be its real canonical Gram matrix, and write \(H=\operatorname{tr}G\), \(\lambda_1\ge\cdots\ge\lambda_{18}\) and \(T=\sum_{j=9}^{18}\lambda_j\). The normalization leaves \(T/H\) unchanged. The four marks incident to \(Z\) give \(H\ge\log Z-\frac43\log6\), and the eighteen positive endpoint ratios give \(H\le18\log Z+6\log3\le36\log Z\) for \(Z\ge2\). [Primitive scale](../lean/WholeSquareEighteenHeight.lean) · [Endpoint denominators](WholeSquareAxialDenominatorHeight.md)

## A lower bound from the actual rational group

Merge the six gap labels by their **oriented** class in \(\mathbf Q^\times/\mathbf Q^{\times3}\). For each resulting character \(\chi\), let \(d_\chi\ge3\) be its positive cube-free core and \(r_\chi\) the rank of the combined set of marks on that twist. On the fixed elliptic curve the real untwistings in distinct characters are orthogonal. Indeed over the Eisenstein field they are distinct eigencharacters modulo torsion, and the canonical Hermitian pairing is Galois invariant. Inverse characters remain orthogonal. Within a block one can transport every mark to the same rational \(E_{d_\chi}\) by dividing the original endpoints by their strip scales. Its rational rank equals the CM rank of the real marks. To see the equality, conjugate a CM relation over \(\mathbf Q(\zeta_3)\) modulo torsion and subtract, then split the two rational coefficient vectors. [Galois blocks](WholeSquareFullEllipticProduct.md#character-spaces-on-a-rational-grid) · [Core floor](../lean/WholeSquareAxialRelationGrid.lean) · [Rational group polarization](../lean/WholeSquareAxialPolarization.lean)

Suppose \(\sum_\chi r_\chi\ge9\). Form a list with \(r_\chi\) copies of
\[
 L(d_\chi)=\max\!\left(\tfrac13\log(4/3),\tfrac13(\log d_\chi-\log12)\right),
\]
and let \(\ell_9\) be its ninth largest entry. Then
\[
 \frac{T}{H}\ \ge\ \frac{1}{3^{18}}\left(\frac{\ell_9}{H}\right)^9.
 \tag{1}
\]
Choose nine *coordinate marks* by picking independent points in each selected merged block. For every nonzero integral vector of coefficients the resulting mark combination has a nonzero component on a selected rational twist. The pinned lower bound on **every** nonzero rational point of that twist gives squared length at least \(\ell_9\), including combinations with nonintegral Fermat coordinates. Real positive definiteness on the span follows from the Mordell–Weil height theorem and the direct sum across distinct characters. The nine marks generate a Euclidean lattice of covolume \(\sqrt{\det G_9}\). Open balls of radius \(\sqrt{\ell_9}/2\) give disjoint interiors modulo the lattice. Such a ball contains an open cube of side \(\sqrt{\ell_9}/3\), giving \(\det G_9\ge\ell_9^9/3^{18}\). The other eight eigenvalues of \(G_9\) are at most \(H\), so its least eigenvalue is at least \(\det G_9/H^8\). Interlacing puts this least eigenvalue below \(\lambda_9\le T\). [Rational height floor](../lean/WholeSquareAxialRelationBudget.lean) · [Integral block and spectral transfers](../lean/WholeSquareEighteenSpectrum.lean)

For fixed \(\eta>0\), if
\[
 \sum_{\log d_\chi\ge\eta\log Z} r_\chi\ge9,
\]
then for sufficiently large \(Z\) one has \(T/H\ge3^{-18}(\eta/216)^9\). In particular an \(o(H)\) assertion on an unbounded sequence would force this sum to be at most eight eventually for *each* \(\eta>0\). When each unmerged packet has rank three, at most two characters may pass that core threshold, and the two merged ranks must have sum at most eight. Distinct gap labels of small core may share the same small character. These restrictions give a uniform lower bound on a specified stratum of actual grids. They do not establish that the stratum contains an unbounded sequence. When \(\ell_9=o(\log Z)\), the lower bound (1) gives no positive limiting fraction. The fixed-class-pair theorem controls a fixed menu of eligible inequivalent classes, while the high-ratio estimate counts grids without giving a height cutoff. [Fixed-class finiteness](WholeSquareTwistCoupling.md) · [High-ratio sparsity](WholeSquareAxialDenominatorHeight.md#uniform-sparsity-in-the-rational-high-ratio-branch)

## The signed entries that would have to cancel

There is a finite arithmetic criterion for a vanishing tail on any sequence of actual grids with \(Z\to\infty\). On the diagonal of an \(18\times18\) matrix \(A\) use \(\log(y/\gcd(x,y))\) for a marked pair \(0<x<y\). This is the exact primitive endpoint height, with the full Fermat-coordinate denominator \(m_s/\gcd(x,y)\) at \(D_s=d_sm_s^3\). Use zero between distinct characters. In a common character put both pairs on a common positive gap \(D\) and clear denominators jointly. For two distinct marks use
\[
 A_{ij}=\tfrac18\left(3\log(N_+/N_-)-\log(C_+/C_-)\right),
 \qquad C_\pm=\gcd(N_\pm^3,D^2e^6).
 \tag{2}
\]
Here \(e\) is the difference of the root steps and \(N_\pm\) are the exact secant numerators. For coincident marks use their endpoint height. Equation (2) uses the *difference* of the two heights of the cubed abscissa on \(E_1\). The fixed-model comparison gives \(G=A+O(1)\) entrywise with an absolute constant. The exact parallelogram law and bounded comparisons determine the **sum** of those two abscissa heights up to an absolute error. They retain the signed quotient in (2). [Exact common-gap secants, prime allocation and absolute error](WholeSquarePairSecantGram.md) · [Abscissa limit and parallelogram](../lean/WholeSquareAxialPolarization.lean)

Let \(J\) range over the nine-element index subsets. The criterion is
\[
       T=o(H)
 \quad\Longleftrightarrow\quad
       \max_J|\det A_J|=o((\log Z)^9).
 \tag{3}
\]
For \(G/H\), the sum of its principal nine-minors is the ninth elementary symmetric function \(e_9\) of the normalized eigenvalues. All minors are nonnegative. The summand given by the nine largest eigenvalues is at least \((T/(10H))^9\). Every nine-fold product includes at least one factor from the tail, and the other factors are at most one, so \(e_9\le {18\choose9}T/H\). The bounded entry errors leave the normalized minors unchanged up to \(O(1/H)\) by the determinant expansion and the trace bound on entries of \(G/H\). This gives (3) without varying valuations independently or changing the marked group. It isolates the small-core branch as well. A sufficient estimate must control simultaneous signed expressions from the same rational cells in these minors. Bounds on individual endpoint denominators and the products \(C_+C_-\) leave that estimate open.

There is an equivalent criterion using short rational group elements. For each independent selection \(J\) of nine marks let \(\sigma_J\) be the least nonzero squared length in their integer span, and let \(\sigma=\max_J\sigma_J\), or zero if there is no such selection. Orthogonality means the minimum is attained by a combination within a single character among the chosen marks. The packing proof with \(\ell=\sigma_J\) gives \(\sigma/H\le9(T/H)^{1/9}\). Conversely the coefficient vector of a shortest combination has Euclidean norm at least one, so its Rayleigh quotient bounds the least eigenvalue of \(G_J\) above by \(\sigma_J\). Thus every principal nine-minor is at most \(H^8\sigma\), and the \(e_9\) estimate gives \(T/H\le10({18\choose9}\sigma/H)^{1/9}\). In particular \(\sigma=o(H)\) is equivalent to (3). A combination of height \(q(R)=o(H)\) on a rational core twist has small *actual coordinates*. Write it as \(b^3-a^3=d_\chi\gamma^3\) with \(\gamma>0\) and \(\gcd(a,b,\gamma)=1\) on the Fermat model. Cube-freeness gives \(\gcd(a,b)=1\). The primitive endpoint height \(U=\max(|a|,|b|)\) satisfies \(\log U=q(R)+O(1)\), and \(d_\chi\gamma^3\le2U^3\). All three coordinates and the core are then \(Z^{o(1)}\). Thus an estimate providing such a combination in **every** independent selection of nine would suffice. The coefficient sizes and existence of the short combinations are separate from computing the eighteen original denominators. [Endpoint height and group law](../lean/WholeSquareAxialPolarization.lean)

## All degeneration orders on a fixed curve of the root locus

Let \(C\) be the smooth projective normalization of an irreducible fixed curve of the **projective nine-root variety** meeting the physical chart. Its nine root ratios are already meromorphic functions on \(C\). On a component \(\widetilde C\) of the normalized gap-root cover let \(f_i:\widetilde C\to E_1\) be the eighteen maps, using the branch giving the actual lift at physical points under consideration. Use any nonconstant \(t:\widetilde C\to\mathbf P^1\) of degree \(b\). For any map \(f\) set
\[
 p(f)=\deg\operatorname{div}_\infty(X(f)^3)
     =6\deg f^*(O)
\]
for a nonconstant map, and set \(p(f)=0\) for a constant map, including the constant map to \(O\). The complete matrix of slopes for \(q\) is
\[
 M_{ii}=\frac{p(f_i)}{2b},\qquad
 M_{ij}=\frac{p(f_i+f_j)-p(f_i-f_j)}{8b}.
 \tag{4}
\]
Indeed \(X^3\) has pole order six at \(O\). On the fixed \(E_1\), \(q=\frac12 h(X^3)+O(1)\), and a height of a degree-zero divisor of the fixed \(\widetilde C\) is \(O(\sqrt{1+h(t)})\) by the Jacobian pairing and Cauchy–Schwarz. This gives
\[
       G(P)=h(t(P))M+O\bigl(\sqrt{1+h(t(P))}\bigr)
 \tag{5}
\]
entrywise, uniformly in specialization on this fixed curve. No bound uniform over different curves follows from (5). [Degree-zero comparison](WholeSquareTieDemjanenko.md#degree-matrix-and-its-exceptions)

The orders in (4) admit the following exact evaluation on the normalization.

- For the endpoint ratio \([x:y]\) the reduced homogeneous cubed-abscissa forms are \([1728(x^2+xy+y^2):(y-x)^2]\). They have no common projective zero in characteristic zero. In a local primitive representative the pole order is \(2\,\operatorname{ord}(y-x)\) when \(y=x\) in the residue field, and zero otherwise. The total is twice the degree of the endpoint-ratio map.
- Whenever the two maps have the same generic gap character, set the two gaps equal by a meromorphic common-gap rescaling over the curve's geometric function field. For generic distinct and nonopposite maps the secant formulas give the pole order at **every** place \(v\) as
  \[
       \max(0,\,2v(D)+6v(e)-3v(N_\pm)).
  \]
  This computes the order also at simultaneous zeros, intersections where all the chosen coordinates have a common pole, and places with no cell or gap zero but with \(f_i\pm f_j=O\). A further common rescaling adds \((4k,3k,k)\) to the orders of \((N_\pm,D,e)\) and leaves the expression unchanged. If \(f_i=\pm f_j\) identically, one sign gives the constant identity and the other gives doubling up to sign. Use \(p(2f_i)=4p(f_i)\), including constant maps.
- In general evaluate \(f_i\pm f_j\) as morphisms to the fixed elliptic curve. At a place where the resulting map reaches \(O\), its cubed-abscissa pole order is six times the positive order of its pulled-back uniformizer at \(O\). It is zero at all other places. For different generic characters the **total** mixed degree is zero. Galois deck transformations preserve the Hermitian degree pairing and act on each map modulo constant maps by its CM character. This applies on the gap cover of the actual root curve, even if some generic characters merge or separate after arithmetic specialization. The specialization Gram matrix always uses the specialized characters.

The same order rules apply to a prime divisor on a smooth model of the full root cover by using the discrete valuation at its generic point. For example, a generic cell zero with nonzero marked gap contributes no diagonal pole. At a generic marked-gap zero with unit endpoints, a sheet with \(y/x=1\) in the residue field has \(v(y-x)=v(D)\) because \(x^2+xy+y^2\) is a unit. The cubed-abscissa pole then has order \(2v(D)\), equal to six on the generically triply ramified gap cover. The other phase sheets have no diagonal pole there. The reduced-form rule applies at places over intersections and at infinity even when the pivot normalization has poles. The slopes count whole pullbacks, including secant contacts inside the chart and all cancellations at degenerations. Orders along only the generic additive cell and gap hyperplanes omit that divisor data. A local signed difference of pole orders is not a global logarithmic height slope. [Secant identities](../lean/WholeSquarePairSecantGram.lean) · [Reduced forms and pole-order algebra](../lean/WholeSquareEighteenSpectrum.lean)

## Curve dichotomy and remaining arithmetic

The nullspace of \(M\) is the real span of integral combinations \(\sum a_i f_i\) that are constant on \(\widetilde C\). To see this, on integral vectors the quadratic form is \(3/b\) times the degree of the corresponding elliptic pullback of \(O\), by the degree parallelogram identity. It is zero exactly for constant combinations. The matrix is positive semidefinite by density of rational vectors, and has rational entries by (4), so its real nullspace has a rational basis. If \(\operatorname{rank}M\le8\), a ten-dimensional subspace spanned by constant integral combinations has bounded projected canonical trace along the curve. Use a fixed basis of this subspace and its fixed change to an orthonormal basis. The minimum over rank-ten orthogonal projections gives \(T=O(1)\).

In this case the curve's image lies in a translate of a subgroup of dimension at most eight, by taking connected common kernels of ten independent integer rows. The image is a curve by recovery of the cell ratios. It is therefore within the index-ten anomalous locus, since a curve in such a translate satisfies the defining dimension inequality. A curve meeting \(W^{\mathrm{oa},[10]}\) has \(\operatorname{rank}M\ge9\). Along unbounded-height specializations of that fixed curve the ratio \(T/H\) converges to the strictly positive ratio of the tail to the trace of \(M\), by (5) and continuity of eigenvalues. The degeneration calculation forces a positive fraction **if** that curve carries unbounded physical points. An irreducible curve of the projective root variety with infinitely many rational points descends to \(\mathbf Q\), since a distinct conjugate would have finite intersection with it. Its normalization has genus zero or genus one by Faltings applied to the root curve itself. Outside the finitely many singular points the rational points lift, so the genus-zero case has a rational parametrization and the genus-one case has positive rational Mordell–Weil rank. Arithmetic control on these curves and on sequences escaping every fixed finite union of curves remains open. [Index-ten open and recovery](WholeSquareEighteenHeight.md)

To finish the high-rank branch on the index-ten open by the proposed method, one needs an arithmetic bound strictly below Habegger's fixed cone threshold, or a classification and height bound for its complement. For the proposed stronger \(o(H)\) route, (1) requires a bound on the ninth ranked core, and (3) still requires simultaneous cancellation of the signed secant expressions wherever the ranked-core test is small. A proof using fixed-curve slopes would also have to rule out unbounded rational specializations on the curves with positive tail and provide uniform control as curves vary. The actual anomalous loci at the eligible indices still need their own height argument. Positive degree slopes and the ranked-core lower bound give no assertion about existence of a physical full grid.

Lean checks integral energies and their rational twist floor, the normalized abscissa polarization error, the diagonal forms and invariant reduced pole-order expression, and the numerical transfer from packing and interlacing. The height theorem on a fixed curve, degree pairing and its Galois interpretation, Mordell–Weil positivity over number fields, packing, interlacing, determinant criterion, Faltings and Habegger are written inputs or deductions. [Lean](../lean/WholeSquareEighteenSpectrum.lean) · [Pinned audit](../evidence/WholeSquareEighteenSpectrum.kernel.log)
