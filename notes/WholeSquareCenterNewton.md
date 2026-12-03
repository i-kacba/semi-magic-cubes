# Nine Newton forms with a positive center

Let \(g\) be a sorted positive full grid. Set \(a=g_{00}\), \(Z=g_{22}\), \(t=(a/Z)^3\), and \(\rho_{ij}=(g_{ij}^3-a^3)/(Z^3-a^3)\). The \(\rho_{ij}\) are distinct, with endpoints zero and one. They satisfy the additive identities since the nine cube values do. At \(D=1\), where \(D\) is the gcd of the integer root differences from \(a\), the full root vector is primitive and has projective multiplicative height \(Z\).

## The exact \(76/85\) threshold

Use the eight nodes \(\lambda_i=(1-\rho_i)/\rho_i\) for the cells other than the least root, with the maximum cell at index zero. Thus \(\lambda_0=0\). Put \(\alpha_i=\rho_i^{1/3}\) and \(Y_i=g_i/\alpha_i\). Then \(Y_i=Z(1+t\lambda_i)^{1/3}\). For the order-\(j\) Newton form take the divided difference of \(Y\) on the first \(j+1\) nodes, multiplied by its leading denominator \(\prod_{i<j}(\lambda_j-\lambda_i)\). Call this scaled form \(N_j\). Its coefficient at \(Y_j\) is one and later coordinates are absent. In the actual root coordinates its coefficient at \(g_j\) is \(1/\alpha_j\ge1\). Together with \(a\), the eight triangular forms are independent and every coefficient sup norm is at least one.

The divided-difference mean value identity is checked for any order in Lean. Lagrange interpolation matches all the prescribed values, and repeated Rolle gives equality of the order-\(j\) derivatives somewhere in the node interval. The interpolating polynomial's order-\(j\) derivative is \(j!\) times the barycentric divided difference. Applied to the positive cube root this gives the order-\(j\) bound with
\[
 P_0=1,\qquad P_{j+1}=P_j(1/3-j),\qquad C_m=\prod_{j=0}^m |P_j|/j!.
\]
If all nodes lie in \([0,M]\), the derivative factor \((1+t\lambda)^{1/3-j}\) is at most one for \(j\ge1\). The leading denominator contributes at most \(M^j\). There is no lower separation requirement between real nodes. The resulting exact bound is
\[
  \frac{a\prod_{j=0}^7 |N_j|}{Z^9}
  \ \le\ C_7 M^{28}\frac{a^{85}}{Z^{85}} .
\]
This also bounds the projective archimedean product. Lean checks the strict margin \(<Z^{-(9+\delta)}\) under \(C_7M^{28}a^{85}<Z^{76-\delta}\). The theorem also accepts \(a\le Z^{76/85-\epsilon}\) and the explicit budget \(C_7 M^{28}<Z^{85\epsilon-\delta}\). A fixed lower bound on the positive \(\rho_i\) supplies a fixed \(M\), so any \(0<\delta<85\epsilon\) works at sufficiently large \(Z\). This is the real input to a Subspace Theorem application. The fixed field and arithmetic hypotheses for moving coefficients are separate. [Earlier moving-target calculation](WholeSquareCenterSimultaneous.md#heights-and-the-moving-target-hypotheses)

## Expansion about a positive value

Let \(0<c\le1\) and put \(\tau=t-c\). Now all nine nodes and normalized values are available:
\[
 \beta_i^3=\rho_i+(1-\rho_i)c,\qquad
 \mu_i=\frac{1-\rho_i}{\rho_i+(1-\rho_i)c},\qquad
 Y_i=g_i/\beta_i=Z(1+\mu_i\tau)^{1/3}.
\]
The maximum starts at node zero and the least root ends at node \(1/c\). All nodes are distinct and in \([0,1/c]\). Choosing \(c\) as a function of the three independent shape coordinates makes \(t=c\) a candidate surface in the four real parameters, and \(|t-c|\) measures the vertical displacement at the given shape. The exact model holds with either sign of \(\tau\).

If \(|\tau|\le c/2\), the bases \(1+\mu\tau\) on the whole node interval are at least \(1/2\). The derivative factor \((1+\mu\tau)^{1/3-j}\) for \(1\le j\le8\) is at most \(256\). The same leading-denominator scaling gives diagonal coefficient \(1/\beta_i\ge1\) on the physical roots. The upper bound from the nine orders \(0,\ldots,8\) is
\[
  \frac{\prod_{j=0}^8 |N_j|}{Z^9}\ \le\
    C_8\,256^8 (|\tau|/c)^{36}. \tag{1}
\]
For \(c\) bounded below, a power-saving input is \(0<|\tau|/c\le Z^{-1/4-\epsilon}\) with fixed \(\epsilon>0\). The exponent is \(36\) because the least root is now an order-eight Newton coordinate. The mean value formula also shows that the last form is nonzero for \(\tau\ne0\), with
\[
 |N_8|\ \le\ C_* Z (|\tau|/c)^8,\qquad C_*=256\,|P_8|/8!.
 \tag{2}
\]
Equations (1) and (2) are checked in Lean on an arbitrary full grid.

## Rational centers and a finite covering

Suppose \(c\) and all nine \(\beta_i\) are rational. For \(0<c<1\) the \(\beta_i\) themselves form a normalized positive full rational grid with the same shape. This follows by cubing from \(\beta_i^3=c+(1-c)\rho_i\), and includes all ordering and distinctness. Taking \(c=t\) recovers the original point and gives exact linear degeneracy in the eight higher forms.

For a distinct rational center, all coefficients of \(N_8\) on the physical roots are rational. Let \(d\ne0\) rescale them to primitive integer coefficients, and let \(H_8=|d|\|N_8\|_\infty\) denote their projective coefficient height (the norm here is the sup norm of the coefficients). Because the vector of physical roots is integral and the form is nonzero at it, \(|d N_8(g)|\ge1\). The leading coefficient makes \(\|N_8\|_\infty\ge1\). The exact necessary bound following from (2) is
\[
  1\le H_8 C_* Z (|\tau|/c)^8 . \tag{3}
\]
With the real input above this forces \(h(N_8)=\log H_8\ge(1+8\epsilon)\log Z-\log C_*\). Thus rational centers cannot meet both the sufficient power-distance requirement and the small moving-coefficient heights. The Lean lemma takes the integer value after rescaling as a certificate and proves (3). More generally any nine nonvanishing rational forms on a primitive integer vector give normalized real product at least \(Z^{-9}/\prod_i H_i\), so subpower rational coefficient heights alone cannot supply the stricter Subspace Theorem exponent.

A compact interior box of positive real profiles contains an interval in \(t\) at each shape in a smaller open shape box. Fix any such shape. A finite list of proposed positive centers leaves some interior \(t\) at positive distance from all its entries, which is checked in Lean. More generally a finite union of proper closed nowhere-dense walls or curves leaves an open set at positive distance from that union locally. A finite list of shrinking power neighborhoods therefore cannot cover the real interior. Even allowing a moving menu with rational \(c\) of height at most \(B=Z^{o(1)}\) provides at most \(O(B^2)\) centers. Intervals of radius \(O(Z^{-\gamma})\), \(\gamma>0\) fixed, around them cover a total length \(Z^{-\gamma+o(1)}\). These real coverage arguments allow the three shape parameters to vary. They do not assert the existence of an escaping sequence of integral grids.

## The remaining arithmetic input

For \(c<1\), put \(\nu_i=\beta_i^{-3}-1\), so \(\mu_i=\nu_i/(1-c)\). The leading-denominator scaling cancels this common change of the nodes. If \(b_i^{(j)}\) are the coefficients of row \(j\) in the physical roots, the barycentric formula gives \(b_1^{(1)}/b_0^{(1)}=-1/\beta_1\). For \(j\ge2\) it also gives
\[
  \frac{b_1^{(j)}/b_0^{(j)}}{b_1^{(j-1)}/b_0^{(j-1)}}=
       -\frac{\nu_j}{\nu_1-\nu_j}.
\]
The right side is a fractional linear coordinate for \(\nu_j\), since \(\nu_1>0\). After recovering \(\nu_j\), the ratio \(b_0^{(j)}/b_j^{(j)}\) recovers \(\beta_j\) by division by the known nonzero product of node differences and nodes. Thus the projective coefficients and the \(\beta_i\) determine each other by fixed rational operations. The least-root value recovers \(c\), and then \(\rho_i=(\beta_i^3-c)/(1-c)\). In the strict positive center range, a fixed coefficient field and subpower coefficient heights are equivalent to those conditions for the center roots. This includes varying and arbitrarily close nodes, with distinctness at every point.

For algebraic centers the nonzero integer-value bound is replaced by a field norm bound with a degree cost. The rational obstruction (3) then no longer excludes the full range of fixed fields. A sufficient moving-target input for the real comparable-anchor sector is the following. On each proposed escaping sequence, find an infinite subsequence and a center \(c\) at each point with \(c\) bounded below, \(0<|t-c|/c\le Z^{-1/4-\epsilon}\), and all \(\rho_i,c,\beta_i\) of logarithmic height \(o(\log Z)\) in one fixed number field. Use the fixed set of archimedean places and the corresponding conjugate bases. The root vector is linearly nondegenerate over the coefficient-function field in this sector. To see it, expand each normalized coordinate as \(\beta_i(1+\mu_i\tau)^{1/3}\) through degree eight. A putative relation has small-height coefficients, so a first nonzero Taylor coefficient has absolute value at least \(Z^{-o(1)}\) at the chosen embedding. The remaining terms after dividing by its power of \(\tau\) are \(O(Z^{o(1)}|\tau|)\). All nine coefficients must vanish, and the matrix of powers of the nine distinct \(\mu_i\), of orders zero through eight, is invertible. This contradicts a nontrivial relation on a coherent subsequence. The moving-target theorem with (1) would then give qualitative finiteness on that sector. Coincident centers require a separate arithmetic classification.

The missing statement is power-scale concentration of the actual integral profiles at such small-height noncoincident algebraic centers, or another arithmetic bound on the complement. The real equations and finiteness of a proposed family of walls alone give no such concentration. The moving-target conclusion, the coefficient-height count and the real wall argument beyond the interval lemma are written arguments. [Ru–Vojta moving targets as stated in Quang, Theorem 2.4](https://arxiv.org/html/1610.08391) · [Lean](../lean/WholeSquareCenterNewton.lean) · [Pinned audit](../evidence/WholeSquareCenterNewton.kernel.log)
