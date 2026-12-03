# Same-axis Néron–Tate pairings on an additive cube grid

## Result (PROVEN)

Let \(M_{ij}=P_i-Q_j=c_{ij}^3\), let \(D\ne0\) be the grid discriminant, and write \(Z=(4u,4L)\), \(Z'=(4u',4L')\) for two cell points on the same axis of \(E:y^2=x^3+16D\). The root product \(u\) uses the four arms of its cell. Write \(A,B,T\) for the two cell values and the third value on their axis, and put \(G=T(B-A)\). Assume initially that \(u,u'\) and \(G\) are nonzero. The sign order is \(L-L'=2G\). Use \(\widehat h\sim h(x)/2\) and \(\langle Z,Z\rangle=\widehat h(Z)\).

At \(p\ge5\), write \(V=v_p(D)\), \(r=v_p(u)\), \(r'=v_p(u')\), \(h=(V-3r)^+/6\), \(h'=(V-3r')^+/6\), and \(m=\min(r,r')\). In units of \(\log p\) put
\[
 b_p=
 \begin{cases}
 0,&h\ne h',\\
 \big(v_p(G)+V/2-3m-3h\big)^+,&h=h'.
 \end{cases}
\]
If \(b_p>0\), then \(r=r'\) and \(u/u'\bmod p\) is a cube root of unity. The local pairing coefficient is \(-2b_p/3\) if \(u/u'\equiv1\bmod p\) and \(+b_p/3\) otherwise. Call the two cases types \(1\) and \(\omega\), respectively. Let \(B_1,B_\omega\) be the sums of \(b_p\log p\) by type over \(p\ge5\). Then
\[
 \boxed{\quad
 2\langle Z,Z'\rangle=-\tfrac23 B_1+\tfrac13 B_\omega
                   +A_2+A_3+A_\infty+\mathcal R,\qquad
 -0.695<\mathcal R<0.592.
 \quad}                                                     \tag{1}
\]
The common depth \(K\) cancels from (1). The coefficient convention \((-2,+1)\) uses \(b_p/3\) as excess. Primes of bad reduction \(p\ge5\) use the same formula, including when \(p\mid d\) for the sixth-power-free \(d\) with \(D/d\) a sixth power.

The following definitions make (1) exact, including at the three exceptional places. Put \(\omega^2+\omega+1=0\) and
\[
 N_\zeta=(u^2+\zeta uu'+\zeta^2u'^2)^2-(u+\zeta u')G^2,\qquad
 t_\zeta=\frac{4N_\zeta^3}{DG^6}.
\]
At 2 and 3 use the unique place of \(\mathbb Q(\omega)\) over \(p\), with \(v_p(p)=1\) and \(v_p(N_\omega)=\frac12 v_p(\mathrm N_{\mathbb Q(\omega)/\mathbb Q}N_\omega)\). With \(v_p(0)=+\infty\), put
\[
 A_p=\frac{\log p}{9}
 \left[\big(V+6v_p(G)-v_p(4)-3v_p(N_\omega)\big)^+
       -\big(V+6v_p(G)-v_p(4)-3v_p(N_1)\big)^+\right]\quad(p=2,3),
 \qquad
 A_\infty=\frac19\log\frac{\max(1,|t_\omega|)}{\max(1,|t_1|)} .     \tag{2}
\]
The bounded remainder is
\[
 \mathcal R=\tfrac23\big(\Xi_2(t_\omega)-\Xi_2(t_1)
                +\Xi_3(t_\omega)-\Xi_3(t_1)
                +\Xi_{\mathbb C}(t_\omega)-\Xi_{\mathbb R}(t_1)\big),       \tag{3}
\]
with explicit convergent corrections in §2. For positive grids, §4 gives a nonnegative elementary real excess \(b_\infty\) such that replacing \(A_\infty\) by \(-2b_\infty/3\) adds at most \(2\log(33)/3\) to the absolute error. All depths and errors are invariant under rescaling the Weierstrass model.

**CHECKED.** The exact formula agrees with PARI within \(6.63\cdot10^{-72}\) on all 1,596 archived same-axis pairs and eight new rational crosses. A separate rational polarization agrees within \(1.24\cdot10^{-71}\). Both finite types occur with zero depth, positive depth and \(p\mid d\). A full real cubic control checks all 45 entries, within \(8.33\cdot10^{-72}\) on the diagonal and \(5.97\cdot10^{-72}\) on twice the off-diagonal entries. Section 7 records the controls and replay.

## 1. Grid identities and an intrinsic form (PROVEN)

Write \(S=\sum P_i-\sum Q_j\) and \(D=(e_2(P)-e_2(Q))^2-4S(\prod P_i-\prod Q_j)\). If \(B_{ij}\) and \(C_{ij}\) are the products of the two row and two column arms in cell values, then \(L_{ij}=B_{ij}+C_{ij}-SM_{ij}\) and \(L_{ij}^2=D+4u_{ij}^3\). For a same-row pair put \(r_0,s_0=P_k-P_i\) for the other two rows. For a same-column pair take \(r_0,s_0=Q_j-Q_l\) for the other two columns. In either case
\[
 L=r_0s_0-AB+G,\qquad L'=r_0s_0-AB-G,\qquad
 u^3-u'^3=(r_0s_0-AB)G .                                      \tag{4}
\]
For example, the rows along a chosen row read \((A,B,T)\), \((A+r_0,B+r_0,T+r_0)\), and \((A+s_0,B+s_0,T+s_0)\). Here \(S=A+B+T+r_0+s_0\) and \(L=BT+(A+r_0)(A+s_0)-SA\). Expansion gives (4). Transposing the grid preserves \(S,D,L,u\), using \((-Q,-P)\) in place of \((P,Q)\). Thus \(v_p(G)=3v_p(c_{\rm third})+v_p(B-A)\) is read directly from the third root and the gap between the parallel lines. [Grid identities](../kill/REPORT.md#1-the-nine-points)

Write \([\zeta](x,y)=(\zeta x,y)\) and \(R_\zeta=Z-[\zeta]Z'\). The slope for \(R_\zeta\) can be written \(2(u^2+\zeta uu'+\zeta^2u'^2)/G\). For unequal abscissae this is \( (y+y')/(x-\zeta x')\) after using the curve equation. For equal abscissae, \(L'=-L\) and \(G=L\ne0\), so the same expression is the tangent slope. The abscissa of \(R_\zeta\) is \(4N_\zeta/G^2\), and \(t_\zeta=t(R_\zeta)=x(R_\zeta)^3/(16D)\).

Intrinsically the formula works on any \(y^2=x^3+B_0\), \(B_0\ne0\), using \(t=x^3/B_0\). Replace \(G\) in the slope by ordinates via
\[
 x(P-[\zeta]Q)
 = \left(\frac{x(P)^2+\zeta x(P)x(Q)+\zeta^2x(Q)^2}{y(P)-y(Q)}\right)^2
    -x(P)-\zeta x(Q)
\]
when \(y(P)\ne y(Q)\). If the ordinates agree, evaluate \(P-[\zeta]Q\) by the group law. More generally put \(e_v(R)=\frac16\log^+|t(R)|_v\) for finite points. The all-place local contribution is
\[
 \mathcal A_v=\frac{e_v(R_\omega)+e_v(R_{\omega^2})-2e_v(R_1)}{3}.          \tag{5}
\]
Sum over \(\mathbb Q(\omega)\) with absolute local weights, or over a field containing the points and \(\omega\). If a difference is \(O\), then \(P=[\zeta]Q\) for some \(\zeta\). The value of \(2\langle P,Q\rangle\) is \(2\widehat h(Q)\) for \(P=Q\) and \(-\widehat h(Q)\) for \(P=[\omega^{\pm1}]Q\). A point with \(x=0\) is 3-torsion and its pairings are zero. In a rational grid \(G=0\) means either the third cell value is zero and both abscissae vanish, or the two parallel lines coincide and the marks agree. These conventions also cover grids with signed or zero cell values and repeated rows or columns, provided \(D\ne0\). For a grid of nonzero rational values with all nine \(u\) rational, all the \(M_{ij}\) are rational cubes. In \(\mathbb Q^\times/\mathbb Q^{\times 3}\) the arm-product equations have the invertible matrix in §5.

## 2. Exact corrections and bounds (PROVEN)

The endomorphisms \(1+[\omega]+[\omega^2]\) sum to zero. Expand the three heights to obtain
\[
 2\langle Z,Z'\rangle
 =\tfrac13\big(\widehat h(R_\omega)+\widehat h(R_{\omega^2})
                         -2\widehat h(R_1)\big).                       \tag{6}
\]
Each height is \(\sum_v(e_v+\Xi_v)\) with absolute weights and
\[
 \Xi_v(U:W)=\sum_{n\ge0}4^{-n-1}\Psi_v(F^n(U:W)),\quad
 F(U,W)=(U(U-8W)^3,\,64W(U+W)^3),\quad
 \Psi_v(U:W)=\tfrac16\log\frac{\|F(U,W)\|_v}
                                    {|64|_v\|(U,W)\|_v^4}.
\]
Here \(\|\,\|_v\) is the sup norm on pairs. This follows by telescoping the height under duplication in \(t\). The homogeneous convention works at torsion iterates. At \(p\ge5\), \(F\) has good reduction and \(\Xi_v=0\), even over ramified extensions and independently of the valuation of \(D\). Conjugation of the rational inputs identifies the summed contributions of \(\omega\) and \(\omega^2\). At inert and ramified rational primes the unique place has weight one. At split primes the two branches each have weight \(1/2\). At infinity the complex place has weight one. This proves (3) and (5) with (6). [Homogeneous height identity and safe bounds](../gramproof-review/REVIEW.md#1-theorem-a-and-the-local-corrections)

The closed finite corrections hold over every finite local extension with \(v_p(p)=1\), including \(\mathbb Q(\omega)\) and its ramified place at 3. In units of \(\log p\) they are
\[
 \Xi_2/\log2=\tfrac16(2-\max(0,v_2(t)))^+,\qquad
 \Xi_3/\log3=
 \begin{cases}
 -\min(v_3(t+1),3/2)/6 & v_3(t)=0,\\
 0 & v_3(t)\ne0.
 \end{cases}
\]
To see this at 2, put \(r=v_2(t)\). For \(r\le0\), \(\Psi_2=\log2\) and this region is forward stable. For \(r\ge2\), \(\Psi_2=0\) and this region is also forward stable. For \(0<r<2\), the next \(r\) is \(4r-6\), and \(\Psi_2/\log2=(6-4r)^+/6\). The displayed bounded solution satisfies the recurrence \(\Xi(t)=(\Psi(t)+\Xi(Ft))/4\), which has a unique bounded solution.

At 3, only a unit \(t\) with \(m=v_3(t+1)>0\) contributes. With \(z=t+1\), \(\Psi_3=-(\log3)\min(m,2)/2\), and the next \(z\) is \((z^2+18z-27)^2/(64z^3)\). For \(0<m<3/2\) the next \(m\) equals \(m\). For \(m=3/2\) it is at least \(3/2\), including possible cancellation in the numerator. For \(3/2<m<2\) it is \(6-3m\) and lies in \((0,3/2)\). For \(m\ge2\) the next point is in the zero-correction region. These branches verify the displayed bounded solution by the same recurrence. The definitions include the pole \(t=\infty\).

Put \(U=\log(3/2)/3\), \(L_\mathbb C=\log(10/3)/3\), and \(L_+=(\log2+\frac12\log(11/10))/3\). The referee bounds give \(\Xi_{\mathbb C}\in[-L_\mathbb C,U]\) and \(\Xi_{\mathbb R}\in[-L_+,U]\) for either sign of \(D\). Thus the exact lower and upper error constants in (1) are
\[
 -\tfrac29\log2-\tfrac16\log3-\tfrac23(L_\mathbb C+U),\qquad
 \tfrac29\log2+\tfrac16\log3+\tfrac23(L_++U).
\]
The tail after \(n\) archimedean terms is bounded by \(L_\mathbb C4^{-n}\). For any number field with absolute weights, the same intrinsic formulas and closed finite corrections hold. On using \(L_\mathbb C\) at all archimedean places, the absolute value of the global correction is at most \(\frac29\log2+\frac16\log3+\frac23(L_\mathbb C+U)<0.695\). The asymmetric upper bound in (1) uses real rational points. [Real and complex bounds](../gramproof-review/REVIEW.md#1-theorem-a-and-the-local-corrections)

## 3. Finite excess and type (PROVEN)

Fix \(p\ge5\) and extend the absolute valuation to a field containing the phases and a sixth root \(\alpha\) of \(16D\). Set \(X=x/\alpha^2,\ Y=y/\alpha^3\). The equation \(Y^2=X^3+1\) gives good reduction. Its pole depth is \(e=( -v_p(X)/2)^+\), in units of \(\log p\). For a point in the formal group this is \(v_p(z)\) for \(z=-X/Y\). Write \(c=v_p(Y-Y')\). For equal pole depths \(h\) put \(a=\min(v_p(X),v_p(X'))+2h\). The intrinsic excess for (5) is
\[
 b=(c+3h-3a)^+ .
\]
For unequal pole depths the three differences have common depth \(\min(h,h')\) and \(b=0\). The proof in the equal case is as follows.

- **\(h>0\).** With \(w=-1/Y\) the formal equation is \(w=z^3+w^3\). If \(c+3h=0\), the leading cubes of \(z,z'\) differ and all three differences have depth \(h\). If \(c+3h>0\), exactly one \(\zeta\) gives \(z/(\zeta z')\equiv1\). For that phase \(v_p(w-w')=v_p(z-\zeta z')+2h\), by factoring the formal equation and using that \(3\) is a unit. Also \(v_p(w-w')=c+6h\). The formal subtraction has valuation \(v_p(z-\zeta z')\), so the preferred phase has depth \(h+c+3h\) and the others have depth \(h\). The preferred phase is \(X/X'\bmod p\), since \(Y/Y'\equiv1\) after normalization by the common valuation.
- **\(h=0\), \(c=0\).** The ordinates have distinct reductions and every difference has depth zero.
- **\(h=0\), \(c>0\), \(a=0\).** Both abscissae are units. Exactly one phase gives equal reduced abscissae, and \(Y-Y'\) is a local coordinate difference there because \(3X^2\) is a unit. The preferred difference has depth \(c\), the others zero.
- **\(h=0\), \(c>0\), \(a>0\).** Both reduced abscissae are zero and the reduced ordinates agree. Here \(X\) is a local coordinate since \(2Y\) is a unit. All differences have depth \(a\) unless \(c>3a\). Indeed \(c=v_p(X^3-X'^3)\) by the unit \(Y+Y'\). Unequal valuations force \(c=3a\). For equal valuations the factorization of \(X^3-X'^3\) shows that exactly one preferred phase has extra depth \(c-3a\) when positive.

The local coordinates measure the depth of a group difference because the reduction model is smooth, translation preserves the formal neighborhoods, and a local coordinate with unit derivative preserves valuation of differences there. In every case the common baseline cancels in (5). For grid points \(c=v_p(G)-V/2\) and \(a=m-V/3+2h\), giving (1). Replacing a model by \(x/x_0^2,y/x_0^3,D/x_0^6\) shifts \(r,r',V,v_p(G)\) by \(-2v_p(x_0),-2v_p(x_0),-6v_p(x_0),-3v_p(x_0)\), leaving the result invariant. In an integral grid, \(b_p>0\) implies \(p\mid G\). In fact if \(h>0\) the excess is \((v_p(G)-3r/2)^+\). If \(h=0\), \(b_p\le (v_p(G)-3m/2)^+\). Both products \(u,u'\) contain the third root \(c_{\rm third}\). Substituting \(m=v_p(c_{\rm third})+\min(v_p(u/c_{\rm third}),v_p(u'/c_{\rm third}))\) gives the equivalent formula
\[
 b_p=\big(v_p(B-A)+V/2-3\min(v_p(u/c_{\rm third}),v_p(u'/c_{\rm third}))-3h\big)^+
 \quad(h=h').
\]
In particular at a prime where \(D\) is a unit, divisibility of the third root by itself produces no excess.

There is one preferred phase when the excess is positive. Its contribution after averaging is \(-2b/3\) for phase 1 and \(+b/3\) for either other phase, also at a split prime where conjugation exchanges the nontrivial phases. For rational roots type \(\omega\) requires \(p\equiv1\bmod3\). At 2 and 3 formula (2) evaluates the same projective depth contrasts directly in the ramified or inert quadratic algebra.

## 4. A real type-1 excess for positive grids (PROVEN)

This section gives an optional leading expression for the exact real term in (2). Let \(C=|16D|^{1/6}\), let \(a\ge b>0\) be the two abscissae divided by \(C^2\), and divide the corresponding ordinates by \(C^3\) to get \(y,y'\). Write \(\sigma=\operatorname{sgn}D\), so \(y^2=a^3+\sigma,\ y'^2=b^3+\sigma\), and \(H=a^2+ab+b^2\). Define the nonnegative \(b_\infty\) as follows.
\[
 b_\infty=
 \begin{cases}
 \displaystyle\log\frac{|\sqrt a-\omega^2\sqrt b|}{|\sqrt a-\sqrt b|},
     & b\ge4,\ yy'>0,\\
 \displaystyle\tfrac12\log
 \frac{\max(1,H^2/|y-y'|^2)}{\max(1,|y+y'|^2/H)},
     & b<4,\ a\le16,\\
 0, & \text{otherwise}.
 \end{cases}
\]
The first case has \(a>b\) because \(G\ne0\). In the second the two quotients are squared slope magnitudes for the real and nonreal differences. The real one is at least the nonreal one since \(H\ge(a-b)^2\) and \(H(a-b)=(y-y')(y+y')\). The formulas hold at tangencies by continuity. In grid inputs the \(Y\)-differences and sums here are \(8G/C^3\) and \(8(r_0s_0-AB)/C^3\).

For the error, write \(x_\zeta\) for the scaled abscissae of the differences. Their depths are \(\frac12\log\max(1,|x_\zeta|)\). In the range \(b<4,\ a\le16\), subtracting \(a+\zeta b\) from the squared slope changes \(\max(1,|\cdot|)\) by a ratio between \(1/33\) and 33. Thus the two-depth contrast is within \(\log33\) of \(b_\infty\). If \(b<4,\ a>16\), use
\[
 x_\zeta=\frac{2(\sigma+yy')+\zeta ab(a+\zeta b)}{(a-\zeta b)^2}.
\]
In this range \(|2(\sigma+yy')|\le2+36a^{3/2}\), the other numerator term is at most \(5a^2\), and the denominator has modulus at least \(9a^2/16\). Hence \(|x_\zeta|<32\) for each phase.

For \(b\ge4\), put \(s=\sqrt a,\ t=\sqrt b,\ \epsilon=\operatorname{sgn}(yy')\). At \(\sigma=0\) with the same abscissae and ordinate signs, the formula simplifies to \(x_\zeta^0=\zeta ab/(s-\epsilon\zeta^2t)^2\). Its modulus is at least \(b/4\). Put \(c_0=(ab)^{3/2}\). The change in the numerator from \(\sigma=0\) is at most \(4c_0/b^3\). For nonreal phases the denominator has modulus at least \(a^2\), so the change relative to \(|x_\zeta^0|\) is at most \(16/b^3\). For the real phase with \(\epsilon=1\), the original numerator is at least \(4c_0\), giving relative error at most \(1/b^3\). For the real phase with \(\epsilon=-1\), rationalize \(\sigma+c_0-\sqrt{(a^3+\sigma)(b^3+\sigma)}\). Its absolute value is \((a^{3/2}-b^{3/2})^2/(\sigma+c_0+\sqrt{(a^3+\sigma)(b^3+\sigma)})\). The denominator is at least \(c_0\). Dividing twice by \(a-b\) via the squared secant and using the derivative bound \(\frac32\sqrt a\) gives relative error at most \(18/b^3\). This estimate extends to \(a=b\) by continuity. In all three cases the relative error is below \(1/2\), so each depth is within \(\frac12\log2\) of its \(\sigma=0\) depth. Their baseline contrast is exactly the first branch of \(b_\infty\) for \(\epsilon=1\). For \(\epsilon=-1\) the contrast is in \([-\log2,0]\) by \(|s+\omega^2t|\ge(s+t)/2\). This gives \( |A_\infty+2b_\infty/3|\le2\log(33)/3\) in all cases. With the exact real term retained, the sharper bounds in (1) apply.

## 5. All 45 entries and the local patterns (PROVEN)

Use one local record at each place consisting of the nine \(u,L,t\) coordinates, the scale \(D\), and for axes the third value and parallel gap. At a finite place it suffices to keep the corresponding valuations and unit phases, together with the two norm valuations in (2) at 2 and 3. The marks, differences and transversal sums are algebraic functions of this record.

- For the **nine diagonal entries**, let \(k_v=\min_{i,j}e_v(Z_{ij})\), \(K=\sum_v k_v\) and \(X_{ij}=\sum_v(e_v(Z_{ij})-k_v)\). The diagonal is \(K+X_{ij}+\Xi(Z_{ij})\), with error in \([-0.5216,0.36621]\) for rational points. The global minimum is over nine cells. The minimum used to measure a transversal's excess is over its three cells.
- For the **18 transversal pairs**, let \(a,b,c\) be the line coefficients opposite \(Z,Z',Z''\), respectively. For instance on the diagonal they are \(c_{12}c_{21},c_{02}c_{20},c_{01}c_{10}\). Divide by the common gcd before taking types. The exact \(t\) of \(Z+Z'\) is \(4((a^2+ab+b^2)^2-c^3(a+b))^3/(c^6D_{\rm prim})\), with \(D_{\rm prim}\) the resulting line discriminant. Its depth minus the two mark depths, summed over places, plus the corresponding difference of \(\Xi\)'s gives \(2\langle Z,Z'\rangle\). The leading term is \(2x_{T,v}\) for type 1, \(-x_{T,v}\) for type \(\omega\), where \(x_{T,v}=e_v(Z'')-\min_T e_v\). At \(p\ge5\) use \(a\equiv b\bmod p\) for type 1 when the excess is positive. At 2, 3 and the real place use type 1. The error is in \([-4.51,2.83]\) by the referee's uniform bounds.
- For the **18 same-axis pairs**, use (1)–(3). Degenerate entries lacking a nonzero coefficient for the transversal recipe can also be evaluated with the intrinsic formula (5)–(6), with the coincidence conventions in §1.

[Transversal pairing and safe error bounds](../gramproof-review/REVIEW.md#safe-inequalities)

### Finite joint patterns

For finite primes over \(\mathbb Q\) the transversal depth condition is the earlier one. Each sublevel set meets each transversal in 0, 2 or 3 cells. The support above the global minimum is empty, contained in one axis, is one transversal with its own tropical depth condition, or is a corner plus the opposite \(2\times2\) block with the two tropical conditions on the transversals through the corner. These describe allowable order types for the transversal condition. The actual grid depths are obtained by applying \((V-v_p(4)-3r_{ij})^+/6\) to the arm-valuation sums \(r_{ij}=\sum_{\rm arms}v_p(c_{kl})\). [Depth shape classification](../gramproof/REPORT.md#6-nine-cells)

A positive same-axis bonus stays within one depth level. This gives a direct restriction in each of the four shapes. With empty excess support all rook edges are candidates. For support on one axis, use edges inside the complement and equal-depth edges inside that axis subset. For transversal support, use only the six-cycle of rook edges on its complement. For a corner and opposite \(2\times2\) block, the corner is isolated among the higher-depth cells. Candidate edges are the equal-depth edges of the block's four-cycle and the two disjoint edges on the minimum-depth complement.

The additional restrictions at \(p\ge5\) give the weights and phases of these candidate edges.

1. Group marks by \(r=v_p(u)\). A positive bonus can occur only within a group, and within a further subset with the same leading residue of \(p^{-3r}u^3\). For a fixed group, set \(C_r=3r+3h-V/2\). The weight within the group is \((v_p(L-L')-C_r)^+\). Each positive threshold of this rule is the restriction to the rook graph (edges in the same row or column) of a partition into congruence classes of ordinates. In a single axis triple with a common \(r\), the two smallest bonus weights coincide. On a cycle of active edges any missing comparison forced by these congruences must also be active if it is in the same axis and the same group. The weights on all axis edges of the grid use the same pair of parallel-gap systems. For each of the two systems the minimum of the three gap valuations occurs at least twice.
2. On the union of active axis and transversal edges, use labels in \(\mathbb Z/3\) in each \((r,\overline{p^{-3r}u^3})\) group. Relative labels record the leading phase ratio of the two \(u\)'s. An edge has type 1 when its labels coincide and type \(\omega\) otherwise. For an active transversal edge, the line formula has the same equality test since the ratio of the two abscissae is the ratio of the two unit line coefficients in reverse order. Thus on a triangle one cannot have exactly one type-\(\omega\) edge. More generally, after contracting the type-1 edges, the type-\(\omega\) edges must be properly 3-colorable. At \(p\equiv2\bmod3\) they are absent.
3. For a fixed local cube-value grid at \(p\equiv1\bmod3\), every coloring allowed by the preceding rule is realized by some choices of cube roots in \(\mathbb Q_p\). Choosing \(c_{kl}\mapsto\omega^{m_{kl}}c_{kl}\) acts on the nine phases of \(u\) by \(I+J\otimes I+I\otimes J\) over \(\mathbb F_3\), where \(J\) is the \(3\times3\) all-ones matrix. The two added terms commute and square to zero. Their sum cubes to zero, so the matrix is invertible. This proof concerns local root choices. For positive rational cube roots the phases are fixed by the actual residues.

There is an exact finite congruence test for which fully specified local records occur, including the two exceptional primes. It avoids treating weights on different axes as independent. First scale so that all root valuations \(s_{ij}\) are nonnegative and their minimum is zero. Specify the nine \(s_{ij}\), \(v_p(D)\), the six gap valuations, the needed unit residues, and at 2 and 3 the valuations in (2), clipped when the positive part is zero. Search nine root residues modulo \(p^N\) with those valuations, whose cubes have vanishing additive \(2\times2\) differences modulo \(p^N\). On each candidate compute the grid and phase data modulo that precision. To evaluate the polynomial formulas use the grid determined by the first row and first column of cube values. This agrees with all the candidate cube values modulo \(p^N\). Choose \(N-2\max s_{ij}-v_p(3)\) larger than every precision used in the verdict, including \(3\max s_{ij}+2v_p(3)+1\). The root congruences are necessary. They are sufficient because the five entry values lift to an integral additive grid, and each required unit root lifts by Hensel after dividing the cell value by \(p^{3s_{ij}}\). The lifted root agrees with the proposed root modulo \(p^{N-2s_{ij}-v_p(3)}\), preserving all the tests. This criterion applies to nonzero roots, \(D\) and gaps of finite valuation. Degenerate grid inputs use §1. It decides a specified local record, and makes no global rational realizability assertion.

Any finite collection of these admissible local records can be realized on one positive algebraic cube grid with a chosen place above each of the prescribed primes. Choose the five independent additive entries by CRT with enough precision for the local tests. At nine fresh primes greater than 11 impose in addition that a designated cell has valuation 1 and the other eight are units. For each fresh prime, the residue pattern can be taken from \(m+3i+j\) with the intercept chosen to make the designated cell zero modulo that prime and nonzero modulo its square. These constraints are independent across primes. Adding a sufficiently large common multiple of the moduli makes every entry positive. Gaps can be chosen distinct within each system by using the free lifts of the entries. The fresh primes make the nine cube classes independent over \(\mathbb Q(\omega)\). Therefore the field of the chosen cube roots has all independent changes of their phases, and its local embeddings can realize the roots in each prescribed record. This proves local compatibility with a possibly varying number field. Simultaneous realizability by a positive rational distinct square is **OPEN**.

Even a constant depth function can carry axis bonuses. For example take \(M_{ij}=1+p(3i+j)\) over \(\mathbb Q_p\) for \(p\ge5\). All roots exist by Hensel, all abscissae are units, \(D\equiv-3\bmod p\), and every axis pair has positive bonus \(v_p(B-A)\). At a split prime the labels realize either sign on a specified edge. Conversely, for an edge with unequal depths, a large valuation of \(G\) alone does not produce a bonus. At the real place the exact \(t\)-record applies, with the referee's bounded transversal defect and the type-1 approximation of §4.

## 6. First consequences

**PROVEN.** Let \(H\) be the leading symmetric matrix, using \(K+X_{ij}\) on the diagonal, the transversal leading terms divided by two off the diagonal, and (1) with the exact terms (2) and with \(\mathcal R\) dropped, divided by two on the axes. Each row has four entries of each off-diagonal kind. The error between the true Gram matrix and \(H\) has operator norm less than \(0.522+4(4.51/2)+4(0.695/2)=10.932\). Positivity forces \(\lambda_{\min}(H)\ge-10.932\), and the true Gram has rank nine if \(\lambda_{\min}(H)>10.932\). In particular, if \(d_i=H_{ii}\) and \(a_{ij}=2H_{ij}\) on an axis, then \( |a_{ij}|\le 2\sqrt{(d_i+0.367)(d_j+0.367)}+0.695\). For each row or column \(I\) of three cells,
\[
 \sum_{\{i,j\}\subset I} a_{ij}\ \ge\ -\sum_{i\in I}d_i-3(0.367+0.592).
\]
The first restriction is Cauchy–Schwarz. The second follows by taking the height of the sum of those three marks. The nine-dimensional constraint applies to any real coefficient vector through the Rayleigh quotient.

**PROVEN.** If the transversal excesses all vanish, the leading matrix is \(K I_9+A/2\), where \(A\) is the symmetric matrix of axis terms in (1) with (2) and zero entries elsewhere. All depth functions are then constant since the graph of different-row, different-column pairs is connected. The preceding local example shows that vanishing transversal excess alone leaves axis terms. The leading rank in this regime is the number of eigenvalues of \(A\) different from \(-2K\), counted with multiplicity. For a distinct positive grid this regime forces \(D>0\) and zero common real depth. Indeed equal positive real depths force all positive abscissae to be equal, and the arm matrix has eigenvalues \(4,1,-2\) on the real constant, one-axis and remaining subspaces. Applied to the logarithms it forces all roots to be equal. If \(D<0\), even equal zero depths would force all \(t=-1\), again giving equal roots. At a finite prime of positive common depth all arm valuations agree, so the same invertibility forces all roots to have equal valuations. In the regime with zero axis leading terms as well, the leading matrix is \(K I_9\), of rank nine for \(K>0\), and the true matrix has rank nine for \(K>10.932\). More generally when all axis terms remain bounded, the matrix is \(K I_9+O(1)\) and has rank nine for sufficiently large \(K\). The purely arithmetic existence of large positive rational distinct squares in these regimes is **OPEN**.

**PROVEN.** There is no universal nonzero fixed linear combination of the nine marks of bounded absolute height across positive algebraic cube grids. This includes any row sum. An explicit family uses \(M_{ij}=n+3i+j+1\) for \(0\le i,j\le2\). Choose distinct primes greater than 11 and require that the nine values are divisible by their respective primes exactly once via CRT modulo the prime squares. At any place of \(\mathbb Q(\omega)\) above the chosen prime the other eight values are units. Thus the nine cube classes are Kummer-independent. In the compositum with their cube roots, the nine Galois phases of the marks are independent by the invertible arm matrix in §5. Invariance of height under these phases and \(1+[\omega]+[\omega^2]=0\) force every off-diagonal Gram entry to be exactly zero. Use the positive real branches to view these as positive distinct cube grids. The quartic \(D(n)\) has leading coefficient \(-3\), and at \(n=-3i-j-1\) it is \((B_{ij}-C_{ij})^2\ne0\). There \(B_{ij}\) is the product of two nonzero column-index differences and \(C_{ij}\) is nine times the product of two nonzero row-index differences. Hence \(D(n)\) is coprime over \(\mathbb Q[n]\) to each arm factor used in \(t(Z_{ij})=4\prod_{\rm arms}M_{kl}/D(n)\). Evaluation has bounded cancellation by the resultant. Consequently \(h(t)=4\log n+O(1)\) for each mark and \(\widehat h(Z_{ij})=\frac23\log n+O(1)\) by §2. Every fixed nonzero integer combination has unbounded height. The generic function-field Gram matrix is also diagonal of rank nine in the degree normalization of the earlier calculation. An assertion restricted to full positive rational cube squares would require arithmetic realizations. [Generic degree Gram matrix](../genericmw/REPORT.md#3-lower-bound-height-and-the-denominator-bound)

## 7. Numerical validation (CHECKED)

The generator recovers the 399 grid IDs in the archived PARI output, in which ID 315 is absent. It builds each grid from the eight-cube seed data, tests the two rational transversals and reconstructs the four same-axis pairs in the rational \(2\times2\) block. It also constructs eight additional pairs by changing the third column while keeping the two complete rational columns and a selected cube in the third column. The new third roots are \(1,7,64,121,5,27,343,206\). All eight partial grids have positive values. Each pair was substituted on the curve, both rational and Eisenstein difference abscissae were checked against PARI group subtraction, and the good-place rule was compared as an exact rational multiple of \(\log p\) at each certified prime dividing \(G\).

The two height comparisons extract PARI's bilinear \(\mathrm{ellheight}(E,Z,Z')=2\langle Z,Z'\rangle\). One directly polarizes the independently evaluated rational projective heights for \(Z,Z',Z-Z'\). The other sums (1), using the explicit norm valuations, all active good-place bonuses and the closed finite and homogeneous real/complex corrections. The maxima are \(1.2391\cdot10^{-71}\) and \(6.6288\cdot10^{-72}\), respectively. The 117-term real/complex truncation has absolute tail less than \(1.5\cdot10^{-71}\) per height correction. The actual correction range in (1) was \([-0.19134,0.21056]\) rounded outward, and the largest error when also using the real approximation was \(0.6450\) rounded upward. These are sample bounds. There were 5,699 positive good-place bonus incidences, including 5,184 at primes where \(D\) is a unit, 376 with positive normalized abscissa valuations, and 246 with \(p\mid d\). Both types occurred in each of the recorded pole-depth and twist branches printed by the validator where the sample intersects those branches.

A full positive grid over \(\mathbb Q(\sqrt[3]{543202659})\) checks 9 diagonal, 18 same-axis and 18 transversal entries against PARI over the cubic field. The independent computation uses the absolute place weights in its degree-six compositum with \(\mathbb Q(\omega)\). On every same-axis edge it also checks the preferred-phase finite rule prime by prime, including pairs with the cubic root in an arm product. The maximum discrepancies are \(8.322\cdot10^{-72}\) for the diagonal and \(5.970\cdot10^{-72}\) for twice the off-diagonal. All nine leading-minor pivots of this numerical Gram are positive, with smallest \(7.07939\ldots\). This checks full rank numerically on the example. [Cubic validation](cubic.gp) · [Full-grid coordinates](../coble/NOTE.md#4-controls)

Run from this directory using the supplied PARI binary as \(\texttt{\$GP}\). The first command regenerates the included GP inputs.

~~~sh
nice -n 19 python3 -B inputs.py > inputs.gp
nice -n 19 "$GP" -fq validate.gp < /dev/null > validate.out 2>&1
~~~

[Input generator](inputs.py) · [Generated inputs](inputs.gp) · [PARI validator](validate.gp) · [Validation output](validate.out)
