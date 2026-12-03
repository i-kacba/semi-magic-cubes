# Simultaneous real approximation from the middle row and column keys

Let \(g\) be a sorted positive full grid. Write \(a=g_{00}\), \(Z=g_{22}\), \(W=Z-a\), and let \(D\) be the gcd of the integer root differences from \(a\). Define the seven interior span positions by
\[
 \rho_{ij}=\frac{g_{ij}^3-a^3}{Z^3-a^3},\qquad (i,j)\notin\{(0,0),(2,2)\}.
\]
All lie in \((0,1)\) and are distinct. The exact nine-cell relations give \(\rho_{ij}=\rho_{i0}+\rho_{0j}\) and \(\rho_{20}+\rho_{02}=1\). In particular \(\rho_{10}\) and \(\rho_{01}\) are two independently variable shape coordinates, and their sum is the center key. The remaining shape direction may be taken to be \(\rho_{20}\). The formulas below apply to this whole family of profiles.

## Cancellation of the first shared error

Take \(y_1=g_{10}\), \(y_2=g_{01}\), \(\rho_i\) their keys, \(\alpha_i=\rho_i^{1/3}\), \(\lambda_i=(1-\rho_i)/\rho_i\) and \(t=(a/Z)^3\). The exact equations are
\[
  (y_i/(\alpha_i Z))^3=1+\lambda_i t.
\]
Write \(s_i=y_i/(\alpha_i Z)>1\), \(A(s)=s^2+s+1\), and let
\[
 S_i=\frac{y_i/\alpha_i-Z}{\lambda_i}=\frac{Zt}{A(s_i)}.
\]
These are linear forms in the roots once the targets are given. Subtracting eliminates the leading shared term \(Zt/3\), with exact remainder
\[
 S_1-S_2=
 \frac{Z(\lambda_2-\lambda_1)t^2(s_1+s_2+1)}
 {A(s_1)A(s_2)(s_1^2+s_1s_2+s_2^2)}.
\]
For \(s_i\ge1\) the denominator factors satisfy \(A(s_i)\ge3\) and \(s_1^2+s_1s_2+s_2^2\ge s_1+s_2+1\). Thus the triangular basis \(Z,S_1,S_1-S_2\) on \((Z,y_1,y_2)\) satisfies
\[
 27Z^6\,|Z S_1(S_1-S_2)|\le |\lambda_2-\lambda_1|a^9. \tag{1}
\]
The two forms already have a genuine second-order gain with a common denominator. The determinant of the basis is nonzero, since its last two diagonal coefficients have absolute values \(1/(\alpha_i\lambda_i)\). The errors are nonzero by positivity, \(t>0\) and distinctness. On every compact sector \(\eta\le \rho_i\le1-\eta,\ |\rho_2-\rho_1|\ge\eta\), the exact positive factors also give a lower comparison of the same order. The raw product is \(\asymp_\eta a^9/Z^6\). The uncancelled product has order \(a^6/Z^3\). For a primitive projected triple the archimedean power-saving threshold moves from \(a\ll Z^{1/2-\epsilon}\) to \(a\ll Z^{2/3-\epsilon}\).

## Including the six other cells

For all seven intermediate positions, use \(f(\lambda)=(1+\lambda t)^{1/3}\). The forms \(T_j=Z f[0,\lambda_1,\ldots,\lambda_j]\), \(1\le j\le7\), are Newton divided differences of the normalized root coordinates, with the value at zero represented by \(Z\). Each new \(T_j\) has a nonzero coefficient at its newly included root. For distinct nodes the real divided-difference mean value theorem gives
\[
 |T_j|=\frac{Z t^j}{j!}
    \left|\prod_{r=0}^{j-1}(1/3-r)\right|(1+\xi_j t)^{1/3-j}
\]
for some \(0<\xi_j<\max_i\lambda_i\). Including the least root as a coordinate, the nine independent forms are \(Z,a,T_1,\ldots,T_7\). On compact separated shape sectors the resulting raw product is \(\asymp_\eta a^{85}/Z^{76}\) and the projectively normalized product is \(\asymp_\eta(a/Z)^{85}\). The projected eight-coordinate system without \(a\) has normalized product \(\asymp_\eta(a/Z)^{84}\). In the full nine-coordinate system \(D=1\) implies primitivity, so the real inequality for a Subspace Theorem margin \(\delta>0\) follows on the sector from
\[
   C_\eta a^{85}< Z^{76-\delta}. \tag{2}
\]
This construction improves the exponent up to \(76/85\) in the full system. The wide branch \(W\asymp Z\) also permits \(a\asymp Z\). There, on the separated real sector, the proximity sum of this full basis stays bounded. The nine exact real cube equalities allow an open set of these parameters, by choosing \(0<\rho_{10}<\rho_{20}\), \(0<\rho_{01}<1-\rho_{20}\) with distinct pair sums and \(a/Z\) in a compact subinterval of \((0,1)\). This is a real obstruction to forcing (2) from the identities. It supplies no escaping sequence of primitive integer grids.

Using only five of the small forms to try to exploit the dimension of the full variety requires checking their common zeros. All seven \(T_j\) and the least-root coordinate vanish at \([0,(\alpha_i)_i,1]\), ordered by the chosen coordinates. This is a point of the full additive cube variety since the cubed entries are exactly the normalized additive shape. Hence these small forms alone fail the no-common-zero test on that variety.

## Heights and the moving-target hypotheses

Let \(b=\gcd(Z,y_1,y_2)\) and \(H=Z/b\) on integral grids. After normalization by the real coefficient sup norms the three-form product on the compact sector is \(\asymp_\eta(a/Z)^9\). The sufficient real inequality for the projected moving theorem at exponent \(3+\delta\) is therefore
\[
 C_\eta a^9 < b^{3+\delta} Z^{6-\delta}. \tag{3}
\]
For a fixed Galois coefficient field one can assign the corresponding conjugate basis at each archimedean place so that its image uses the chosen positive real targets. The absolute-value weights then sum to one. Using just one real place would retain only its local-degree weight.

Write \(\rho_i=p_i/q_i\) in lowest terms, \(0<p_i<q_i\). Absolute logarithmic heights satisfy \(h(\alpha_i)=\frac13\log q_i\), and \(h(\lambda_i)\le\log q_i\). Put \(u_i=1/(\alpha_i\lambda_i)\), \(v_i=1/\lambda_i\). The projective line \(S_1\) has height exactly \(h(\alpha_1)\). The coefficients of \(S_1-S_2\), divided by \(u_2\), give \(r=u_1/u_2\) and \(s=(v_2-v_1)/u_2\), with \(\alpha_2=s+r\alpha_1\). Thus \(h(\alpha_2)\le 2h(S_1-S_2)+h(S_1)+\log 2\). Conversely, the height of the second form, including an extra coordinate \(1\), is at most \(\frac73\log(q_1q_2)+\log2\) by the sum and product height inequalities. The exact small-height requirement for this basis is consequently
\[
  \log q_1,\ \log q_2=o(\log H). \tag{4}
\]
Interior real separation gives no bound on these denominators. A fixed field also requires controlling the cubic classes of the targets. If the cube roots lie in a fixed Galois field after adjoining \(\zeta_3\), Kummer theory gives a finite menu of their rational cube classes. This follows by viewing each class as a cubic character of that field over \(\mathbb Q(\zeta_3)\). A rational number which is already a cube over \(\mathbb Q(\zeta_3)\) is a rational cube, by the coprime degrees two and three.

Ru–Vojta's moving-target theorem in Quang's Theorem 2.4 gives \(3+\delta\) on an infinite coherent subset in this dimension, for a fixed number field and set of places, with (4) and linear nondegeneracy over the coefficient-function field. Its conclusion therefore contradicts a uniform strict margin (3) on a nondegenerate escaping sequence with those arithmetic hypotheses. A moving exceptional relation is still allowed, and the theorem gives no numerical height for it. Zhao–Li's weighted moving version retains the fixed field, small heights and nondegeneracy. In the compact wide sector all the proximities calculated above are bounded, so fixed weights leave the same obstruction. [Ru–Vojta](https://doi.org/10.1007/s002220050114) · [Quang, Theorem 2.4](https://arxiv.org/html/1610.08391) · [Zhao–Li, Theorems 2.1 and 2.7](https://arxiv.org/html/2603.01627)

For a numerical comparison, Quang's quantitative fixed-hypersurface theorem requires \(h(\mathbf x)\ge A_3(\log(2N)+h(X)+\max h(1,f_i))\). For the projected basis take \(X=\mathbb P^2\), \(n=m=N=2\), \(d=\Delta=1\) and \(C=1\) after fixing a Galois coefficient field per pair, of degree at most 18. The places can be its archimedean ones, \(s\le18\). One sufficient height gate in these conventions is
\[
   \log H\ \ge\ A_3\bigl(\log 8+h(\mathbb P^2)+\tfrac73\log(q_1q_2)\bigr). \tag{5}
\]
The real gate is still (3) with the compact coefficient constants absorbed. This produces a bounded number and degree of exceptional polynomials *for each system*. Changing the pair changes the system and can change those polynomials. Evertse–Ferretti's quantitative parametric theorem likewise gives a uniform count relative to its specified system of forms and the cutoff \(Q\ge\max(H_{\mathcal L}^{1/R},n^{1/\delta})\). Its parameter \(Q\) measures the input to the twisted height for that specified system. Neither quantitative result bounds the union for our moving pairs. The moving theorems checked above give the proximity threshold with arithmetic hypotheses, and the checked fixed quantitative versions give counts per system. [Quang, Theorem 1.5 and (1.10)](https://arxiv.org/html/1808.10286) · [Evertse–Ferretti, Theorem 2.1 and (2.18)](https://arxiv.org/html/1008.2340)

### A necessary denominator cost on the comparable-anchor branch

Let \(P\) be the three-form product after division by \(Z^3\) and the archimedean coefficient sup norms, and put \(Q=q_1q_2\), \(M=\max(q_1,q_2)\). This comparison allows the real shape and the separation of the two targets to vary. Since \(1\le s_i\le q_i^{1/3}\), one has \(A(s_i)\le3q_i^{2/3}\) and \(s_1^2+s_1s_2+s_2^2\le3M^{2/3}\). Also \(\Lambda=|\lambda_2-\lambda_1|\ge1/Q\) by rational separation. The exact identities above then give
\[
 |S_1|\ge\frac{Zt}{3q_1^{2/3}},
 \qquad |S_1-S_2|\ge\frac{Zt^2}{9 Q^{5/3} M^{2/3}} .
\]
The two coefficient sup norms are at most \(q_1^{4/3}\) and \(2Q^{4/3}\), by the formulas for \(u_i,v_i\). Hence
\[
 P\ge\frac{t^3}{54 Q^{17/3}}.
\]
If \(a\ge\kappa Z\), even allowing targets to approach each other and the endpoints, the required margin \(P<H^{-(3+\delta)}\) entails
\[
  \log Q>\frac{3(3+\delta)}{17}\log H
                   +\frac3{17}\log(\kappa^9/54). \tag{5a}
\]
The constants in this bound are independent of the selected pair. In particular (4) and the required real margin cannot hold together on an escaping sequence of comparable anchors, even with an adaptive choice among the seven keys. The same obstruction applies to the all-seven Newton basis under its small-denominator requirement: \(q_i=Z^{o(1)}\) implies \(\alpha_i^{-1},\lambda_i,\lambda_i^{-1},|\lambda_i-\lambda_j|^{-1}=Z^{o(1)}\) as upper bounds. The Newton coefficient norms are then at most \(Z^{o(1)}\), while the mean value formula gives \(|T_j|/Z\ge Z^{-o(1)}\) when \(a/Z\ge\kappa\). The resulting proximity is \(o(\log Z)\).

For the numerical theorem, scale the two forms to have coefficient \(1\) or \(-1\) in one coordinate. The coefficient-inclusive heights \(h(1,f_i)\) are then their projective heights. The unnormalized quotient in Quang's (1.9) is at least \(P\), since the coefficient sup norms are at least one. With \(h_{\max}\) the maximum form height, \(\log Q\le12h_{\max}+3\log2\), by recovering both \(\alpha_i\) from the forms. Equation (5a) forces \(h_{\max}\ge(3+\delta)h(\mathbf x)/68-O_\kappa(1)\). The explicit \(A_3\) in (1.7), for the parameters in (5), satisfies \(A_3(3+\delta)>68\). Thus the actual numerical height gate (1.10) also conflicts with (1.9) at sufficiently large projected height in this comparable-anchor branch. This conflict is specific to these linear forms and the real place. [Quang, (1.7), (1.9) and (1.10)](https://arxiv.org/html/1808.10286)

### Removing the moving linear exception on the power-saving sector

Assume a sequence in a fixed coefficient field with \(\log q_i=o(\log H)\) for the projected system or \(\log q_i=o(\log Z)\) for the full system, and assume \(a/Z\le Z^{-\gamma}\) for some \(\gamma>0\). In the full system the smallness of the Newton form heights is equivalent to the latter smallness of all the denominators. One direction is substitution into the divided-difference coefficients. For the other, recover \(\alpha_j\) inductively from the ratio of the constant and last coefficients of \(T_j\). This ratio is
\[
 (-1)^j\alpha_j
      \frac{\prod_{i<j}(\lambda_j-\lambda_i)}{\prod_{i<j}\lambda_i}.
\]
The case \(j=1\) recovers \(\alpha_1\) directly. For \(j>1\), substitute \(\lambda_j=\alpha_j^{-3}-1\) and clear the denominator. This gives a nonzero polynomial of bounded degree with small coefficient heights once the earlier \(\alpha_i\) have small height. The elementary algebraic-root height bound then makes \(h(\alpha_j)\) small.

In this sector the root vectors are linearly nondegenerate over the moving coefficients. Indeed, any proposed linear relation over their function field has coefficients \(c_i\) with \(h(c_i)=o(\log Z)\), because each is a fixed rational expression in the small-height coefficient functions. Divide the relation by \(Z\), put \(r=a/Z\), and expand
\[
  c_0+\sum_{i=1}^m c_i\alpha_i(1+\lambda_i r^3)^{1/3}
\]
through order \(m\) in \(r^3\), with \(m=2\) or \(7\). Include \(c_a r\) when the anchor is a coordinate. The expansion is uniform since \(\lambda_i r^3\to0\) with a power margin. Its algebraic coefficients have height \(o(\log Z)\) and fixed degree. Every nonzero coefficient at the chosen embedding therefore has magnitude at least \(Z^{-o(1)}\), by the usual Weil height bound on a number and its inverse. The remainder is \(Z^{o(1)}r^{3(m+1)}\). If the linear relation vanishes, division by its first nonzero power of \(r\) would make its leading coefficient \(O(Z^{o(1)}r)\), a contradiction for large \(Z\). Hence all expansion coefficients are zero. The orders \(3,\ldots,3m\) give the Vandermonde matrix \((\lambda_i^j)_{1\le i,j\le m}\), invertible since the nodes are positive and distinct. They force every \(c_i=0\), then the constant and least-root coefficients vanish. This contradicts nontriviality of the relation on a coherent subsequence.

Thus (3) with a power margin, or (2) in the full nine-coordinate system, gives qualitative finiteness when the corresponding coefficient field and small-height conditions hold along every escaping sequence in the sector. In the full system on \(D=1\), one can take \(a\le Z^{76/85-\epsilon}\) for fixed \(\epsilon>0\). With small coefficient heights the archimedean norm factors are \(Z^{o(1)}\), allowing this assertion even without compact real separation. The moving theorem supplies no effective value of the resulting cutoff. The missing coverage of the whole \(D=1\) branch is the comparable-anchor sector and the arithmetic control of coefficient fields and heights in the power-saving sector.

## A direct effective inequality using the coefficient field degree

Put \(Q=q_1q_2\), \(d_i=q_i-p_i\), \(\Lambda=|\lambda_2-\lambda_1|\), and let \(k=[\mathbb Q(\alpha_1,\alpha_2):\mathbb Q]\). The quantity
\[
 \Gamma=d_1d_2(S_1-S_2)
   =d_2(\beta_1y_1-p_1Z)-d_1(\beta_2y_2-p_2Z),
 \qquad \beta_i^3=p_i^2q_i
\]
is a nonzero algebraic integer. Every conjugate has absolute value at most \(4QZ\), because \(y_i\le Z\), \(\beta_i\le q_i\), and \(d_i,p_i\le q_i\). The norm and the second-order bound give the exact inequality
\[
 9 Z^{6-k}\le 4^{k-1}Q^{k-1}d_1d_2\Lambda\,a^6. \tag{6}
\]
For any collection where a pair with \(k\le3\) can be selected and the right-hand side is at most \(C Z^{6-k-\epsilon}\), this yields the explicit cap \(Z\le(C/9)^{1/\epsilon}\), allowing moving anchors and coefficients. For two independent cubic classes \(k=9\), (6) does not give a positive height exponent on the separated wide sector. Full additivity gives a relation between the two cubed root coordinates and \(Z^3\), namely \((1-\rho_2)y_1^3-(1-\rho_1)y_2^3-(\rho_1-\rho_2)Z^3=0\). This is a cubic relation over the moving coefficients. It supplies neither a fixed field nor a small-height bound, and it makes the projected sequence algebraically degenerate over those coefficients if one applies a moving hypersurface theorem on the ambient plane.

On \(D=1,\ W\asymp Z\), the current argument therefore leaves the comparable-anchor sector open and requires (4) and fixed fields for qualitative finiteness in the real saving sector. No common height cutoff or finite menu for the whole branch follows. The checked Lean declarations prove the exact additive key relation, key separation, the exact error identity, the second-order error estimate and the raw product inequality (1) on an arbitrary full grid. The divided differences, Weil heights, moving linear nondegeneracy argument, applications of the cited theorems, and algebraic-integer norm computation are written arguments. [Lean](../lean/WholeSquareCenterSimultaneous.lean) · [Pinned audit](../evidence/WholeSquareCenterSimultaneous.kernel.log)
