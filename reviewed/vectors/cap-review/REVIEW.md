# Referee report on the height of one cyclic Heron packet

**Verdict. The single-packet cap holds.** Every physical packet of marked rank at most one satisfies $h_2(P)\le 1\,221\,748$ and $\sum_i\widehat h(P_i)<407\,251$ in the half-abscissa normalization. The proof works for either sign of the class, every sixth-power scale, arbitrary rational torsion offsets and arbitrary ambient rank. It applies already to any cyclic triple on the affine trace surface with all three abscissae nonzero. The generator and class bounds $\widehat h(Q)<15.047$ and $\log|d|<552$ also hold for a physical packet. The earlier packet referee's outstanding height condition for the 116 exclusions is discharged. I rely on that separate review for the finite certificates. [Packet result](../packet/REPORT.md) · [Earlier review](../packet-review/REVIEW.md)

## Findings in order of consequence

1. **Correct. There are two auxiliary curves.** The curve with the actual multipliers $n_i$ is a torsion translate. Its degree can grow with $n$, and dividing the height inequality by $\sum n_i^2$ bounds the generator. The uniform **sum** bound uses a second curve with a short multiplier vector $a$. This curve can be translated by a nontorsion point. The proof bounds the contribution from that translation, and the pole exclusion applies to it. Confusing the two curves would lose the uniform sum bound. The notes make the correct distinction. RankOneCutoff, lines 23–35 · CyclicHeight, lines 17–23
2. **Correct. The specialization and Zhang bounds use the same height.** The archimedean correction is exactly one half-harmonic sum per Chow row times its degree. Its cancellation leaves the advertised $\log\sqrt7$. The projective, Fubini–Study version of Zhang's inequality supplies the factor two for a curve. Both statements can be checked in sources more specific than the broad references to arithmetic Bézout. [D'Andrea–Krick–Sombra, Proposition 1.40 and Definitions 2.33, 2.40](https://arxiv.org/pdf/1103.4561) · [Checcoli–Veneziano–Viada, §2.2, Theorem 2.3](https://arxiv.org/pdf/1605.04801)
3. **Minor correction outside the proof.** The earlier packet review says that dilating the nine cube roots by $g$ multiplies the raw discriminant by $g^6$. The three pair products then scale by $g^2$, the discriminant by $g^{12}$, and the raw rectangle coordinates by $(g^4,g^6)$. The stated powers $g^6$ and $(g^2,g^3)$ hold for dilation of the **pair products** by $g$. Both dilations preserve the sixth-power class and the canonical heights under the induced isomorphism. The use of primitive grids and all the numerical bounds survive this correction. Earlier review, line 115 · Root dilation identity

## 1. From the packet to a proper section

**Written construction and checked identities.** Write $D=du^6$, $d\ne0$. Raw coordinates divide by $u^2,u^3$ to give $(X_i,Y_i)\in E_d(\mathbb Q)$, where $Y_i^2=X_i^3+16d$. For the three reduced pair products $a,b,c$ in a physical packet, the marks consist of $(4ab,4(a^3+b^3-c^3))$ and its two cyclic counterparts. Substitution gives $\sum_{i<j}Y_iY_j=-16d$ and $X_i\ne0$. The side group's alternative simultaneous sign on the ordinates preserves this relation, the nonzero-abscissa condition and the canonical heights. The cap needs only these conditions and cyclicity. FixedTwist, lines 5–20 · Checked row and column packet membership

Take $\delta^6=d$ and send each mark to
$$
  w=X/(4\delta^2),\qquad v=(Y/\delta^3-4)/8,\qquad v^2+v=w^3.
$$
Using $u\delta$ on the raw marks gives the same points. The abscissa needs only a cube root of $d$. The ordinate uses a square root as well. The full isomorphism is over $\mathbb Q(\delta)$, of degree at most six, and may be complex. It preserves the origin, the group law and torsion. For a fixed twist $|h(w)-h(X)|\le h(4\delta^2)$ for affine points. Taking the doubling limit proves invariance of the half-abscissa canonical height, including over further extensions. The isomorphism gives the trace equation $\sum_{i<j}v_iv_j+\sum_i v_i+1=0$. Homogenizing in three separate plane coordinates $[w_i:v_i:z_i]$ gives seven distinct Segre coordinates with coefficient $1$, hence a primitive row $\lambda$ in $\mathbb P^{26}$ with $\|\lambda\|_2=\sqrt7$. The algebraic changes of variables are also checked in Lean. CyclicHeight.lean, lines 6–22 · ChowSpecialization.lean, lines 220–233

**Properness, checked in the written argument.** Both curves below are images of $z\mapsto (S_i+[b_i]z)_i$, with at least one moving factor, through the specified point $P$. If the hyperplane contained the image, its nonempty open subset with all coordinates finite and all abscissae nonzero would satisfy the affine trace identity. This would give an elliptic translate in the closure of the trace surface through that open set. Hyperplane components on the boundary of the Segre chart do not affect this implication. The needed geometric statement is in the **proof** of manuscript Theorem `heron_fixed_class`. Its finite-count conclusion alone would not prove noncontainment for these algebraic translates. Manuscript, lines 126–140

Here is a check of the pole proof for arbitrary translations. Return to $y^2=x^3+B$, $B\ne0$, over $\mathbb C$. A moving integer multiplication followed by a translation is surjective and unramified. At a pole of a moving $y_1$ use the local parameter from the invariant differential. Then $x'_i=2b_i y_i,\ y'_i=3b_i x_i^2$. The pole orders of $x_i,y_i$ at the origin are two and three. If $x_i\sim A z^{-2}$, $y_i\sim C z^{-3}$, the two identities $C^2=A^3,\ -A=b_iC$ give $C=-b_i^{-3}$.

- Three poles would force $b_1^3+b_2^3+b_3^3=0$ with all three multipliers nonzero, impossible by Fermat's theorem for exponent three. Integer multipliers suffice for both height curves. For the manuscript's full version, a dual isogeny parametrizes an arbitrary elliptic subgroup by the fixed elliptic curve. Its multipliers are Eisenstein integers, and the companion Lean file proves the same impossibility over $\mathbb Q(\zeta_3)$.
- With exactly two poles there is a unique term of pole order six in the trace, with a nonzero leading coefficient.
- With only $y_1$ polar, $y_2+y_3=-(B+y_2y_3)/y_1$ vanishes through order two. Thus $y_3(0)=-y_2(0)$ and $x_3(0)^3=x_2(0)^3$. If $x_2(0)\ne0$, put $x_3(0)=\rho x_2(0)$, $\rho^3=1$. The first derivative gives $b_3=-\rho b_2$. If both abscissae vanish, $B+y_2y_3$ vanishes too, so $y_2+y_3=O(z^4)$. The coefficients of $z^3$ in the two ordinates are $4B b_i^3$, giving the same slope relation for some $\rho$. The differential equations with the same initial conditions identify the germs $(x_3,y_3)=(\rho x_2,-y_2)$. The trace now forces $y_2^2=B$, hence $x_2=x_3=0$ identically. This contradicts the existence of $P$ on the open chart. Zero slopes in the two regular factors are covered.

Equality of germs of rational functions on the smooth irreducible parameter curve implies equality globally. This supplies properness for a torsion or nontorsion translate through the same $P$. The manuscript also gives a divisor proof using the corrected associate-slope and triangle arguments. An independent check of that account is that a proper Eisenstein divisor has norm at most one third of the original norm, opposite paired factors cancel, and the three-cycle has product $f(z)f(z+T)f(z-T)=-1$. The pole proof above suffices on its own. FixedTwist, lines 22–37 · Formal pole lemmas · Divisor proof review

## 2. The point-height comparison over all number fields

Let $n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]$, with the ordinary modulus at infinity. Use $h_w=h([w:1])$ with sup norms everywhere, $h_2$ with sup norms at finite places and Euclidean norms at infinity, and $\widehat h=\frac12\lim_{j\to\infty}4^{-j}h_w([2^j]P)$. At the origin, the abscissa $[1:0]$ and the cubic point $[0:1:0]$ have height zero. The weights over every rational place sum to one. Extending the number field preserves absolute heights. On a Segre tensor both local norms multiply exactly, so the three spherical point heights add. Voutier–Yabuta §2 uses the same canonical normalization and explicitly identifies it as half of PARI's `ellheight`. [CVV, §2.2, (2)–(4)](https://arxiv.org/pdf/1605.04801) · [Voutier–Yabuta, §2, p. 5](https://arxiv.org/pdf/1305.6560v4)

**Written proof, verified.** On $F$, doubling on the abscissa is
$[w:z]\mapsto [w^4-2wz^3:4w^3z+z^4]$ by the elliptic tangent formula. For the max of the two output moduli divided by $\max(|w|,|z|)^4$, the upper bounds are $1$ at finite places and $5$ at infinity. For the lower bounds set $z=1$.

- At a finite place with $|w|>1$ the first form has normalized modulus $1$. On the unit disc the forms have no common reduction away from $3$. At $2$ the second is a unit. At $p=3$, if $\operatorname{ord}_3(4w^3+1)>2$, then $w$ is a unit and $4(w^3-2)=(4w^3+1)-9$ has valuation $2$. Otherwise the second form gives the lower bound. Thus the local bound at every place above $3$ is $3^{-2}$, also for ramified extensions.
- At infinity with $|w|\le1$, either $|4w^3+1|\ge1/2$, or $1/8<|w|^3<3/8$ and $|w(w^3-2)|>13/16$. With $|w|\ge1$, let $t=1/w$. If $|1-2t^3|<1/2$, then $|t|>1/2$ and $|t(4+t^3)|>3/2$. The local bound $1/2$ holds also at complex embeddings.

Summing and then telescoping gives
$$
 -\log18\le h_w(2P)-4h_w(P)\le\log5,\qquad
 h_w(P)-\tfrac13\log18\le2\widehat h(P)\le h_w(P)+\tfrac13\log5 .
$$
For $M=\max(1,|w|)$, at finite places $\max(1,|w|,|v|)=M^{3/2}$ by $v^2+v=w^3$. At infinity $t=|v|/M^{3/2}$ satisfies $t^2-t\le1$, whence $t^2\le21/8$. Thus $1+|w|^2+|v|^2\le(37/8)M^3$. Its lower bound is $M^3$. For $|w|\ge1$, the curve gives $|v|\le1+|w|^{3/2}\le1+|w|^2$ and $|w|^3\le |v|^2+|v|$. The lower bound for $|w|\le1$ follows from the coordinate $1$. This proves
$$
 \tfrac32 h_w(P)\le h_2(P)\le\tfrac32 h_w(P)+\tfrac12\log(37/8).
$$
Combining the last two displays yields $3\widehat h(P)-\frac12\log5\le h_2(P)\le3\widehat h(P)+\frac12\log(333/4)$ for *every* algebraic point, since $18(37/8)=333/4$. This derives the needed constants directly without importing a model-dependent Silverman height-difference constant. For a triple, set $H=\sum_i\widehat h(P_i)$, $L=\frac32\log5=2.414156869\ldots$, $U=\frac32\log(333/4)=6.632772193\ldots$, and $J=\log\sqrt7=0.972955075\ldots$. We have
$$
                 3H-L\le h_2(P)\le 3H+U.
$$
The lower bound $3H-3$ and upper error $7$ follow. CyclicHeight, lines 25–43

## 3. The Chow-height step

**Imported algebraic fact, hypotheses checked.** For an integral projective curve $C$ of degree $D_C$, its Chow form $F(U,V)$ has bidegree $(D_C,D_C)$. Specializing either block at a hyperplane meeting $C$ properly gives, up to a nonzero scalar, the Chow form of the intersection cycle including multiplicities. This is D'Andrea–Krick–Sombra, Proposition 1.40, with one projective space, cycle dimension one and both degrees equal to one. Enlarge the field to contain all points of the cycle. Properness was proved in §1. The same specialization at generic $V$ gives a product of $D_C$ linear forms in $U$, up to a scalar. [DKS, §1.4, Proposition 1.40](https://arxiv.org/pdf/1103.4561)

**Written local-to-global argument, verified.** Put $c_m=\tfrac12\sum_{j=1}^m1/j$, $m=26$. For a cycle of dimension $r$ and degree $D_C$, the height is the weighted finite Gauss log-norm plus the weighted archimedean integral of the log-modulus on $r+1$ complex unit spheres, plus $(r+1)D_Cc_m$. This is the Philippon/Fubini–Study convention. The product formula cancels any scalar choice for the Chow form. At a point it gives $h_2$. [DKS, Definitions 2.33 and 2.40](https://arxiv.org/pdf/1103.4561) · [CVV, §2.2, paragraph before Theorem 2.2](https://arxiv.org/pdf/1605.04801)

At finite places, coefficient-wise evaluation at the integral row $\lambda$ cannot increase Gauss norm. At infinity for a complex linear form $\ell$, $\int\log|\ell(U)|=\log\|\ell\|_2-c_m$ with spherical probability measure. Indeed $|U_0|^2$ has the beta $(1,m)$ law by normalizing independent complex Gaussians, and its mean logarithm is $-\sum_{j=1}^m1/j$. This is a complex sphere also at a real place. Apply $|\ell(\lambda)|\le\|\ell\|_2\|\lambda\|_2$ to each factor of the generic row and integrate in $V$. The increase in the uncorrected mean is at most $D_C(\log\|\lambda\|_2+c_m)$. Logarithms of nonzero complex polynomials are locally integrable, for example by local Weierstrass preparation and integrability of $\log|z-a|$ on disks. Homogeneity in each block transfers this to the product of spheres using annuli. Properness makes the exceptional zero set null, so Fubini applies. The change from two correction terms to one cancels the entire $D_Cc_m$. Thus
$$
 h_{\rm Ch}(C\cdot\mathcal H)\le h_{\rm Ch}(C)+D_CJ,\qquad
 h_2(P)\le h_{\rm Ch}(C)+D_CJ .
$$
For the last implication Gauss norms multiply by the residue-field product argument, while archimedean logarithms and corrections add. The cycle height is consequently the sum of geometric point heights with their multiplicities. Each $h_2$ is nonnegative by comparison with the Weil height, so every individual point of the section satisfies the inequality. ChowSpecialization, lines 12–48

**Imported height theorem, checked against its statement.** For an irreducible projective algebraic subvariety $X$ and the essential minimum $\mu_2(X)=\inf\{\theta:\{x\in X(\overline{\mathbb Q}):h_2(x)\le\theta\}\text{ is Zariski dense}\}$, CVV Theorem 2.3 gives
$$
 \mu_2(X)\le h_{\rm Ch}(X)/\deg X\le (1+\dim X)\mu_2(X).
$$
Our $C$ is a closed irreducible curve, being the image of the projective elliptic curve under a nonconstant morphism. Hence $h_{\rm Ch}(C)\le2D_C\mu_2(C)$. There is no rational-density requirement. Arbitrary algebraic torsion and division points are allowed. I verified the exact statement, point-height convention and weights in CVV. The AMS endpoints for the original Zhang and Bost–Gillet–Soulé PDFs returned HTTP 403. The CVV statement and the DKS specialization and metric definitions were directly accessible. [CVV, Theorem 2.3](https://arxiv.org/pdf/1605.04801) · [Zhang, *Positive line bundles on arithmetic varieties*](https://doi.org/10.1090/S0894-0347-1995-1254133-7) · [Bost–Gillet–Soulé, *Heights of projective varieties and positive Green forms*](https://doi.org/10.1090/S0894-0347-1994-1260106-X)

## 4. The uniform bound for the sum

**Written construction and inequalities, verified.** Rank zero gives $H=0$ and $h_2\le U<7$ immediately. In rank one choose a generator of the free image of the subgroup of the three rational points, or of its saturation in the rational Mordell–Weil lattice, and lift to a rational $Q$ before normalization. Finite generation and the structure theorem give $P_i=[n_i]Q+T_i$. All $T_i$ are torsion. We continue to write $Q,P_i,T_i$ for the corresponding points on $F$. Write $\mu=\widehat h(Q)>0$, $s=\sum n_i^2$, so $H=s\mu$ by quadraticity and torsion invariance. [Silverman, *The Arithmetic of Elliptic Curves*, VIII §§4, 9](https://doi.org/10.1007/978-0-387-09494-6)

1. Choose $k$ with $|n_k|=\max_i|n_i|>0$. Put the two fractional parts of $j n_i/n_k$, $i\ne k$, into the $49$ half-open boxes of side $1/7$ in the unit square, for $j=0,\ldots,49$. Two land in one box. Subtracting gives an integer $1\le q\le49$ and integers $a_i$ with $a_k=q$ and $|q n_i/n_k-a_i|\le1/7$. Because $|q n_i/n_k|\le q$, integrality gives $|a_i|\le q$.
2. Let $L_a$ be the image of $z\mapsto([a_i]z)_i$, and set $C=P+L_a$. The pullback of the Segre hyperplane bundle is the tensor product of the three pulled-back plane cubic bundles, of total degree $3\|a\|^2$. Translation preserves this degree, including for constant factors, whose pullback degree is zero. More exactly, with $g=\gcd(|a_i|)$, the map has kernel $F[g]$ of order $g^2$ by Bézout's identity, hence $D_C=3\|a\|^2/g^2$. In particular $D_C\le9q^2\le9\cdot7^4=21\,609$.
3. Put $m=\|a\|^2,\ t=n\cdot a$. Choose any algebraic $Q_0$ solving $[m]Q_0=[t]Q$ by surjectivity of multiplication. Then $P_\perp=P-([a_i]Q_0)_i$ also represents the translate. Multiplying its $i$th coordinate by $m$ gives $[mn_i-ta_i]Q+[m]T_i$. Consequently its sum of canonical heights is *exactly*
$$
 R=\mu\|n-(t/m)a\|^2
   \le \mu\|n-(n_k/q)a\|^2
   \le \frac{2n_k^2\mu}{49q^2}.
$$
The first inequality is least-squares projection onto a real line. The error in the $k$th position is zero. Different division choices differ by torsion. Multiplying by the degree bound gives $D_CR\le18n_k^2\mu/49\le18H/49$.
4. As $S$ varies over torsion on $F$, the points $P_\perp+([a_i]S)_i$ are Zariski dense in $C$, since a nonconstant elliptic homomorphism has finite fibres and a proper closed subset of a curve is finite. Each has sum of canonical heights $R$. Section 2 gives $\mu_2(C)\le3R+U$. Thus $h_{\rm Ch}(C)\le D_C(6R+2U)\le D_C(6R+14)$. This argument controls the height of a nontorsion translate through its residual. It does not assert a uniform absolute bound for the height of all translates of bounded degree.
5. The trace section is proper by §1, so §3 now gives
$$
 3H-3\le h_2(P)\le 6D_CR+15D_C
                  \le(108/49)H+324\,135 .
$$
Here $15\cdot21\,609=324\,135$. Use $H\le(h_2+3)/3$ in the right side to obtain
$$
 13h_2(P)\le49\cdot324\,135+108=15\,882\,723,\qquad
 h_2(P)\le1\,221\,747+12/13<1\,221\,748.
$$
It follows that $H\le(1\,221\,748+3)/3=407\,250+\tfrac13<407\,251$. Eliminating $h_2$ without the final rounding gives $H\le5\,294\,254/13$. Only one packet has been used. RankOneCutoff, lines 17–35

## 5. The independent bounds for the generator and class

**Correct, written and imported.** On the direct curve $C_n=T+L_n$ all torsion parameters give torsion triples, hence $\mu_2(C_n)\le U$ and $h_{\rm Ch}(C_n)\le2UD_{C_n}$. Its degree is $3s/\gcd(|n_i|)^2\le3s$, and it meets the trace properly by §1. Section 2 and specialization yield
$$
 3s\mu-L\le h_2(P)\le D_{C_n}(2U+J)\le3s(2U+J).
$$
Since $s\ge1$,
$$
 \mu\le2U+J+\frac{L}{3s}
 \le3\log(333/4)+\tfrac12\log35
 =15.043218417\ldots<15.047 .
$$
The notes' rational exponential estimates $\log(333/4)<4.423,\ \log35<3.556$ also give strict inequality. This direct-curve argument would allow $H=s\mu$ to grow with $s$. Section 4 supplies the additional control. CyclicHeight, lines 43–57

The physical rank-one assertion used here covers the stipulated “at most one.” In the physical dictionary the negative of the sum of the three marks is the image under the dual 3-isogeny of $S=(12A,-36N)$ on $Y^2=X^3-432D$, with $A=(a+b+c)^2-(ab+bc+ca)>0$ and $N=(a+b+c)A-abc$ on raw products. I checked the divisor argument: the interpolating quadratic cuts out the three specified marks and the dual image with their multiplicities, while its sole pole has order four at the origin. Positivity gives $3/4<Y(S)^2/X(S)^3<9/8$ and $X(S)>0$. Good primes $p\equiv2\bmod3$ give group order $p+1$, and prime-to-$p$ torsion injects upon reduction. Taking appropriate prime congruences as in the note bounds the rational torsion order by a divisor of six. The strict window excludes order two and order three by $Y=0$ and $3X(X^3+4b)=0$, respectively, for the coefficient $b=-432D$. At order six let $x(3S)^3=-b$. A nonzero abscissa of $2S$ would give $(x(2S)/x(3S))^3=4$, impossible rationally. If $x(2S)=0$, doubling gives $X(S)^3=8b$, hence the excluded endpoint $9/8$. The finite isogeny kernel now implies that the mark sum is nontorsion. The cap for $H$ itself also handled rank zero directly. TransversalIsogeny, packet sum and torsion window · Algebraic checks

For the class bound, take the sixth-power-free signed integer $d$, and put $\ell=\log|d|$. The rational generator on the original twist maps to a rational nontorsion point on $y^2=x^3+b$, $b=16d/k^6,\ k\in\{1,2\}$. Only the exponent of 2 may need reducing, and $|b|\ge|d|/4$. Voutier–Yabuta Theorem 1.2 assumes precisely a rational nontorsion point and a sixth-power-free integral $b$. Their Lemma 4.1/Table 1 gives $c_p\in\{1,2,3,4\}$ for $p>3$, so Theorem 1.2(a)–(d) exhausts the possibilities. In the mixed case (d),
$$
 \mu>\tfrac1{36}\log|b|-c,\quad
 c=0.2247\ (b<0),\quad c=0.2262\ (b>0).
$$
The largest cost after reducing the coefficient is $0.2262+\log4/36=0.264708177\ldots<0.27$. In (a), (b), (c) the coefficients are respectively $1/6,1/24,1/18$; inserting the signed constants in the theorem and including the corresponding cost of $\log4$ gives a maximum less than $1.524<2$. Thus for $\ell\ge144$ these branches give $\mu>\ell/24-2\ge\ell/36$. In all cases $\mu>\ell/36-0.27$ in that range. Combining both inequalities gives $\ell<36(15.047+0.27)=551.412<552$. The case $\ell<144$ already suffices. Voutier–Yabuta is applied over $\mathbb Q$ before the sextic normalization. [Voutier–Yabuta, Theorem 1.2, §2 and Table 1](https://arxiv.org/pdf/1305.6560v4)

## 6. What the local Lean files prove

I read the sources and kernel logs without running Lean. The local SHA-256 digests of the three focal files match the logs (prefixes `7f2e8911`, `8faad433` and `9cf4fc6c` in the order below). The same holds for the fixed-twist and Eisenstein sources. The recorded focal declarations list only subsets of `propext`, `Classical.choice` and `Quot.sound`. Their logical hypotheses are material.

| Source | Checked statement relevant here | What its hypotheses leave to the written proof |
|---|---|---|
| RankOneCutoff.lean | `point_comparison_constants` proves $L\le3,\ U\le7,\ J\le1$. `packet_height_cap` takes five real variables and the five inequalities $D_C\le9\cdot7^4,\ D_CR\le18H/49,\ 3H-3\le h_p,\ h_C\le6D_CR+14D_C,\ h_p\le h_C+D_C$, and proves $h_p\le1\,221\,748$. `physical_fixed_equations` separately checks curve equations, column trace and the completion denominator in its grid model. | The cap declaration constructs no curve, no Dirichlet vector and no Néron–Tate or Chow height. Its five assumptions are supplied by §§1–4. The subsequent grid-height transfer has its own cap hypotheses. |
| CyclicHeight.lean | `minimal_model` and `minimal_trace` give polynomial equivalences. `minimal_duplication` proves two scaling identities for the doubling polynomials. `archimedean_upper/lower` give real scalar bounds from explicitly stipulated inequalities. `logarithm_certificates` checks three rational truncation inequalities. `generator_height_cap` takes the upper, lower, numerical and sign hypotheses and yields $\mu<15047/1000$. `absolute_class_bound` assumes that cap and the conditional lower bound for $\ell\ge144$ and proves $\ell<552$. There are also elementary denominator-residue and $\epsilon$-threshold lemmas. | The source does not identify a group-law endomorphism with the polynomials, sum the local estimates over places, take the Néron–Tate limit, prove the rational generator is nontorsion, or prove Voutier–Yabuta. |
| ChowSpecialization.lean | It proves the nonarchimedean evaluation, scaled homogeneous row bound and actual two-row Gauss specialization, with the log estimate for a nonzero specialization. It proves Cauchy–Schwarz, log-product integration under the stated assumptions, and the two-row integral inequality from the a.e. factorizations, one-form means, nonvanishing and integrability. It evaluates the scalar beta-tail integral, computes $\|\lambda\|_2=\sqrt7$, and proves the finite-sum correction cancellation with nonnegative weights of total archimedean mass one. | No Chow form of an actual curve occurs in the global lemma. Proper-intersection specialization and multiplicities, the spherical probability law, log-integrability, Gauss multiplicativity, place assembly and Zhang are written or imported. |
| FixedTwist.lean and EisensteinFermatThree.lean | The first checks the trace identities, leading pole coefficient, contradictions for two and three poles and the exact zero-abscissa conclusion for one pole for formal power series satisfying the stated differential identities. It also checks physical membership. The second proves that three nonzero cubes cannot sum to zero in the Eisenstein field. | Uniformization, passage to germs, orders of poles, interpretation on a translate and extension of the germs to a global identity use the written argument. |

The distinction is explicit in the manuscript at lines 296–300. All the implications above fit together in ordinary mathematics. No local theorem checked here states the full cap on actual algebraic packets as a single Lean proposition. Manuscript · Packet log · Cyclic height log · Chow log

## 7. Numerical and exact controls

I used the supplied PARI/GP with 60 decimal digits and exact rational group operations. In the table $G$ is the stated generator for the test, $P_i=[n_i]G+T_i$, and $a$ is obtained from the first $q\le49$ meeting the approximation inequalities. Only the first row satisfies the trace.

| $d$ | Generator, multipliers and offsets | Direction and degree | $\widehat h(G)$ | $H$ | $h_2(P)$ | $R$ |
|---:|---|---|---:|---:|---:|---:|
| 432 | $(24,144)$, $(1,2,3)$, none | $(1,2,3)$, 42 | 0.075053448 | 1.050748266 | 4.590770394 | 0 |
| −18 | $(9,21)$, $(2,-4,6)$, none | $(1,-2,3)$, 42 | 0.942464154 | 52.777992616 | 158.369630552 | 0 |
| 32 | $(4,24)$, $(0,2,-4)$, $(T,T,O)$ with $T=(-8,0)$ | $(0,-1,2)$, 15 | 0.326617339 | 6.532346775 | 21.326587184 | 0 |
| 49 | $5(-7,21)$, $(1,8,15)$, $(O,T,-T)$ with $T=(0,28)$ | $(0,1,2)$, 15 | 11.178447253 | 3241.749703274 | 9726.915410227 | 13.414136703 |

The absolute height computation is reproducible without choosing an integral basis for the sextic field. For a finite rational mark let $W=X^3/(64d)=A/B=w^3$ in lowest terms with $B>0$. Then $h_w=\log\max(|A|,B)/3$, and the finite contribution to $h_2$ is $\frac12\log B$. The archimedean contribution is
$$
 \tfrac12\,\underset{\sigma}{\mathrm{average}}\ 
 \log\!\left(1+|W|^{2/3}
            +\left|\frac{Y}{8\,\sigma(\sqrt d)}-\tfrac12\right|^2\right).
$$
There are two equally weighted signs of $\sqrt d$ for nonsquare $d$, and one value for the chosen rational square root otherwise. I used the positive root for $d=49$. To test *all* finite places of the doubling inequality simultaneously, the cubed normalized forms have primitive input $A,B$ and output $A(A-2B)^3,\ B(4A+B)^3$. Their gcd must divide $3^6$. The archimedean normalized max is the cube root of the max absolute output divided inside the cube root by $\max(|A|,B)^4$.

For each row I tested these local bounds, the global one-step duplication and its telescoped inequalities, the archimedean plane norm bound, the individual and Segre canonical-height comparisons, $H=\sum_i\mathrm{ellheight}(E,P_i)/2$, the direction/degree/residual bounds and the canonical and spherical heights of explicit torsion shifts of $P_\perp$. In the $d=49$ row $Q_0=38(-7,21)$ is a rational division choice. It gives the nonzero residual free coefficients $(5,2,-1)$ relative to $(-7,21)$. The $d=32$ row also tests a constant, nonidentity torsion projection; its double is the origin. There were **zero failed inequalities**.

For $d=432$, exact group arithmetic gives the three specified marks $(24,144),(-12,72),(-8,-80)$ and trace $-6912$. The direct and auxiliary curves coincide here, $D_C=42,\ R=0$. On that very curve the parameter $2G$ instead has trace residual $\sum Y_iY_j+6912=-572832/25$, an exact properness witness. The point satisfies both final caps, the generator/class inequalities, and even $h_2(P)<42J=40.86411\ldots$, which verifies the specialization bound at this point using $h_{\rm Ch}(C)\ge0$. On the fixed cubic, taking the order-three parameter (A=(0,0)) on that curve gives ((A,-A,O)) with spherical height (	frac12log2<U), an exact torsion-parameter check. Two negative abscissae exclude a physical positive packet for the original triple. The numerical tests evaluate point heights and their stated geometric upper bounds. I did not compute a degree-42 Chow form or its integrals numerically.

## 8. Strongest established statement and remaining scope

**Established.** For every nonzero rational $d$, every affine algebraic triple on the trace surface of $E_d^3$ with three nonzero abscissae and marked rank at most one modulo torsion satisfies the manuscript's single-packet caps. Only the generator/class estimate needs a rational nontorsion generator and a signed sixth-power-free representative for the class. In particular all these bounds apply to every physical cyclic packet in the stated problem. Keeping the original local constants throughout §4 even gives
$$
 H\le
 \frac{21609\bigl(3\log(333/4)+\tfrac12\log7\bigr)+\tfrac32\log5}
      {3-108/49}
 =386\,575.007733\ldots<386\,576.
$$
This refinement is optional for the 116-class application. No weaker replacement cap is needed.

**Written but unchecked by Lean.** The height and curve attachments listed in §6, the two cited geometric height theorems, the global pole interpretation, and the application of Voutier–Yabuta remain outside the focal formalization. I verified their statements or written derivations and the hypotheses used here. I did not independently verify the proofs of the published theorems, rebuild Lean, or recertify the rank and sieve computations for the 116 classes. There is no outstanding mathematical step in the external height input for that exclusion.
