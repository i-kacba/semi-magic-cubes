# Referee report on the Gram matrix of a line

## Verdict

The exact height and Gram identities, and all three finite-place pairing formulas, are correct. I found no missing finite branch. The four nine-cell shapes and the pairing formula are valid in the additive-grid coordinates, with the qualifications below. The uniform floors survive, including the displayed numerical inequalities over $\mathbb Z$ and $\mathbb Z[\omega]$. Their proof can give substantially smaller constants.

Several real-place endpoints fail on primitive integral lines. The defect can exceed $0.260$, and $\delta_\infty$ can be less than $-0.7433$. The checked upper endpoint $0.990$ and some four-decimal height endpoints also fail literally. The exact-log interval for $R_\infty$ remains unproved. The replacements in [Safe inequalities](#safe-inequalities) are uniform. The original [report](../gramproof/REPORT.md) was read-only.

| Claim | Verdict |
|---|---|
| Theorem A | Correct with a projective convention at torsion iterates. The local closed forms at 2 and 3 are correct. The asserted tight real ranges in §2 are experimental and include inward-rounded endpoints. |
| Theorem B, $p\ge5$, including $p\mid d$ | Correct as stated. The proof below covers the other pairs, zero minimum depth, and singular reduction. |
| Theorem B, $p=3$ and $p=2$ | Both correct as stated. The $R_3$ set can be proved exactly. |
| Theorem B, real place | Exact formula, crude bounds and large-excess limit correct. Checked defect and $\delta_\infty$ intervals wrong as universal inequalities. |
| Corollary C | Exact identities correct. Use corrected bounds below. Some checked endpoints and the printed $d<0$ proven diagonal lower endpoint are false literally. |
| Corollary D | Uniform in the integer and Eisenstein coefficients. Include the real depth in the lower-bound proof to justify the rounded $0.5057$ and improve all floor constants. |
| Lemma 6.1 and Theorem 6.2 | Correct. There are 50 sublevels, including the empty sublevel, and 49 possible minimum-set complements. |
| Pairing of two cells | Correct on a common transversal of the additive grid, with the exact residuals or the corrected inequalities. |

## 1. Theorem A and the local corrections

Use the absolute logarithmic Weil height and normalize $\hat h\sim h(x)/2$. Write $D=ds^6$ with $s>0$ and $d$ sixth-power-free. For $t=x^3/(16D)$, ordinary duplication gives $x(2Q)=x(x^3-128D)/(4(x^3+16D))$. In homogeneous $t$-coordinates the map is

$$
F(U,W)=\big(U(U-8W)^3,\ 64W(U+W)^3\big).
$$

The two forms have no common zero on $\mathbb P^1$ in characteristic zero. In particular $-1$ maps to $\infty$, and $\infty$ is fixed. With $\|(U,W)\|_v=\max(|U|_v,|W|_v)$, define

$$
\Psi_v([U:W])=\tfrac16\log\frac{\|F(U,W)\|_v}{|64|_v\|(U,W)\|_v^4}.
$$

This is the report's affine expression. Its continuity on compact local projective space gives boundedness. For all $p\ge5$, the forms have no common zero in the residue field, since $9$ and $64$ are units. Thus $\Psi_p=0$ over every finite extension of $\mathbb Q_p$, independently of $D$ or minimality of the curve. Apply the product formula to $64$, telescope $4^{-n}h(t(2^nQ))$, and use $h(t)=3h(x)+O_D(1)$. This yields

$$
\hat h(Q)=\tfrac16 h(t(Q))+\sum_v\Xi_v(t(Q)),\qquad
\Xi_v(t)=\sum_{n\ge0}4^{-n-1}\Psi_v(F^nt).
$$

Over a number field the sum uses $[K_v:\mathbb Q_v]/[K:\mathbb Q]$ and local absolute values extending the ordinary ones. The quotient definition also proves the formula for a torsion orbit, with $h(\infty)=0$. At $t=-1$, the corrections are $\log 2/3,-\log 3/4,\log 3/4-\log 2/3$, respectively. At $t=0$ the corrections vanish. On the curve these cases include points of orders two and three. The report's affine numerical routine stops at $t=-1$, so its experiment does not cover that extension of the formula.

**At 2.** For $v_2(t)\le0$, the correction per iterate is $\Psi_2=\log 2$, and the next valuation is strictly negative. At valuation 1 it is $\log 2/3$ and the next valuation is $-2$. At valuation 2 it vanishes and the valuation stays 2. At valuation at least 3 it vanishes and the valuation grows by at least 3, with $t=0$ fixed. Geometric summation gives $\Xi_2/\log 2=1/3,1/6,0$ in the stated cases. The calculation applies at the unramified prime of $\mathbb Q(\omega)$ above 2.

**At 3.** A unit $t=-1\bmod 3$ is the only nonzero class for $\Psi_3$. Write $m=v_3(t+1)$. Since $t-8=(t+1)-9$, the minimum of the two relevant valuations is $\min(m,2)$, and $\Psi_3=-(\log 3)\min(m,2)/2$. For $z=t+1$ the numerator of $F(t)+1$ is $(z^2+18z-27)^2$ and its denominator is $64z^3$. The valuations at $m=1,2,\ge3$ give next $v_3(t+1)=1,0,<0$, respectively. The zero-correction region is forward stable. This yields exactly $\Xi_3/\log 3=-1/6,-1/4,0$ as in the report. At $m=\infty$ use the fixed point $\infty$ after duplication.

**At the real and complex places.** For real $t\ge1$ the two branches of $\Psi_\infty$ are

$$
f_1(t)=\tfrac12\log(t+1)-\tfrac23\log t,\qquad
f_2(t)=\tfrac12\log|1-8/t|-\log 2.
$$

The first decreases, and the second increases for $t>8$. The crossing is between 88 and 89 and gives the claimed minimum, about $-0.74075073$. On $[-1,1]$ the first branch gives a lower bound $-\log 2$ for $t\ge-3/4$, and the second gives a larger lower bound on $[-1,-3/4]$. For $t=-r\le-1$, the second branch is $-\log 2+\frac12\log(1+8/r)$. The upper bound $\log(3/2)$ follows on the whole complex plane by bounding $\|F(t,1)\|$ by $729\max(1,|t|)^4$. It is attained at $t=-1$.

Use the explicit constants

$$
B_+=\log 2+\tfrac12\log(11/10),\quad B_-=\log 2,\quad
B_{\mathbb C}=\log(10/3),\quad U=\tfrac13\log(3/2),\quad L_\pm=B_\pm/3.
$$

At real points $-B_{\operatorname{sgn}D}\le\Psi_\infty\le 3U$. For $D>0$, use $f_1(88)>f_2(88)=-B_+$ and the two monotone branches. For complex $t$ with $r=|t|\le1$, split at $1/8$ to get $\Psi_\infty\ge\frac12\log(7/8)$ from the first and second branches. For $1\le r\le25/2$, one of $|t+1|,|t-8|$ is at least $9/2$. The smaller of the two branch lower bounds from this fact is $\log(3/\sqrt{2r})-\log 2\ge-\log(10/3)$. For $r\ge25/2$ use $|t-8|/r\ge9/25$. This proves the claimed crude complex bound with room to spare. For each of these estimates, after $m$ terms the absolute tail is at most $\max(B,3U)4^{-m}/3$. In particular $-L_\pm\le\Xi_\infty\le U$.

The stated sharper real and complex ranges come from scans. For example the negative-real upper endpoint $0.04360$ is exceeded even by the mark $P_a$ of $(63,50,50)$, with $\Xi_\infty=0.04360400926089\ldots$. Its value near $t=-1$ is consistent with the exact evaluation above.

**Passage to the Gram matrix.** The marks have $t(P_a)=4b^3c^3/D$. The chord slope is $-2(a^2+ab+b^2)/c$. At $a=b$ the tangent has the same slope since $y(P_a)=-4c^3\ne0$. Therefore $S_c=P_a+P_b$ has $x(S_c)=4N_c/c^2$ and $t(S_c)=4N_c^3/(c^6D)$. A finite pair sum is guaranteed by $y_a+y_b=-8c^3\ne0$. Polarization gives $2\langle P_a,P_b\rangle=\hat h(S_c)-\hat h(P_a)-\hat h(P_b)$. Applying the product formula to the three primitive or nonprimitive homogeneous coordinates gives the displayed sum of $\mu_c(v)$, including when $N_c=0$.

## 2. Finite-place terms

Use $k,x$ for the numerical depths in units of $\log p$, including in the formal-group notation below. Put $V=v_p(D)$, $f=v_p(4)$, and $(\alpha,\beta,\gamma)=v_p(a,b,c)$. Direct valuation gives the two expressions in §3 of the report

$$
e_a=(V-f-3(\beta+\gamma))^+/6,\quad
6\mu_c/\log p=\min(f+3(\beta+\gamma),V)+\min(f+3(\alpha+\gamma),V)
-\min(f+3v_p(N_c),6\gamma+V).
$$

If two coefficients are nonunits, $D$ is a unit by primitivity. Three unit coefficients give equal depths. If only $c$ is a nonunit and $V>0$, the only possible excess is at $c$, of size $x=\min(V-f,3\gamma)/6$, since $V\ge f$ here. This proves the finite tropical condition directly. The packet relation gives an alternative proof without the valuation distribution of the coefficients.

**$p\ge5$.** With all coefficients units and $V>0$, the curve modulo $p$ is $y^2=x^3$. The two marks are smooth and their sum is smooth or $O$ on this reduction. The denominator $c^2$ is a unit, so the sum stays finite and $N_c$ is a unit. One can use the addition law on the cusp with parameter $-x/y$ on its smooth locus to see this without a minimal-model assumption. At $V=0$ and $\gamma>0$, $D\equiv(a^3-b^3)^2$, hence $a^2+ab+b^2$ and $N_c$ are units when $a,b$ are units. If $V=0$ and two coefficients are nonunits, each bracket is zero or has third minimum zero as follows. For the pair opposite a unit coefficient the second entry of the third minimum is zero. For a pair opposite a nonunit, the other two coefficients consist of a unit and a nonunit, so its $N$ is a unit.

For $V>0$ and only $c$ a nonunit write $u=a^3-b^3$, $m=v_p(u)$, $T=a^2+ab+b^2$, and $C=c^3$. Then $D=u^2-2uC+C^2-4b^3C$. In type 1, $T\equiv3a^2\ne0$, forcing $v_p(N_c)=0$ and $\mu_c=2x\log p$. In type $\omega$, $a-b$ and $a+b$ are units, $v_p(T)=m$, and $p\equiv1\bmod 3$. If $V<3\gamma$, then $2m=V$ and $v_p(N_c)=V$. If $V=3\gamma$, $2m\ge3\gamma$ gives $v_p(N_c)\ge3\gamma$. If $V>3\gamma$, cancellation forces $2m=3\gamma$. Writing $\eta=a/b\bmod p$, the leading factor $N_c/(c^3 b)$ is $4/(\eta-1)^2-(\eta+1)=-\eta^2/3\ne0$. In all three cases the last minimum is $3\min(3\gamma,V)$, and $\mu_c=-x\log p$.

For the other pairs, $N_a=-bu+c(b^3-u)+c^2(3b^2+2bc+c^2)$. If $m>\gamma$, this has valuation $\gamma$. If $m\le\gamma$, the valuation is at least $m$ and $V=2m$, so this is enough for the two minima to agree. The proof is symmetric for $N_b$. It includes $m=\gamma$ with cancellation and all fractional-depth cases $p\mid d$. Singular specializations of the normalized model need no separate local correction: $\Psi_p=0$ applies on all points.

**Corrected L2 and L3.** At $p\ge5,\ p\nmid d$, $V=6v_p(s)$, so $v_p(s)=k+x$. If $k>0$, $\gamma=2x$. If $k=0$, $\gamma\ge2x$. In the twisted chord formula of §3.3, the root $\zeta$ matching $b/a\bmod p$ makes the numerator $N_\zeta$ a unit. Its depth is $v_p(s)+\gamma$. Every other root has the type-$\omega$ valuation calculation just given, after replacing $a$ by $\zeta'a$ in the formula. Its depth is $k$ if $k>0$ and $\gamma-2x$ if $k=0$, including equality $\gamma=2x$. Thus the maximal root is unique. For a concrete strict example, take $(a,b,c)=(1+7^3,1,7^5)$. At 7, $V=6,\ k=0,\ x=1,\ \gamma=5$. The wrong roots have the originally advertised depth $k+3x=3$, while the matching root has depth 6. At an all-equal positive good-prime depth $k$, $z=-x/y$ and $w=-1/y=z^3+O(z^9)$, and the packet relation gives $\sum_i w_i=-16d\prod_i w_i$. Writing $z_i=p^k\tau_i$ gives $\sum_i\tau_i^3=0\bmod p$, with all $\tau_i$ units. Thus $\tau_i+\zeta\tau_j\ne0\bmod p$ for all available $\zeta$, proving L3.

**$p=3$.** If all coefficients are units, $V>0$ requires all three equal mod 3 and then $D\equiv-3\bmod9$. The numerator $N_c$ is a unit in this case, since $T\equiv0\bmod3$ and $c^3(a+b)$ is a unit. If only $c$ is a nonunit and $V>0$, then $a=b\bmod3$, $v_3(T)=1$ by $T=(a-b)^2+3ab$, and $v_3(N_c)=2$. Thus $\mu_c=(2x-1)\log 3$, and the other-pair argument above still applies. At $V=0$ the argument about nonunits and the third minimum is the same as for $p\ge5$. This proves the formula for every pair.

**$p=2$.** Three odd coefficients give $V=0$ and no correction in $\mu$. With two even coefficients $V=0$. Opposite the odd coefficient $6\gamma+V=0$ in the third minimum. Opposite either even coefficient its $N$ is odd, giving $-(\log 2)/3$. With just $c$ even, $V\ge2$ and $N_c$ is odd, giving $(2x+1/3)\log 2$. For either other pair use the expansion of $N_a$ from above. If $m>\gamma$ its valuation is $\gamma$, and if $m\le\gamma$ then $V=2m$ so $\min(2+3\gamma,V)=\min(2+3v_2(N_a),V)$. Both give $+(\log 2)/3$, including when $V=2$ and there is no excess. This proves the three cases of $\delta_2$.

**Residuals at 2 and 3.** At 2 all contributions cancel except for the pair opposite the unique even coefficient. For that pair the two marks have $v_2(t)=2+3\gamma-V$ and the sum has $v_2(t)\le0$. Consequently $R_2/\log 2=2/3-2\Xi_2(P_a)/\log 2$. For the two other pairs in this parity branch the sum has the same $\Xi_2$ as the non-opposite mark with exponent $2+3\gamma-V$. This follows from $v_2(N_a)=\gamma$ or, when $m\le\gamma$, from both valuations being at least 2. With two even coefficients, $\Xi_2$ of all marks is zero, and $\Xi_2$ of a sum compensates $-(\log 2)/3$ exactly when its opposite coefficient is even.

At 3 and $V>0$, all-unit lines have $V=1$ and all relevant $\Xi_3=0$. With only $c$ a nonunit, $\Xi_3(P_c)=\Xi_3(S_c)=0$. The other two marks can contribute only at $V=3\gamma$. If $2m=3\gamma$ both $v_3(t+1)=0$. If $2m>3\gamma$, the valuations of $(u-C)^2/D$ and $(-u-C)^2/D$ either coincide or are both at least 2. Thus the two $\Xi_3$ values agree. For each other pair, $m\le\gamma$ gives both corresponding $t$-valuations positive. In the case $m>\gamma$, the ratio $t(S_a)/t(P_b)=(N_a/(a^3c))^3$ is the cube of a unit congruent to 1 mod 3, hence 1 mod 9. This preserves $\Xi_3$, since $t$ for both is either nonunit or the two unit values have the same $v_3(t+1)$ up to the cutoff at 2. By symmetry this also proves $R_3=0$ for the other pair.

When $V=0$, a nonzero $\Xi_3$ requires a unit $t\equiv-1\bmod3$ and equals $-(\log3)/4$, because $v_3(t+1)$ is even. For all units with mixed signs mod 3, the minority mark is the only one with that correction. Only pairs containing it have a sum with $t\equiv-1\bmod3$, by reducing $N$ and the denominator. With one nonunit and $V=0$ the other two coefficients have opposite signs mod 3, and the same statement holds with the mark opposite the nonunit. For instance, for a pair opposite a unit $a$, $N_a\equiv-bu\equiv-1\bmod3$, $a^6D\equiv1\bmod3$. With two nonunits all the corrections vanish. It follows that

$$
R_2\in\{0,1/3,2/3\}\log 2,\qquad
R_3\in\{0,-1/2,-2/3,-1\}\log 3.
$$

Both sets are attained on the independent sample. The 2-adic and 3-adic pointwise sets for $d=68,181,199$ follow as in §2 of the report. In detail the 2-adic exponent is $3v_2(x)-4-v_2(d)$, and for $d=199,\ v_2(x)\ge2$ would make $4(x/4)^3+199\equiv3,7\bmod8$. At 3, for $d=181,199$ the simultaneous requirements $v_3(t)=0$, $v_3(t+1)>0$ would give $x^3\equiv2\bmod9$. For $68$ the positive valuation of $t+1$ is even. Inserting these facts in the residual formulas proves the displayed per-class sets as inclusions. In particular $R_2=0$ on $199$, and the $-2/3$ option for $R_3/\log3$ drops out on $68$.

## 3. Real place and Corollary C

**Tropical defect.** Order the cubed magnitudes so $|a|^3/|b|^3=\lambda\ge1$ and $|c|^3/|b|^3=w\le1$. The ratio whose logarithm divided by six is the defect is

$$
\frac{\max(|D|/|b|^6,4\lambda w)}{\max(|D|/|b|^6,4w)}\le\lambda .
$$

Put $J=2+\sqrt 8$. For $\lambda\ge J$, $D/|b|^6\ge(\lambda-1-w)^2-4w\ge\lambda(\lambda-4)>0$. The ratio is then at most $\max(1,4/(\lambda-4))\le J$. For $D<0$, the same argument gives $\lambda<4$. The exact suprema are $(\log J)/6$ for $D>0$ and $(\log4)/6$ for $D<0$. For the first take $b=c=1$, $a^3=J$, where $D=4$, and approximate by rational lines. For the second let $a^3\uparrow4$ with $b=c=1$. In particular $(1690,1000,999)$ gives $0.2610414638\ldots$ and $(16904,10000,10001)$ gives $0.2621768793\ldots$. Both are primitive with distinct positive coefficients. The report's $(\log8)/6$ bound still holds.

**Crude archimedean inequalities.** With $H=\max|a_i|$ we have $-3H^6\le D\le5H^6$. The lower bound follows from Cauchy–Schwarz on the three cubes. The upper bound follows from separate convexity in each cube and evaluation at the vertices. Also $|N_c|\le11H^4$. When $|c|<H/2$, the square of $a^2+ab+b^2$ is at least $9H^4/16$ and $|c^3(a+b)|\le H^4/4$. The real numerator in $\mu_c$ is then at least $4(5/16)^3H^{12}\ge H^6|D|/64$. For $|c|\ge H/2$ the second entry in that numerator gives the same lower bound. Thus the original real inequalities hold with the exact constants

$$
0\le \hat e_i(\infty)\le(\rho+\tfrac16\log4)^+,\qquad
-\rho-\tfrac16\log64-\tfrac13\log5\le\mu_c(\infty)
\le 2\rho+\tfrac16\log5324,\qquad
\rho=\tfrac16\log(H^6/|D|)\ge-\tfrac16\log5 .
$$

**The checked ranges and the cusp limit.** With the pair opposite $c$, the distinct positive line $(10000,10001,15934)$ gives $D>0$ and $\delta_\infty=-0.7439300294\ldots$, below both lower endpoints in the report. The witness comes from the positive sextic branch near $a=b$, where $t(S_c)\simeq1$. The line $(1,1,2)$ gives $0.9901244575\ldots$ for the pairs opposite either unit. The more precise checked upper $0.9897$ and the displayed $0.990$ therefore both fail. The $D<0$ checked lower endpoint $-0.6931$ is crossed as the two equal magnitudes and the third approach $a=b=1,c^3=4$ from $D<0$. The exact-log $R_\infty$ interval $[-\frac23\log 2,\log3]$ was consistent with my adversarial search. Its status is still empirical. Its inward decimal upper endpoint $1.0986$ is exceeded on the rational cusp stress cases in the output.

For the large-excess limit, normalize $H=1$. The defect bound implies that $x_{\infty,c}\to\infty$ forces $c$ to be the smallest coefficient in magnitude eventually. Then $D\to0$ and $c\to0$, since a positive lower bound for $|c|$ would bound all depth differences. Consequently $a,b$ approach equal unit magnitudes with the same sign. With

$$
B_i'=\max(|D|,4|a_j a_k|^3),\quad B_{\min}'=\min_i B_i',
\quad M_c'=\max(4|N_c|^3,|c|^6|D|),\qquad
e^{6\delta_\infty}=\frac{M_c'(B_{\min}')^2}{B_a'B_b'(B_c')^2},
$$

we have $B_a'/B_b'\to1,\ B_c'\to4,\ N_c\to9$. This proves the limit $\log3-(\log2)/3$. The finite offsets need not sum to its negative. For example on $(n+1,n,1)$ the pair opposite 1 has $x_{2,c}=x_{3,c}=0$ and $\delta_3=0$ throughout. The equality between the real limiting constant and the negative sum of two *possible* finite offsets is arithmetic on the displayed logarithms. A product-formula cancellation of those offsets on cusp families does not follow.

**One uniform replacement for $\delta_\infty$.** The following uniform bounds hold

$$
-\tfrac{25}{6}\log2\le\delta_\infty\le\tfrac{15}{6}\log2 .
$$

To see this use the displayed ratio and $H=1$, taking $|a|\ge|b|$. First $\max B_i'\ge1/2$: if two coefficients exceed $1/2$ one product gives this bound, and otherwise $|D|\ge(3/4)^2-1/16=1/2$. All $B_i'\le5$. Also $M_c'\le5324$. A useful auxiliary identity, with $W_0=a^3+b^3-c^3$, is

$$
N_c=(a+b)W_0+ab(a^2+3ab+b^2),\qquad W_0^2=D+4(ab)^3 .
$$

If $|D|\le|ab|^3$, then $ab>0$ and $|W_0|\le\sqrt5|ab|^{3/2}$. For $z=|a+b|/\sqrt{ab}\ge2$, $z^2+1-\sqrt5 z\ge z^2/8$, giving $N_c\ge ab(a+b)^2/8$.

- If $c$ is smallest, $B_c'$ is largest and $(B_{\min}')^2/(B_a'B_b')\in[1/J,1]$. If $|c|<1/2$, use $M_c'\ge4(5/16)^3$. Otherwise all coefficients have magnitude at least $1/2$. The auxiliary inequality when $|D|\le|ab|^3$, or $|c|^6|D|$ when $|D|>|ab|^3$, gives $M_c'\ge2^{-13}$. The ratio is thus between $1/(25J2^{13})$ and $4\cdot5324$.
- If $|c|\ge|b|$, $B_b'$ is largest and $B_{\min}'/B_c'\ge1/J$. When one of $|a|,|c|$ is below $1/2$, $|D|\ge1/2$ and $M_c'\ge1/128$ by the earlier bounds. Otherwise put $B=\max(|D|,|b|^3)$. Then $B/2\le B_a'\le4B$, and $|W_0|\le\sqrt{5B}$ gives $|N_c|\le (2\cdot 5^{2/3}+5)B^{1/3}\le11B^{1/3}$. Thus $M_c'\le5324B$. For $|D|>|ab|^3$, $M_c'\ge B/512$. For $|D|\le|ab|^3$, $N_c\ge |b|/64$ and $M_c'\ge B/65536$. The ratio is at least $1/(65536\cdot20J^2)$ and at most $4\cdot5324$.

These intervals are contained in $[2^{-25},2^{15}]$. The bound supplies a proof of absolute error in the tropical leading terms even without sharp real ranges.

**Corollary C.** Summing the local maxima gives the exact identity

$$
K+\sum_i X_i = \tfrac16\log\max(|D|,4M^3)-\tfrac13\log2\,[2\mid D],
\quad M=\max(|ab|,|bc|,|ca|).
$$

Indeed whenever $V>0$, at least two coefficients are units, and the maximum finite depth is $(V-v_p(4))/6$. The estimate $\max(|D|,4M^3)\ge H^6/2$ was proved above, and $\max(|D|,4M^3)\le5H^6$. In particular the interval $[\log H-(\log8)/6,\log H+(\log5)/6]$ holds. The generic-line sentence should be read conditionally on $X_i=0$ for all $i$. There is an open real set of normalized lines with positive excess, for example near $(1,1,0)$, away from $D=0$. There is also a $7$-adic open set with positive excess. The claim that the original omitted-place $O_d(1)$ is false for fixed $d$ is unestablished by the supplied data. Large contributions as $d$ varies do not decide a fixed-$d$ statement.

For the proven diagonal rows the exact archimedean bounds above recover the intended estimates with outward rounding. In fact the positive-$D$ printed bounds are all safe literally. To see the extra slack, outside $80\le t\le100$ use $\Psi_\infty\ge-0.739$ on the real positive-$D$ domain, and inside it the next $t$ is in $[0,2]$ with $\Psi_\infty\ge0$. The tail bound gives $\Xi_\infty>-0.2465$. For the upper endpoint, if $|t+1|\ge1/10$ then $\Psi_\infty\le0.39$ on the real axis by the two branches. If $|t+1|<1/10$, the next $t$ has $|t|>9900$ or is $\infty$, and its $\Psi_\infty\le0$. Hence $\Xi_\infty<0.132$. Together with the finite bounds this proves the report's positive-$D$ diagonal intervals and their three per-class versions.

For $D<0$, the safe exact lower endpoint is $-\log3/4-\log2/3=-0.50570213235\ldots$. The report's printed $-0.5057$ is false for the diagonal error. Take
$$
(a,b,c)=(1587401051968199474751705641,\ 1000000000000000000000000003,\ 1000000000000000000000000003).
$$
This line is primitive, with $\Xi_2(P_a)=0$, $\Xi_3(P_a)=-(\log3)/4$, $D<0$ and $-t(P_a)>10^{25}$. Indeed all coefficients are odd and the sign of $a$ mod 3 differs from those of $b,c$. For $r=-t\ge64$ the second real branch dominates, $\Psi_\infty+\log 2\le4/r$, and the next $r$ is at least $r/64$. After 12 terms the omitted difference from the limiting constant is at most $(\log3)4^{-12}/3$. The first 12 terms contribute a difference of at most $(16^{12}-1)/(15r)$. These certify $\Xi(P_a)<-0.5057$ with margin. The computed value is $-0.50570213148\ldots$. Conversely, the universal checked upper endpoint $0.3266$ is exceeded by $P_a$ on $(1,1,2)$, with $t=1$, $\Xi_2=(\log2)/3$, $\Xi_3=0$, and $\Xi=0.3266173387\ldots$.

For the off-diagonal rows the bounds with $\mu_\infty$ kept are valid and can be improved using the exact $R_3$ set. The four-decimal checked total $[-1.5607,1.5607]$ fails literally at both ends. The upper witness in the output is a rational cusp approximation with $a\equiv1,\ b\equiv3\pmod4$ and $c\equiv2\pmod6$. It has $R_2=(2/3)\log2,\ R_3=0,\ R_\infty=1.09861097617\ldots$ and total $1.56070909654\ldots$. For the lower witness $(-999999999999985,1000000000000001,9)$, all coefficients are odd, $v_3(D)=4,\ v_3(c)=2$. Its total is $-1.56071040904\ldots$. I did not find a violation of the exact symmetric log candidate $\pm(\log3+\tfrac23\log2)$. The checked per-class intervals and tight archimedean ranges remain numerical evidence.

## 4. Corollary D and uniformity

Resolve the convention conflict in §0.1 by using $k_p$ in *units of* $\log p$ in the condition

$$
K^{\rm fg}=\sum_{p\ge5,\ k_p>v_p(d)/6} k_p\log p .
$$

On $y^2=x^3+16d$, the Weierstrass discriminant has $p$-valuation $2v_p(d)<12$ for $p\ge5$, proving minimality there. The scale-free depth at an affine point with $v_p(x)<0$ is $v_p(d)/6-v_p(x)/2$. Depth strictly beyond $v_p(d)/6$ is equivalent to negative $v_p(x)$. Hence all three marks at an included prime lie in the formal group at the positive integer depth $j=k_p-v_p(d)/6$, where the parameter is $-x/y$. This subgroup is closed under addition and multiplication by any integer. Every nonidentity combination has the same lower bound $k_p\log p$ at that prime. For $K^{\rm fg}>0$, the formal logarithm is injective on the subgroup at $p\ge5$, so a nonidentity combination is nontorsion. When $K^{\rm fg}=0$, the floor follows also from nonnegativity. The assertion is for $Q\ne O$, allowing nonzero coefficient vectors that give $O$ to be excluded.

In the Eisenstein version, the coordinate map $[\omega](x,y)=(\omega x,y)$ preserves each formal subgroup, and all completions above $p\ge5$ are split or unramified. The local weights above each such $p$ sum to 1. The unique prime at 3 is ramified and the homogeneous formula gives $\Psi_3\ge-\log3$ with the absolute value extending $|3|_3=1/3$. This follows from $\max(|t+1|,|t-8|)\ge |9|_3$ in the unit case, with zero correction for nonunits. The 2-adic contribution stays nonnegative. With the complex bound in §1 this already proves the CM floor $K^{\rm fg}-(\log10)/3$, stronger than $K^{\rm fg}-0.8087$.

Even better, in all the floors one can keep the real or complex depth. For $r=|t|$,

$$
\tfrac16\log^+ r+\tfrac14\Psi_\infty(t)=
\tfrac1{24}\log\max(64|t+1|^3,r|t-8|^3)-\tfrac14\log2
\ge \tfrac18\log(7/8).
$$

For $r\le1$ this is the small-radius estimate above. For $r\ge1$, one of the distances is at least $9/2$, so the left side is at least $\tfrac18\log(9/8)>0$. Bound the remaining tail below by $-B/12$. This gives $K^{\rm fg}-0.354$ for rational $D>0$ using $B_+$ and $K^{\rm fg}-0.484$ for Eisenstein coefficients using $B_{\mathbb C}$. For rational $D<0$, $r\ge1$ and the real second branch and tail give the sharper lower bound

$$
\tfrac16\log r+\Xi_\infty(t)\ge-\tfrac13\log2+\tfrac16\log r+\tfrac18\log(1+8/r).
$$

The right side increases in $r\ge1$, with minimum at $r=1$. After the 3-adic correction this gives $K^{\rm fg}-(\log2)/3$. Thus even the report's CHECKED floor constants $0.5057$ and $0.598$ are safe inequalities by a proof with room to spare. The suggested sharpness is false. In particular the printed negative-sign floor is correct even though the same printed number is too small as a bound for the diagonal correction alone.

## 5. Nine cells and pairings

For Lemma 6.1, a uniquely smallest value on a transversal is detected by the sublevel at that value. Conversely any sublevel meeting a transversal once identifies its unique minimum. The independent enumeration gives 50 good sublevel sets. Removing the empty sublevel leaves complements consisting of the empty set, nine singletons, 18 pairs and six triples on an axis, six transversals, and nine corner-plus-opposite-block sets. Chains of nonempty good sublevels ending at the full set give 400 labeled weak order types. In the transversal case, exactly one transversal can meet the support in more than one cell. In the corner-plus-block case, only the two transversals through the corner meet the support in more than one cell. Their conditions yield the restrictions in the report. Every block cell lies on a transversal where it is the only cell of $C$, so the excess support is the block and possibly the corner. Realizability of the corner-plus-block depth pattern by a cube square is still open.

The grid here is the additive array obtained by reindexing the original semi-magic square. In additive coordinates a diagonal transversal uses the three complementary off-diagonal root products $c_{12}c_{21}$, $c_{02}c_{20}$, $c_{01}c_{10}$, in diagonal order. The cell marks on $y^2=x^3+16D$ agree with the resulting line marks, including ordinate signs, by the shared-cell identities. Dividing the three line coefficients by their common gcd scales $D,x,y$ by powers $6,2,3$ respectively and preserves $t$ and all heights. Consequently the six transversals really do share the same nine depth values. [Additive reindexing](../../README.md) · [Common curve and marks](../kill/REPORT.md#2-six-copies-of-one-discriminant-and-exclusion-of-d0)

Two distinct cells in different additive rows and columns determine a unique transversal, with the remaining row and column determining the third cell. The finite $x_{T,p}$ in the report is precisely the excess opposite the pair. The class $2$ or $-1$ for $p\ge5$ is only material when that excess is nonzero and uses the primitive coefficients opposite the given pair. At the real place use the excess over the minimum even when the lower two depths differ. The exact pairing then follows from Theorems A and B. The common-transversal pairing applies exactly to pairs in different rows and columns.

## Safe inequalities

The exact formulas in A, B and C hold with all places included and the homogeneous convention above. In particular define $A_c^{\rm fin}$ as the sum of the predicted $p\ge5$ terms and of $2x_{2,c}\log2+2x_{3,c}\log3$, with depths in units of $\log p$. Set $L=L_+$ if $D>0$ and $L=L_-$ if $D<0$, and use $U=\log(3/2)/3$ as in §1. These intervals follow from the preceding estimates.

- The diagonal correction $\hat h(P_i)-(K+X_i)$ lies in $[-\frac14\log3-L,\frac13\log2+U]$. Thus $[-0.5216,0.36621]$ for $D>0$ and $[-0.50571,0.36621]$ for $D<0$ are safe outward bounds. The stated per-class refinements in §3 also hold.
- For the real defect, use $(\log(2+\sqrt8))/6$ for positive $D$ and $(\log4)/6$ for negative $D$. The exact real $\mu_c(\infty)$ and its crude bounds in §3 hold everywhere in the line domain.
- For $E_c=2\langle P_a,P_b\rangle-A_c^{\rm fin}-\mu_c(\infty)$, use $[-\log3-L-2U,\frac23\log2+U+2L]$. In particular $[-1.616,1.092]$ and $[-1.600,1.060]$ work for positive and negative $D$, respectively.
- For $2\langle P_a,P_b\rangle-A_c^{\rm fin}-2x_{\infty,c}$, subtract $(25/6)\log2$ from the lower endpoint for $E_c$ and add $(15/6)\log2$ to its upper endpoint. For example $[-4.504,2.825]$ works for either sign of $D$. The exact $R_2,R_3$ sets in §2 can be used instead of their extrema when known.
- $K+\sum_i X_i\in[\log H-(\log8)/6,\log H+(\log5)/6]$. For all nonidentity combinations, subtract $0.354$ from $K^{\rm fg}$ for rational $D>0$, $(\log2)/3$ for rational $D<0$, and $0.484$ for Eisenstein coefficients. These floor bounds are independent of coefficient size.

## 6. Independent checks and replay

**PARI.** My sample has 1,087 primitive signed lines, 6,522 independent symmetric Gram entries, and three additional $V=12$ constructions exercising unequal three-pole depths at $p\nmid d$ of both types. The sample includes both types of one-pole prime, both types of unequal three-pole prime when $p\mid d$, 405 prime incidences with one pole and $\gamma>2x$, common depths $4/3$ at 2 and $3/2$ at 3, excesses 4 at 2 and 3 at 3, and fractional common depth up to $1/2$ at bad $p\ge5$. These counts use max depths for the sample, in units of $\log p$. Every integer factorization of $Dabc$ was multiplied back and each prime certified with PARI's isprime. The height checks used two routes. The first takes PARI's actual sums and evaluates the homogeneous height series independently of $N_c$. The second uses the closed local pairing terms and the real formula. The maximum discrepancies with PARI ellheight are below $3.94\cdot10^{-66}$ in both routes. The reported normalization matches PARI. Separate order-two and order-three tests cover torsion iterates. [Sample generator](sample.py) · [Sample](sample.txt) · [GP check](validate.gp) · [Output](validate.txt)

**Composite cofactors.** The source validator does put trial factors and a possibly composite residual into PARI's addprimes table. Such a residual is outside the prime-table contract. Grouping primes can conceal differing local reduction types, exponents, or divisibility of coordinates, and a height comparison with that table does not supply an implementation-level correctness check for arbitrary inputs. In the report's intended cofactor branch smooth reduction at the underlying primes explains the agreement. The cofactor is intended to be coprime to $6abc$, which ensures smooth reduction for the marks and sums on the displayed models. I found no evidence of a corrupted comparison in those particular runs. The numerical agreement validates the sampled inputs. My height run used full factoring and left the prime table untouched.

**Real search.** The search used 32,000 initial signed, near-sextic and near-cusp directions, followed by local refinement. Candidate extrema were rounded to primitive integer directions and recomputed at 75 decimal digits. The stress cases include both sextic branches, near-equal main coefficients with a small third one, cases near $t(P)=-1$, and tuning $t(S)=1$ on the positive branch. The homogeneous series uses 100 terms on decimal witnesses. Its truncation allowance is bounded in §1. The counterexamples to the defect and $\delta_\infty$ use only logs of exact rational expressions. [Search and witness script](arch_search.py) · [Output with witness inputs](arch_search.txt)

**Combinatorics.** A separate bitmask enumeration exhausted $2^9=512$ sublevels and then enumerated their strict chains. It confirms the four shapes and support restrictions, with 153 corner patterns having just the block as excess support and 81 having all five cells. [Enumeration](enumerate.py) · [Output](enumerate.txt)

Replay in this directory with the specified GP binary. Run sample.py under python3 with nice level 19 to produce sample.txt. Run GP with the flags -fq on validate.gp and input from /dev/null, and require the printed PASS. Run arch_search.py and enumerate.py under python3 with nice level 19 to reproduce the other outputs.
