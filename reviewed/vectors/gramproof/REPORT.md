# The Néron–Tate Gram matrix of the three marks of a line

> The formulas below are accompanied by an independent review. Use the review’s safe inequalities for numerical bounds. Several real-place intervals in the original numerical discussion were refuted by explicit lines. [Safe inequalities](../gramproof-review/REVIEW.md#safe-inequalities)

**Verdict.** The proposed formula is correct in its leading terms. The type-1 coefficient $2$, the type-$\omega$ coefficient $-1$, the diagonal $K+X_i$ and the scalar diagonal leading term of a line with zero excess hold, with an exact identity behind them. Three parts of the statement are wrong as written, and §0.5 corrects each one:

- the literal L2 ($v_p(c_0)=2x$, and "exactly one $\zeta$ with depth $k+3x$") fails when $k=0$;
- the "$O_d(1)$" is false when $K,X$ omit the primes $2,3$ and $p\mid d$;
- the nine-cell list is incomplete.

Once every place is included in $K$ and $X$, all error terms are **absolute constants** that do not depend on $d$, so no $\log|d|$ term is needed. The real excess can be grouped with type 1 after including a bounded real defect.

Validation used 3,084 lines with PARI: 2,284 random, constructed and small-$|d|$ lines plus the 800 control packets. The exact identity holds to $7\cdot10^{-56}$ on all 9,252 Gram entries, and no local lemma failed.

## 0. Final statement and constants

### 0.1 Notation
A line is a primitive $(a,b,c)\in\mathbb Z^3$ with $abc\ne0$ and $D=D(a,b,c)\ne0$. Put
$$
N_c=(a^2+ab+b^2)^2-c^3(a+b),\qquad N_a,\ N_b \text{ cyclically}.
$$
On $E_D:y^2=x^3+16D\cong E_d$ the marks are $P_a=(4bc,4(a^3-b^3-c^3))$ and its cyclic permutations. The pair sum is
$$
S_c:=P_a+P_b,\qquad x(S_c)=4N_c/c^2 .
$$
This formula also holds for $a=b$, via the tangent. The scale-free coordinate is $t(Q)=x(Q)^3/(16D)$, the same on every model $E_{D/u^6}$. For the marks and pair sums,
$$
t(P_a)=\frac{4b^3c^3}{D},\qquad t(S_c)=\frac{4N_c^3}{c^6D}.
$$
The canonical height is normalised so that $\hat h\sim\frac12h(x)$. Let $\langle\,,\rangle$ be the form with $\langle P,P\rangle=\hat h(P)$. Then $2\langle P,Q\rangle$ equals PARI's `ellheight(E,P,Q)`, and $\hat h$ equals `ellheight(E,P)/2`.

For every place $v$ of $\mathbb Q$ define
$$
\hat e_a(v)=\tfrac16\log\max(1,|t(P_a)|_v),
$$
$$
\mu_c(v)=\tfrac16\Big[\log\max(|4N_c^3|_v,|c^6D|_v)-\log\max(|4b^3c^3|_v,|D|_v)-\log\max(|4a^3c^3|_v,|D|_v)\Big],
$$
and cyclically for the other marks and pairs. At a finite $p$, $\hat e_i(p)$ is a multiple of $\tfrac16\log p$. The **depth** of the mark $i$ at $v$ is $\hat e_i(v)/\log p$, or $\hat e_i(\infty)$ at the real place. Put
$$
k_v=\min_i\hat e_i(v),\qquad x_{v,i}=\hat e_i(v)-k_v,\qquad K=\sum_v k_v,\qquad X_i=\sum_v x_{v,i},
$$
summing over all places, including $2$, $3$, the primes $p\mid d$ and $\infty$. At a prime $p\ge5$ with $x_{p,c}>0$ the excess has **type 1** if $a\equiv b\pmod p$ and **type $\omega$** otherwise. Type $\omega$ forces $a^3\equiv b^3$, $a\not\equiv b$ and $p\equiv1\pmod3$. At $2$, $3$ and $\infty$ every excess counts as type 1. This gives $X_i=X_i^1+X_i^\omega$.

### 0.2 Theorem A: exact identity (PROVEN, §2)
$$
\hat h(P_i)=\sum_v\hat e_i(v)+\Xi(P_i)=K+X_i+\Xi(P_i),
$$
$$
2\langle P_a,P_b\rangle=\sum_v\mu_c(v)+\Xi(S_c)-\Xi(P_a)-\Xi(P_b),
$$
and cyclically, with $\Xi=\Xi_2+\Xi_3+\Xi_\infty$ given by closed formulas:

- $\Xi_2(Q)=\tfrac13\log2,\ \tfrac16\log2,\ 0$ according as $v_2(t)\le0$, $=1$, $\ge2$.
- $\Xi_3(Q)=-\tfrac16\log3$ if $v_3(t)=0$ and $v_3(t+1)=1$; $-\tfrac14\log3$ if $v_3(t)=0$ and $v_3(t+1)\ge2$; $0$ otherwise.
- $\Xi_\infty(Q)=\sum_{n\ge0}4^{-n-1}\Psi(t_n)$, where $t_0=t(Q)$, $t_{n+1}=t_n(t_n-8)^3/(64(t_n+1)^3)$, and
$$
\Psi(t)=\tfrac16\log\max(64|t+1|^3,|t||t-8|^3)-\log2-\tfrac23\log^+|t| .
$$

### 0.3 Theorem B: local values (§3, §4)

| place | depth pattern | pairing term $\mu_c(v)$ for the pair $(P_a,P_b)$ | status |
|---|---|---|---|
| $p\ge5$, including $p\mid d$ | $\{k,k,k+x\}$, $k,x\in\frac16\mathbb Z_{\ge0}$. Excess only at the mark whose coefficient alone is divisible by $p$ | $2x\log p$ for type 1; $-x\log p$ for type $\omega$; $0$ if the excess is at $a$ or $b$ or absent | PROVEN |
| $p=3$ | $\{k,k,k+x\}$. Three units give $v_3(D)\le1$ | $(2x-1)\log3$ if $x_{3,c}>0$, else $0$ | PROVEN |
| $p=2$ | $\{k,k,k+x\}$ | $(2x_{2,c}+\delta_2)\log2$. Here $\delta_2=\frac13$ if exactly one coefficient is even; $-\frac13$ if $c$ and one of $a,b$ are even; $0$ otherwise | PROVEN |
| $\infty$ | The second depth differs from the minimum by at most $\log(2+\sqrt8)/6$ for $D>0$ or $\log(4)/6$ for $D<0$ | $2x_{\infty,c}+\delta_\infty$, with explicit bounds in the [referee report](../gramproof-review/REVIEW.md#safe-inequalities) | See §4 |

### 0.4 Corollary C: Gram matrix and constants
$$
\hat h(P_i)=K+X_i+\Xi(P_i),\qquad
2\langle P_j,P_k\rangle=2X_i^1-X_i^\omega+R_2+R_3+R_\infty,
$$
$$
K+X_a+X_b+X_c=\tfrac16\log\max\!\big(|D|,4M^3\big)-\tfrac13\log2\cdot[2\mid D]\in[\log H-(\log8)/6,\ \log H+(\log5)/6],
$$
where $M=\max(|ab|,|bc|,|ca|)$ and $H=\max(|a|,|b|,|c|)$. The residuals are $R_p=\delta_p\log p+\Xi_p(S_i)-\Xi_p(P_j)-\Xi_p(P_k)$. A generic line has $X=0$, so its Gram matrix is $K\cdot\mathrm{Id}+O(1)$ with $K=\log H+O(1)$.

The diagonal correction lies in $[-0.5216,0.36621]$ for $D>0$ and $[-0.50571,0.36621]$ for $D<0$. The combined off-diagonal error lies in $[-4.504,2.825]$ for either sign. The finite residual sets are $R_2/\log2\in\{0,1/3,2/3\}$ and $R_3/\log3\in\{0,-1/2,-2/3,-1\}$. The proof and per-class refinements are in the [referee report](../gramproof-review/REVIEW.md#safe-inequalities).

The archimedean term itself has PROVEN bounds:
$$
0\le\hat e_i(\infty)\le(\rho_L+\tfrac16\log4)^+,\qquad -\rho_L-1.2297\le\mu_c(\infty)\le2\rho_L+1.4300,
$$
where $\rho_L=\frac16\log(H^6/|D|)\ge-\frac16\log5$ (§4.2).

### 0.5 Corrections to the proposed statement
1. **L2, $k=0$.** When the other two marks are integral, $v_p(c_0)=2x$ is false in general. The correct statement is $v_p(c_0)\ge2x$, with equality forced when $k>0$. The data contain 327 excess primes with $v_p(c_0)>2x$.

   The deep root is the $\zeta\in\mu_3(\mathbb Z_p)$ with $b_0\equiv\zeta a_0\pmod p$, and $\operatorname{depth}(P_a+[\zeta]P_b)=v_p(s)+v_p(c_0)\ge k+3x$. The other roots give depth $k$ when $k>0$, and $v_p(c_0)-2x$ when $k=0$. So for $k=0$ and $v_p(c_0)=5x$ a *wrong* root attains exactly $k+3x$, and "exactly one $\zeta$ with depth $k+3x$" is false. "The unique root of maximal depth" is correct.

   None of this changes the Gram entries, which depend only on $x$ and the type (§3.3).
2. **"$O_d(1)$" with $K,X$ over $p\nmid6d$.** This is false. Lines with deep structure at $2$, at $3$ or at $p\mid d$ exist; the test set has $x_2$ up to $4\tfrac23$ and $x_3$ up to $5\tfrac13$. Their contributions are unbounded.

   The fix is to include these primes, with depths in $\frac16\mathbb Z$. The errors are then absolute constants (§0.4).
3. **"Primes dividing $d$ contribute fractional depths bounded by $v_p(d)/6$."** This is false. At $p\mid d$ the depths are arbitrary elements of $\frac16\mathbb Z_{\ge0}$, with full type-1 and type-$\omega$ structure. Only the shift between $\hat e$ and the formal-group depth is $v_p(d)/6$.
4. **Sign.** With $w=-1/y$ one has $w_a+w_b+w_c=-16d\,w_aw_bw_c$. The sign does not affect L1.
5. **Nine cells.** Besides the empty set, a subset of a row or column, and a transversal, there is a fourth shape: a $2\times2$ block together with the opposite corner. "Everything" never occurs (§6).

### 0.6 Corollary D: floor (PROVEN, §5)
Define $K^{\rm fg}=\sum_{p\ge5,\ k_p>v_p(d)/6}k_p\log p$. For $p\nmid d$ this is the proposed $K$, and at $p\mid d$ it counts the full $k_p$. For every nonzero $Q=n_aP_a+n_bP_b+n_cP_c$, $n\in\mathbb Z^3$:
$$
\hat h(Q)\ \ge\ K^{\rm fg}-0.5216\quad(d>0),\qquad \hat h(Q)\ \ge\ K^{\rm fg}-0.5057\quad(d<0).
$$
The original sample suggested $0.5057$ for both signs. The constant is **uniform in $n$**: when $K^{\rm fg}>0$ the span lies in a torsion-free formal group, so it contains no torsion point.

For $\alpha\in\mathbb Z[\omega]^3$ and $Q=\sum[\alpha_i]P_i\in E(\mathbb Q(\omega))$:
$$
\hat h(Q)\ge K^{\rm fg}-0.8087\quad\text{PROVEN},\qquad \hat h(Q)\ge K^{\rm fg}-0.598\quad\text{CHECKED}.
$$

### 0.7 Literature (§9)
No explicit statement found gives this Gram formula, or an explicit height bound for rank-$\le2$ points on a surface in $E^3$. The explicit results found cover curves (Veneziano–Viada, Checcoli–Veneziano–Viada) or relative-codimension-one torsion-anomalous points (Checcoli–Veneziano–Viada). Habegger's bounded-height theorem, for a surface in $E^3$, only covers points in subgroups of dimension $\le1$.

Theorem A is the standard local decomposition of canonical heights (Tate's series; Silverman 1988; Cremona–Prickett–Siksek 2006), applied to the explicit marks. No novelty is claimed.

## 1. Conventions and two elementary facts
For $E:y^2=x^3+B$ over a completion $K_v$, let $\lambda_v$ be Silverman's Néron function, including the $-\frac1{12}\log|\Delta|_v$ term. Put $\lambda'_v=\lambda_v+\frac1{12}\log|\Delta|_v$. Then $\hat h=\sum_v\lambda'_v$ by the product formula.

On an integral model at a prime where $P$ reduces to a nonsingular point, $\lambda'_v(P)=\frac12\log^+|x(P)|_v$. The duplication law is $\lambda'_v(2P)=4\lambda'_v(P)-\log|2y(P)|_v$ (Silverman, *Computing heights on elliptic curves*, Math. Comp. 51 (1988); AEC II, Ch. VI). Finally $\lambda'_v-\frac12\log^+|x|_v$ is bounded on $E(K_v)\setminus\{O\}$.

**Fact 1 (PROVEN).** Over $\mathbb R$, $D=Q(a^3,b^3,c^3)$ with $Q(A,B,C)=A^2+B^2+C^2-2AB-2BC-2CA=2\sum A^2-(\sum A)^2$. On the cube $[-H^3,H^3]^3$ this gives $-3H^6\le D\le5H^6$. The vertex $(1,1,1)$ attains $-3$, the vertex $(1,1,-1)$ attains $5$, and the only interior critical point is $0$.

**Fact 2 (PROVEN).** $\max(|D|,4M^3)\ge H^6/2$. If $|a|=H$ and $|b|,|c|\le H/2$, then $|a^3-b^3-c^3|\ge\frac34H^3$ and $4|bc|^3\le H^6/16$, so $|D|\ge H^6/2$. Otherwise two coefficients exceed $H/2$ in absolute value, so $M>H^2/2$.

## 2. The exact identity (Theorem A)
**Proposition 2.1 (PROVEN).** For $E_d$, any completion $K_v$ and $P\in E(K_v)\setminus\{O\}$ with $t=t(P)$:
$$
\lambda'_v(P)=\tfrac16\log^+|t|_v+\tfrac16\log|64d|_v+\Xi_v(P),\qquad \Xi_v(P)=\sum_{n\ge0}4^{-n-1}\Psi_v(t_n),
$$
$$
\Psi_v(t)=\tfrac16\log\max(|64|_v|t+1|_v^3,\ |t|_v|t-8|_v^3)-\tfrac16\log|64|_v-\tfrac23\log^+|t|_v,
$$
with $t_{n+1}=D_2(t_n)$ and $D_2(t)=t(t-8)^3/(64(t+1)^3)$.

*Proof.* The duplication formula $x(2P)=x(x^3-128d)/(4(x^3+16d))$ becomes $t(2P)=D_2(t)$ in the $t$-coordinate. Since $y^2=16d(t+1)$, we have $\log|2y|_v=\frac12\log|64d|_v+\frac12\log|t+1|_v$.

Put $g(t)=\frac16\log^+|t|_v$ and $\eta=\lambda'_v-g(t)$. This is bounded, because $|t|_v=|x|_v^3/|16d|_v$. The duplication law becomes
$$
\eta(P)=\tfrac14\eta(2P)+\tfrac14\big[g(D_2t)-4g(t)+\tfrac12\log|t+1|_v\big]+\tfrac18\log|64d|_v .
$$
Iterating and using boundedness gives the series, and $\frac18\sum4^{-n}=\frac16$. Expanding $g(D_2t)$ gives $\Psi_v$. Since $\Psi_v$ extends continuously to $\mathbb P^1(K_v)$, with $\Psi(\infty)=-\log2$ at $v=\infty$, torsion iterates are covered by continuity. ∎

**Lemma 2.2 (PROVEN).** The local factors $\Psi_v$ and $\Xi_v$ are as follows.

- **$p\ge5$, over any finite extension of $\mathbb Q_p$:** $\Psi_p\equiv0$.
- **$p=2$:** $\Psi_2\in\{0,\frac13\log2,\log2\}$, and $\Xi_2$ has the closed form of §0.2. The same values hold over the unramified extension $\mathbb Q_2(\omega)$.
- **$p=3$:** $\Psi_3\in[-\log3,0]$, and $\Xi_3$ has the closed form of §0.2.
- **$v=\infty$, real $t\ge-1$:** $\Psi\in[\Psi(t^*),\log\frac32]$ with $\Psi(t^*)=-0.740751$, where $t^*=88.0908$ is the root of $64(t+1)^3=t(t-8)^3$.
- **$v=\infty$, real $t\le-1$:** $\Psi\in(-\log2,\log\frac32]$.
- **$v=\infty$, complex $t$:** $\Psi\in[-1.3274,\log\frac32]$.

*Proof.*

- **$p\ge5$.** For $|t|>1$ we have $|t+1|=|t-8|=|t|$, so the maximum is $|t|^4$ and $\Psi=0$. For $|t|\le1$, $t+1$ and $t-8$ differ by the unit $9$, so one of $|t+1|$, $|t|\,|t-8|^3$ equals $1$. Indeed, if $|t|<1$ then $|t+1|=1$.
- **$p=2$, values of $\Psi_2$.** By cases: $v(t)<0$ gives $\log2$; $v(t)=0$ gives $\log2$; $v(t)=1$ gives $\frac13\log2$; $v(t)\ge2$ gives $0$.
- **$p=2$, iterates.** The map $D_2$ sends $\{v\le0\}$ into $\{v<0\}$, sends $v=1$ to $v=-2$, fixes $v=2$, and sends $v\ge3$ to $v\ge v(t)+3$. Summing the series gives $\frac13$, $\frac1{12}+\frac1{12}=\frac16$ and $0$ times $\log 2$.
- **$p=3$, values of $\Psi_3$.** Only $v_3(t)=0$ with $t\equiv-1$ gives a nonzero value. With $m=v_3(t+1)$ the value is $-\frac12\min(m,2)\log3$, because $t-8=(t+1)-9$.
- **$p=3$, iterates.** The identity
$$
D_2(t)+1=\frac{(s^2+18s-27)^2}{64s^3},\qquad s=t+1,
$$
shows how $m$ evolves. If $m=1$, then $m$ stays $1$ forever, so $\Xi_3=-\frac16\log3$. If $m=2$, the next $m$ is $0$. If $m\ge3$, the next $t$ is non-integral. The classes $\{v_3(t)\ne0\}$ and $\{t\equiv1\pmod 3\}$ are $D_2$-stable with $\Psi_3=0$. So $m\ge2$ gives $\Xi_3=-\frac14\log3$.
- **$v=\infty$, real $t\ge1$.** Here $\Psi=\max(f_1,f_2)$ with $f_1=\frac12\log(t+1)-\frac23\log t$ decreasing and $f_2=\frac12\log|1-8/t|-\log2$. For $t>8$, $f_2$ is increasing and below $-\log2$, so the minimum is at the crossing $t^*$.
- **$v=\infty$, real $t\in[-1,1]$.** The minimum of the maximum is at the crossing $t=-0.0908$, with value $-0.0476$. The maximum is $\Psi(-1)=\log\frac32$.
- **$v=\infty$, real $t\le-1$.** The second branch gives $\Psi\ge\frac12\log(1+8/|t|)-\log2>-\log2$.
- **$v=\infty$, upper bound for complex $t$.** For $|t|\le1$ the maximum is at most $\max(64\cdot8,729)$. For $|t|\ge1$ it is at most $729|t|^4$.
- **$v=\infty$, lower bound for complex $t$, by regions.** For $|t|\ge16$, $|t-8|\ge|t|/2$ gives $\ge-\frac32\log2$. For $|t|<\frac18$, $|t+1|\ge\frac78$ gives $\ge-0.067$. For $\frac18\le|t|\le1$ the bound is $\ge-0.288$. For $1\le|t|\le16$, one of $|t+1|$, $|t-8|$ is $\ge\frac92$, which gives $\ge-1.3274$. ∎

**Theorem A (PROVEN).** Summing Prop. 2.1 over all places of $\mathbb Q$ gives $\sum_v\frac16\log|64d|_v=0$. Lemma 2.2 removes $p\ge5$, so
$$
\hat h(Q)=\tfrac16h(t(Q))+\Xi_2+\Xi_3+\Xi_\infty .
$$
For the marks, $\frac16h(t(P_a))=\sum_v\hat e_a(v)$. For the pair,
$$
\tfrac16\big[h(t(S_c))-h(t(P_a))-h(t(P_b))\big]=\sum_v\mu_c(v),
$$
because each $\log\max(|A|_v,|B|_v)$ sums to $h(A/B)$ by the product formula, and the denominators $c^6D,D,D$ cancel. The identity also holds if $N_c=0$, when $S_c$ is 3-torsion and $t=0$. ∎

**Bounds on $\Xi$ (PROVEN).** With $\Xi_\infty\in\frac13[\min\Psi,\max\Psi]$, the $\Xi$ row of §0.4 follows.

**Sharp bounds (CHECKED).** A dense scan gives $\Xi_\infty\in(-\frac13\log2,\ 0.09557]$ for $d>0$ and $(-\frac13\log2,\ 0.04360]$ for $d<0$. The infimum is approached as $|t|\to\infty$, that is, for deep real points. The complex range is $\approx[-0.2311,0.0956]$. Scan · Script

**Per-class local sets (PROVEN).**

- $E_{199}(\mathbb Q_2)$ has no point with $v_2(x)\ge2$. With $x=4x'$, the quantity $4x'^3+199$ is $\equiv3$ or $7\pmod8$. Also $v_2(t)=3v_2(x)-4\ne1$, so $\Xi_2\equiv\frac13\log2$.
- For $181$ and $68$, $\Xi_2\in\{0,\frac13\log2\}$, because $v_2(t)\equiv2$ or $0\pmod3$.
- For $181$ and $199$, $16d\equiv7\pmod9$ is a 3-adic square, so $v_3(t+1)=2v_3(y)$ is even. Then $t+1$ divisible by $3$ would make $x^3\equiv2\pmod9$, which is impossible. Hence $\Xi_3\equiv0$.
- For $68$, $\Xi_3\in\{0,-\frac14\log3\}$.

## 3. Finite places (Theorem B)
Write $V=v_p(D)$, $(\alpha,\beta,\gamma)=v_p(a,b,c)$ and $f=v_p(4)$. Primitivity means $\min(\alpha,\beta,\gamma)=0$. Then
$$
\hat e_a(p)=\tfrac16\max(0,V-f-3(\beta+\gamma))\log p,
$$
$$
\mu_c(p)=\tfrac16\big[\min(f+3(\beta+\gamma),V)+\min(f+3(\alpha+\gamma),V)-\min(f+3v_p(N_c),6\gamma+V)\big]\log p .
$$

### 3.1 L1 at every prime (PROVEN)
Put $Y_i=y_i/(4\sqrt{D})\in\mathbb Q_p(\sqrt D)$. The packet relation $y_ay_b+y_by_c+y_cy_a=-16D$ becomes
$$
Y_aY_b+Y_bY_c+Y_cY_a=-1,
$$
and $Y_i^2=t_i+1$.

If $\hat e_i>0$ then $v(Y_i)=-3\hat e_i$, measured in units of $\log p$; if $\hat e_i=0$ then $v(Y_i)\ge0$. Suppose $\hat e_c\ge\hat e_b\ge\hat e_a$ and $\hat e_b>0$. Then the term $Y_bY_c$ has the strictly smallest valuation unless $v(Y_a)=v(Y_b)$, which would contradict the sum $-1$. Hence $\hat e_a=\hat e_b$.

The same argument rules out "exactly two poles". It holds at $2$, at $3$ and at $p\mid d$.

### 3.2 Which mark carries the excess (PROVEN)
- If two of $\alpha,\beta,\gamma$ are positive, then $D\equiv(\text{third coefficient})^6$, so $V=0$. This holds at every $p$.
- If $p\nmid abc$, all three depths equal $(V-f)^+/6$.
- If exactly $\gamma>0$, then
$$
\hat e_c=\tfrac{V-f}6,\qquad \hat e_a=\hat e_b=\tfrac{\max(0,V-f-3\gamma)}6,
$$
so $x=\min(V-f,3\gamma)/6$ and $k=\max(0,V-f-3\gamma)/6$. At $p=2$, $V>0$ forces exactly one even coefficient, and then $V\ge2$.

### 3.3 $p\ge5$, including $p\mid d$ (PROVEN)
**All units.** If $p\nmid abc$ and $V>0$, the model $E_D$ reduces to the cusp $y^2=x^3$. The marks $P_a,P_b$ reduce to nonsingular points because $x$ is a unit. Points with nonsingular reduction form a subgroup on which reduction is a homomorphism (Silverman AEC III.2.5, VII.2.1). The argument reduces the addition formulas of an integral Weierstrass equation and does not use minimality. Numerically, primes not dividing $abc$ enter `analyze.gp` only through the cofactor $R$, with the predicted values (equal depths, $\mu=0$). The bookkeeping identity $\sum_v\mu=\frac16[h(t_S)-h(t_a)-h(t_b)]$ and $K+X_i+\hat e_i(\infty)=\frac16h(t_i)$ holds to $7.5\cdot10^{-75}$ on all 3,084 lines, which confirms this in aggregate.

So $x(S_c)=4N_c/c^2$ reduces to a nonsingular point or $O$. Hence $v_p(N_c)=0$ and $\mu=0$. If $V=0$ and $p\mid c$, then $T=a^2+ab+b^2$ is a unit because $D\equiv(a^3-b^3)^2$, so again $\mu=0$.

**Excess at $c$, $\gamma>0$.** Put $u=a^3-b^3$, $m=v(u)$ and $T=a^2+ab+b^2$. Then $D=u^2-2uC+C^2-4BC$ with $v(C)=3\gamma$.

- **Type 1, $a\equiv b$.** $T\equiv3a^2$ is a unit, so $v(N_c)=0$ and $\mu_c=2x\log p$.
- **Type $\omega$.** Here $v(T)=m$ and $a+b$ is a unit, so $v(c^3(a+b))=3\gamma$.
  - *$V<3\gamma$.* Then $V=2m$ and $v(N_c)=V$, so $\min(3V,6\gamma+V)=3V$ and $\mu_c=-x\log p$.
  - *$V>3\gamma$.* Then $u^2\equiv4BC\pmod{p^{3\gamma+1}}$, so $\gamma$ is even. Writing $a\equiv\eta b$ with $\eta^2+\eta+1=0$,
$$
N_c\equiv c^3b\big[4/(\eta-1)^2-(\eta+1)\big]=-\tfrac{\eta^2}3c^3b\not\equiv0 .
$$
  This uses $(\eta-1)^2=-3\eta$. So $v(N_c)=3\gamma$ and $\mu_c=-x\log p$.
  - *$V=3\gamma$.* Then $v(N_c)\ge3\gamma$, and again $\mu_c=-x\log p$.
- **The other two pairs.** Expand
$$
N_a=-bu+c(b^3-u)+c^2(3b^2+2bc+c^2),
$$
so $v(N_a)=\min(m,\gamma)$ when $m\ne\gamma$. In every sub-case $\min(3\gamma,V)=\min(3v(N_a),V)$, so $\mu_a=0$, and likewise $\mu_b=0$.

**Corrected L2 (PROVEN).** For $p\nmid d$, $V=6v_p(s)$. Then $v_p(s)=k+x$, and $\gamma=2x$ when $k>0$, while $\gamma\ge2x$ when $k=0$.

Twisting the chord computation gives
$$
x(P_a+[\zeta]P_b)=4N_\zeta/c^2,\qquad N_\zeta=(b^2+\zeta ab+\zeta^2a^2)^2-c^3(b+\zeta a).
$$
For $b\equiv\zeta a$, $N_\zeta\equiv9b^4$ is a unit, so the depth is $v_p(s)+\gamma$. For $\zeta'\ne\zeta$, $v(N_{\zeta'})=\min(2m,3\gamma)$ up to cancellation, and the formal group fixes the depth at $k$ when $k>0$. When $k=0$ the depth is $\gamma-2x$.

**L3 (PROVEN).** $v_p(s)$ equals the maximal depth. At an all-equal prime with $k>0$, the formal parameters $z_i=p^k\tau_i$ satisfy $\tau_a^3+\tau_b^3+\tau_c^3\equiv0\pmod p$, from $\sum w_i=-16d\prod w_i$ and $w=z^3(1+O(z^6))$. Hence $\tau_i\not\equiv-\zeta\tau_j$. So every pair sum has depth exactly $k$, and every $\mathbb Z[\omega]$-combination lies in $E_k$.

### 3.4 $p=3$ (PROVEN)
Three units give $V\ge1$ only if $a\equiv b\equiv c\pmod3$. Then the cubes are all $\equiv\varepsilon\pmod9$, so $D\equiv-3\pmod9$ and $V=1$.

With exactly $\gamma>0$, $V>0$ forces $a\equiv b\pmod3$. Then $v_3(T)=1$, because $T=(a-b)^2+3ab$. So $v(N_c)=2$ and
$$
\mu_c=\tfrac16\big[2\min(3\gamma,V)-6\big]=(2x-1)\log3 .
$$
The pairs $a$ and $b$ give $0$ by the expansion of §3.3, which did not use $p\ge5$. The case of two coefficients divisible by $3$ gives $0$.

### 3.5 $p=2$ (PROVEN)
- **All odd.** $D\equiv5\pmod8$, and everything vanishes.
- **Two even, say $b,c$.** $V=0$. The pair opposite $a$ has $v(N_a)\ge1$ and $\mu=0$. The pairs opposite $b$ and $c$ have odd $N$, so $\mu=-\frac13\log2$.
- **Exactly $c$ even.** $V\ge2$. $N_c$ is odd, so $\mu_c=(2x_c+\frac13)\log2$. For the pairs opposite $a$ and $b$, $N$ is even, and the sub-cases $v(a-b)=1$ or $\ge2$ all give $\mu=\frac13\log2$.

**$R_2$ (PROVEN).** Combining with Lemma 2.2, $R_2=0$ except for the pair opposite the unique even coefficient. There
$$
R_2=\tfrac23\log2-2\Xi_2(P_a)\in\{0,\tfrac13,\tfrac23\}\log2,
$$
where $w=2+3\gamma-V\le0$, $=1$ or $\ge2$ respectively. The checked case analysis is in [local_sets.txt](local_sets.txt).

## 4. The real place
### 4.1 Exact archimedean terms
The archimedean terms are $\hat e_i(\infty)$ and $\mu_c(\infty)$ of §0.1. Put
$$
s_i=-2\,\mathrm{coef}_i^3/\sqrt{|D|}.
$$
Then $|t_a|=|s_bs_c|$, and $Q(s)=4\operatorname{sgn}D$.

### 4.2 PROVEN bounds
**Tropical defect.** Order $|s_a|\ge|s_b|\ge|s_c|$, so that $\hat e_c\ge\hat e_b\ge\hat e_a$. The defect is at most $\frac16\log(|s_a|/|s_b|)$, and it is positive only if $|s_a|^2>\lambda=|s_a|/|s_b|$.

If $\lambda>4$, then $|Q|\ge|s_a|(|s_a|-4|s_b|)$ gives $|s_a|^2\le4\lambda/(\lambda-4)$, hence $\lambda<8$. So the defect is below $\frac16\log8=0.3466$.

**Crude bounds.** From $|N_c|\le11H^4$ and $|D|\le5H^6$ (Fact 1):
$$
\mu_c(\infty)\le2\rho_L+\tfrac16\log5324 .
$$
If $|c|<H/2$, then $|N_c|>\frac5{16}H^4$; otherwise $c^6|D|\ge H^6|D|/64$. Either way
$$
\mu_c(\infty)\ge-\rho_L-\tfrac16\log64-\tfrac13\log5 .
$$
Finally $\hat e_i(\infty)\le\frac16\log^+(4H^6/|D|)$.

### 4.3 Real excess

The original scan sampled real lines, including near smooth points of the discriminant sextic and its real cusps. The referee supplies counterexamples to its proposed sharp real endpoints. The exact limiting value of $\delta_\infty$ at large real excess is $\log3-(\log2)/3$. The uniform inequalities used in applications come from the case analysis in the referee report. [Real-place proof](../gramproof-review/REVIEW.md#3-real-place-and-corollary-c) · [Referee witness outputs](../gramproof-review/arch_search.txt)

## 5. Floor (Corollary D, PROVEN)
By Prop. 2.1, $\hat h(Q)=\sum_v\frac16\log^+|t(Q)|_v+\sum_{v\in\{2,3,\infty\}}\Xi_v(Q)$, and each $\log^+$ term is $\ge0$.

At $p\ge5$ with $k_p>v_p(d)/6$, the marks lie in the formal group $E_j$ of the minimal model with $j=k_p-v_p(d)/6\in\mathbb Z_{>0}$. The model $y^2=x^3+16d$ is minimal at $p\ge5$. Then $Q\in E_j$ gives $v_p(t(Q))\le-6j-v_p(d)$, that is $\frac16\log^+|t(Q)|_p\ge k_p\log p$. The $\Xi$ minima give the constant.

For $K^{\rm fg}>0$, $E_1(\mathbb Q_p)$ is torsion-free for $p\ge5$. So every nonzero $Q$ in the span is non-torsion, and the bound holds for every $n$ with the same constant.

Over $\mathbb Q(\omega)$, every place above $p$ carries $E_j$, which is stable under $[\omega]$. The 3-adic place is ramified, and $\Psi\ge-\log3$ there because $\max(|t+1|,|t-8|)\ge|9|$. The complex bound of Lemma 2.2 gives the PROVEN constant $\frac13\log3+\frac{1.3274}3=0.8087$. The CHECKED value uses the complex scan.

**Numerical sanity check.** The minimum over 773 lines with $K^{\rm fg}_{\rm known}>0$ is $\min_{0\ne n,\ |n_i|\le4}\hat h(\sum n_iP_i)-K^{\rm fg}_{\rm known}=13.46$, and the same value holds over a $\mathbb Z[\omega]$ box. This is consistent, but not a sharpness test. floor_check.txt

## 6. Nine cells
Depth is a function of the point, since $t$ is model-invariant. So at each place $v$ the depth $e_v(i,j)$ of the cell $(i,j)$ is well defined, and by §3.1 it is exactly tropical on all six transversals at every finite place.

**Lemma 6.1 (PROVEN).** $f$ has its minimum attained at least twice on every transversal if and only if every sublevel set meets every transversal in 0, 2 or 3 cells.

**Theorem 6.2 (PROVEN, exhaustive over the 512 subsets).** There are 50 good sets. Let $C=\{f>\min f\}$. Then $C$ is one of:

1. $\emptyset$;
2. a nonempty subset of one row or one column, with $f$ arbitrary on $C$;
3. one transversal $T_0$, with $f|_{T_0}$ itself tropical;
4. a **corner configuration** $\{(i_0,j_0)\}\cup(\{i\ne i_0\}\times\{j\ne j_0\})$. Here the two transversals through the corner must be tropical; the other four meet $C$ in one block cell.

Up to order type there are 400 functions. The excess support, meaning the cells that exceed the minimum on some line, is $C$ in shapes (2) and (3). In shape (4) it is the block, possibly with the corner.

So the proposed "subset of a row or column, a transversal, or everything" misses shape (4), and "everything" never occurs. Whether shape (4), or a deep shape (3), is realisable by an actual square is OPEN. [ninecell.py](ninecell.py) · [ninecell.txt](ninecell.txt)

**Pairing of two cells.** Two cells $P,Q$ share a transversal $T$ exactly when they lie in different rows and columns. Let $R$ be the third cell of $T$. Then
$$
2\langle P,Q\rangle=\sum_{p\ge5}\varepsilon_{T,p}\,x_{T,p}\log p+2x_{T,2}\log2+2x_{T,3}\log3+2x_{T,\infty}+R_2+R_3+R_\infty,
$$
where:

- $x_{T,v}=e_v(R)-e_v(P)$ if $e_v(P)=e_v(Q)<e_v(R)$, and $0$ otherwise; at $\infty$, $x_{T,\infty}$ is the real excess of §0.1;
- $\varepsilon_{T,p}=2$ when the coefficients of $T$ opposite $P,Q$ are congruent mod $p$, and $-1$ otherwise.

All the line dependence is in the types $\varepsilon_{T,p}$ and in the residual constants of §0.4.

By Theorem 6.2, at each $p$ the nonzero $x_{T,p}$ occur only for transversals whose third cell lies in $C$. In shape (2), with $C$ contained in a row, this means: for every pair $P,Q$ outside $C$ whose third cell $R\in C$, $x=e(R)-\min f$.

## 7. Validation
The procedure:

1. Normalise each line to a primitive triple.
2. Compute PARI's Gram matrix on $E_D$.
3. Evaluate both Theorem A and the local prediction, all in exact arithmetic except for $\Xi_\infty$ at 60 digits.

PARI's `ellheight` factors $D$ when the model is not minimal at a prime it finds. To avoid this, the trial-division primes up to $2^{24}$ and the unfactored cofactor were placed in `addprimes`. The cofactor is coprime to the structural primes, and all points involved have nonsingular reduction at its primes. PARI documents composite entries as unsupported. The $10^{-55}$ agreement with the independent formula shows no effect on these points.

| check | result |
|---|---|
| lines: random $10^2,10^4,10^8,10^{20}$ | 800 |
| lines: one-pole type 1 / type $\omega$, with $v_p(c_0)\in\{2x,\dots,5x\}$ | 200 / 200 |
| lines: three-pole equal / unequal type 1 / unequal type $\omega$ | 200 / 200 / 200 |
| lines: mixed four-prime CRT | 200 |
| lines: deep 2-adic / deep 3-adic | 97 / 103 |
| lines: small $\lvert d\rvert\le2000$, $H\le70$, including $68$: $(1,-9,-8)$, $(1,-4,1)$, $(1,-2,-1)$ | 84 |
| lines: control packets | 800 |
| $\max\lvert\text{PARI}-\text{Theorem A}\rvert$ over all 9 entries | $6.8\cdot10^{-56}$ |
| local-lemma failures at $p\ge5$, predicted $\mu$ exactly | 0 at 2,769 excess primes (1,443 type 1, 1,326 type $\omega$) |
| lines with a three-pole prime $\ge5$ | 866 |
| finite tropical failures | 0 |
| corrected-L2 failures / literal-L2 failures | 0 of 1,474 / 327 |
| diagonal residual $\hat h-(K+X_i)$ | $[-0.4906,0.3266]$, inside PROVEN $[-0.5216,0.3662]$ |
| off-diagonal residual $2\langle,\rangle-(2X^1-X^\omega)$ | $[-1.5496,1.4873]$, inside CHECKED $\pm1.5607$ |
| observed $R_2$, $R_3$ | $\{0,\frac13,\frac23\}\log2$; $\{0,-\frac12,-\frac23,-1\}\log3$ |
| observed $R_\infty$, $\delta_\infty$ | $[-0.4619,1.0252]$, $[-0.7138,0.9901]$ |
| largest $X$ / $K$ / $\lvert2\langle,\rangle\rvert$ exercised | 24.3 / 132.1 / 48.9 |
| largest 2-adic / 3-adic excess, in units of $\log p$ | 4.67 / 5.33 |
| PARI time-outs | 0 |

Per-family residual ranges are in [summary.txt](summary.txt). The packets reproduce the cell points of `packet/controls.py` exactly; the script asserts equality of the three abscissae per packet.

**What was not exercised.** Lines of the classes 68, 181, 199 with large heights could not be constructed. The per-class constants rest on the local analysis plus 40,000 sampled $p$-adic lines and the real scan.

## 8. Status summary
- **PROVEN:** Theorem A; L1 at all primes; all local values at $p\ge5$, $p=3$ and $p=2$; corrected L2 and L3; $R_2$ set; all $\Xi$ bounds and per-$d$ $\Xi_2,\Xi_3$ sets; real tropical defect $\le\frac16\log8$; crude archimedean bounds; floor over $\mathbb Z$ and over $\mathbb Z[\omega]$; nine-cell classification.
- **Reviewed numerics:** the independent Gram sample and real-place witness computations accompany the referee report.
- **OPEN:**
  - a proof of the sharp archimedean ranges;
  - realisability of nine-cell shapes (3) deep and (4) in an actual square;
  - the divisor identities on the $\mu_6$-cover. They were not checked here, but they are consistent with the proven coefficients: $3B^1_c-B^{\rm tot}_c$ gives $2X^1-X^\omega$.

## 9. Literature check
- P. Habegger, *Intersecting subvarieties of abelian varieties with algebraic subgroups of complementary dimension*, Invent. Math. 176 (2009) 405–447. It proves the Bounded Height Theorem: for $X\subset A$, $X^{oa}\cap\bigcup_{\operatorname{codim}B\ge\dim X}B$ has bounded height. For a surface in $E^3$ this means points in subgroups of dimension $\le1$, so rank-2 points are not covered. Optimality: E. Viada, JTNB 21 (2009). [arXiv 0801.2071](https://arxiv.org/abs/0801.2071)
- F. Veneziano, E. Viada, *Explicit height bounds for $K$-rational points on transverse curves in powers of elliptic curves*, Pacific J. Math. 315 (2021) 477–503. Thm 1.2: points of rank $\le N-1$ on a transverse **curve** $C\subset E^N$ have
$$
\hat h\le D_1h_2(C)(\deg C)^{N-1}+D_2(\deg C)^N+D_3,
$$
with explicit CM constants involving $D_K$ and the conductor $f$. Cor. 1.3: in the CM case, if $\operatorname{rank}_{\operatorname{End}}E(k)\otimes\operatorname{End}(E)<N$, all $k$-points of $C$ are bounded. Curves only. [arXiv 2006.02538](https://arxiv.org/abs/2006.02538)
- S. Checcoli, F. Veneziano, E. Viada, *On the explicit Torsion Anomalous Conjecture*, Trans. AMS 369 (2017), no. 9. Explicit for relative-codimension-one torsion-anomalous points of $V\subset E^N$: explicit in the non-CM case, effective in the CM case. [AMS](https://www.ams.org/journals/tran/2017-369-09/S0002-9947-2017-06893-8/S0002-9947-2017-06893-8.pdf)
- S. Checcoli, F. Veneziano, E. Viada, *The explicit Mordell conjecture for families of curves*, with an appendix by M. Stoll. Rank-one points on curves in $E^2$. The published venue is from memory: Forum Math. Sigma 2019, not verified. [arXiv 1602.04097](https://arxiv.org/abs/1602.04097)
- E. Viada, *Explicit height bounds and the effective Mordell–Lang conjecture*, a survey with new torsion-anomalous bounds. [arXiv 1609.04607](https://arxiv.org/abs/1609.04607)
- G. Rémond, *Intersection de sous-groupes et de sous-variétés I–III*: Math. Ann. 333 (2005); J. Inst. Math. Jussieu 6 (2007); Comment. Math. Helv. 84 (2009). Bounded height on $X\cap(\Gamma+B^{[d]})$ outside an exceptional set, via a uniform Vojta inequality. It gives no explicit Gram data.
- J. H. Silverman, Math. Comp. 51 (1988) 339–358 and 55 (1990) 723–743; J. Cremona, M. Prickett, S. Siksek, J. Number Theory 116 (2006) 42–68. These are the local-height machinery behind Theorem A.

**Conclusion.** No explicit result found gives the Gram formula, or an explicit height bound for rank-$\le2$ points on a surface in $E^3$. The closest explicit statements are for curves.

## 10. Reproduction

The independent referee replay uses a compact sample, complete factorization and exact finite local checks. The archived original summary records a separate sample and uses a different factoring convention. [Independent reproducibility](../gramproof-review/REVIEW.md#6-independent-checks-and-replay) · [Original inputs](all_lines.txt) · [Original summary](summary.txt)
