# Cyclic packets: a uniform exclusion

> Publication version with the independent referee’s exact modular replacement and the scalene scope. The referee report gives the precise outward-rounded constants. [Referee report](../rankone-review/REVIEW.md)

## Theorem

**Theorem (PROVEN, with the dependencies of §5).** Let $d\ne0$, $E_d:y^2=x^3+16d$, and let $(a,b,c)\in\mathbb Z^3$ be a primitive line of class $d$ with $abc\ne0$. Suppose its three marks are non-torsion, have pairwise distinct abscissae (scalene), and are cyclic: $P_i=n_iG+T_i$ with $G\in E_d(\mathbb Q)$ of infinite order, $n_i\in\mathbb Z$ and $T_i\in E_d(\mathbb Q)_{\rm tors}$.

Then, up to permuting the line coefficients and simultaneously reversing their signs, the packet is $(G,2G,3G)$ on $E_{432}$ with $t(G)=2$. This is the line $(1,-2,-3)$, with marks $(24,144),(-12,72),(-8,-80)$ on $y^2=x^3+6912$. Two of its abscissae are negative.

**In no sextic class is there a physical scalene cyclic packet.**

**Corollary (PROVEN).** Take any positive square of nine distinct integer cubes, of class $d$. In it, the three cell points of every scalene transversal generate a subgroup of $E_d(\mathbb Q)$ of rank at least 2. Hence $\operatorname{rank}E_d(\mathbb Q)\ge2$.

*Proof of the corollary.* Physical marks are non-torsion with positive abscissae, and a positive distinct square has at least five scalene transversals (packet report §1). Suppose the span $\Gamma$ of the three cell points of a scalene transversal had rank $\le1$. Rank 0 is impossible. If the rank is 1, let $\Lambda=\{P:mP\in\Gamma\text{ for some }m\ge1\}$. Then $\Lambda\cong\mathbb Z\oplus E(\mathbb Q)_{\rm tors}$, and a generator $G$ of its free part writes every mark as $n_iG+T_i$. This is a physical scalene cyclic packet, which the theorem excludes. ∎

The proof has three steps:

1. The proven Gram inequalities force a finite list of index words: 457 up to symmetry, plus $(n,n,n)$.
2. Equal indices are killed by an identity.
3. Every remaining word is settled by exact elimination.

For the finite words the earlier caps ($\sum n_i^2<407251/0.074$, $\max|n_i|\le2345$) are superseded by $\max|n_i|\le34$.

## 1. The two-sided inequality (item 1)

**Proposition 1 (PROVEN).** Fix a primitive line with $abc\ne0$, $D\ne0$, and a position $i$ with $(j,k)$ the other two. Let $X_i$ be the total excess at mark $i$ over all places, real place included, and $X_i^\omega\le X_i$ its type-$\omega$ part at primes $p\ge5$. Then
$$
\hat h(P_i)=K+X_i+\Xi_i,\qquad \Xi_i\in[-0.521588,\ 0.366205],\qquad K\ge0,
$$
$$
2X_i-3X_i^\omega-4.488378\ \le\ 2\langle P_j,P_k\rangle\ \le\ 2X_i-3X_i^\omega+2.752168 .
$$
Consequently
$$
-X_i-4.488378\le2\langle P_j,P_k\rangle\le2X_i+2.752168 .
$$
Both hold for either sign of $D$.

*Proof.*

- **Finite places.** By the Gram report Theorem B, as refereed [REVIEW §2](../gramproof-review/REVIEW.md):
$$
2\langle P_j,P_k\rangle=\sum_{p\ge5}(2x_p^1-x_p^\omega)\log p+2x_{2,i}\log2+2x_{3,i}\log3+\mu_i(\infty)+R_2+R_3+\Delta\Xi_\infty .
$$
  Here $R_2\in\{0,\frac13,\frac23\}\log2$ and $R_3\in\{0,-\frac12,-\frac23,-1\}\log3$, both proven.
- **Archimedean correction.** $\Delta\Xi_\infty=\Xi_\infty(S_i)-\Xi_\infty(P_j)-\Xi_\infty(P_k)$ with $-L_\pm\le\Xi_\infty\le U$, where:
  - $U=\frac13\log\frac32$;
  - $L_+=\frac13(\log2+\frac12\log\frac{11}{10})$ for $D>0$;
  - $L_-=\frac13\log2$ for $D<0$.

  Together this gives
$$
E_i=R_2+R_3+\Delta\Xi_\infty\in[-\log3-L-2U,\ \tfrac23\log2+U+2L]=\begin{cases}[-1.615857,1.091122]&D>0\\ [-1.599972,1.059352]&D<0.\end{cases}
$$
- **The real place, the only previously unproven ingredient.** Write $\mu_i(\infty)=2x_{\infty,i}+\delta_\infty$. The referee proves $-\frac{25}6\log2\le\delta_\infty\le\frac{15}6\log2$ [The real-place review](../gramproof-review/REVIEW.md#3-real-place-and-corollary-c).

  I re-checked that proof line by line, including:
  - the identity $N_c=(a+b)W_0+ab(a^2+3ab+b^2)$ with $W_0^2=D+4(ab)^3$;
  - the bound $N_c\ge ab(a+b)^2/8$ when $|D|\le|ab|^3$;
  - the defect ratio $\le J=2+\sqrt8$, or $\le4$ for $D<0$;
  - the two cases "smallest coefficient opposite $i$" and "not".

  Keeping its exact case constants instead of rounding them to powers of 2 gives
$$
e^{6\delta_\infty}\in\Big[\frac1{65536\cdot20\cdot J^2},\ 4\cdot5324\Big],\qquad \delta_\infty\in[-2.872522,\ 1.661046].
$$
  So the exact form $2x+\delta$ is proven, with these constants.
- **Assembly.** Adding $\delta_\infty+E_i\in[-4.488378,2.752168]$ to the finite type-1 and type-$\omega$ terms gives the second display. Then $0\le X_i^\omega\le X_i$ gives the third. The diagonal is Theorem A with the refereed outward bounds; for $D<0$ the lower end is $-\frac14\log3-\frac13\log2>-0.505703$. ∎

All constants are recomputed with outward rounding in [constants.py](constants.py) and [constants.txt](constants.txt).

**Not proven.** The sharper CHECKED real ranges ($\delta_\infty\in[-0.744,0.991]$) were not proven and are not used. The proven constants suffice.

## 2. Admissible index words (item 2)

For a cyclic packet, $\hat h(P_i)=n_i^2g$ and $\langle P_j,P_k\rangle=n_jn_kg$ with $g=\hat h(G)>0.074$ (packet report §3). Substituting $X_i=n_i^2g-K-\Xi_i$ into Proposition 1 gives, for every position $i$:
$$
(U_i)\quad (n_jn_k-n_i^2)\,g\le C_U-K,\qquad (L_i)\quad -(2n_jn_k+n_i^2)\,g\le C_L-K,
$$
with $C_U=1.897672$ and $C_L=5.009966$, both outward rounded. $K=0$ is the most permissive value.

For a word $w$, let $g_{\max}(w)$ be the supremum of the $g$ satisfying all six inequalities. The word is **admissible** if $g_{\max}(w)\ge0.074$.

**Lemma 2 (PROVEN).** Every admissible word other than $(n,n,n)$ (equal, same sign) has $\max|n_i|\le74$.

*Proof.* Put $A=C_U/0.074<25.65$ and $B=C_L/0.074<67.71$. Normalise $G\mapsto-G$ so that at most one index is negative.

- **All indices positive,** $n_a\le n_b\le n_c$, not all equal. $(U_a)$ gives $n_a(n_c-n_a)\le n_bn_c-n_a^2\le A$. So $n_a\le25$ and $n_c\le n_a+A/n_a\le26$.
- **One index negative,** $n_c<0<n_a\le n_b$.
  - $(L_a)$ gives $|n_c|\le n_a/2+B/(2n_a)$.
  - Then $(U_c)$, $n_a^2\le n_an_b\le n_c^2+A$, forces $\frac34n_a^2\le A+\frac B2+\frac{B^2}{4n_a^2}$, hence $n_a\le9$.
  - So $|n_c|\le34$, and $(L_a)$ gives $n_b\le(81+B)/2<75$. ∎

**Enumeration (PROVEN, exact rational arithmetic, box $|n_i|\le80$).** Up to permutation of the marks and global sign:

- there are **457** admissible words besides $(n,n,n)$, with largest index **34**;
- **184** have pairwise distinct absolute indices, the largest being **17**;
- **273** have a repeated absolute index;
- the 40 words containing an index $\ge19$ all have $g_{\max}\le0.13541$;
- every word with $g_{\max}>0.15$ has $\max|n_i|\le17$.

[words.py](words.py) · [words.txt](words.txt) (word, $g_{\max}$) · [words_summary.txt](words_summary.txt)

**Comparison with the parent's sketch.** With the parent's constants (1.934, 2·2.513) the same code gives 466 words up to permutation and sign, still with max index 34. The parent's count of 540 could not be reproduced under any of the symmetry conventions tried. The qualitative facts agree: max index 34, and max index $\le17$ once $g>0.15$.

## 3. Equal indices and torsion translates (item 2, PROVEN)

**Rational torsion with an infinite-order point.** By the Mordell torsion classification, rational torsion on $y^2=x^3+k$ is one of:

- $\mathbb Z/6$: $k\in\mathbb Q^{\times6}$, the curve $E_1$;
- $\mathbb Z/3$ with $x=0$: $k$ a square;
- $\mathbb Z/3$ with $x\ne0$: $k\in-432\mathbb Q^{\times6}$, the curve $E_{-432}$;
- $\mathbb Z/2$: $-k$ a cube.

$E_1$ and $E_{-432}$ have rank 0: they are Euler's cases of Fermat for exponent 3. PARI confirms analytic rank 0 and `ellrank` gives $[0,0]$ [torsion_identity.txt](torsion_identity.txt). So a cyclic packet with $G$ of infinite order and some $T_i\ne O$ lives in one of two families. Write each pair $(E,G)$ as $x=t(t+1)$, $y=t(t+1)^2$, $k=t^2(t+1)^3$ with $t=x(G)^3/k$, as in `small_words.gp`.

- **Z3 family.** $k$ is a square iff $t=Y^2-1$ with $Y=y(G)/\sqrt k\in\mathbb Q$. Here $T=(0,m)$, and translation by $T$ acts on $Y=y/m$ by $Y\mapsto(Y-3)/(Y+1)$.
- **Z2 family.** $-k$ is a cube iff $t=r^3$. Here $T=(e,0)$ with $e=-r^2(r^3+1)$, and
$$
x(P+T)=e(x+2e)/(x-e),\qquad y(P+T)=-3e^2y/(x-e)^2 .
$$

Both translation formulas are verified symbolically modulo the curve equation in [torsion_identity.gp](torsion_identity.gp).

**Equal indices.** The only unbounded admissible words are $(n,n,n)$. Without torsion, two marks of such a word coincide. With torsion, three distinct marks need three distinct offsets, so $\mathbb Z/3$, and the packet is $\{P,P+T,P+2T\}$. Using $Y\mapsto(Y-3)/(Y+1)$,
$$
\sum_{i<j}y(P+iT)\,y(P+jT)=-9m^2=-9k\quad\text{identically on }E .
$$
This was verified symbolically. Since the packet equation needs $-k$, **$\{P,P+T,P+2T\}$ is never a packet**, on any curve, physical or not.

## 4. Exact elimination (item 3)

**Torsion-free words (PROVEN).** Without torsion, a scalene word needs pairwise distinct absolute indices. All 184 such admissible words have $\max|n_i|\le17$. `small_words.gp` (packet report §3) tests every word $(a,\pm b,\pm c)$ with $0<a<b<c\le18$. That is every sign pattern up to the global sign, and every assignment to the marks, since the packet equation is symmetric. It finds all rational roots $t$ of the exact numerator. The only non-torsion solution is $(1,2,3)$ at $t=2$: the $d=432$ packet, which has negative abscissae.

I replayed it from a copy with identical output: 3,264 words, one root, no positive triple [small_words_replay.txt](small_words_replay.txt). So no torsion-free scalene cyclic packet exists besides the $d=432$ one.

**Torsion-shifted words.** For the 164 admissible words of maximum absolute index at most six, the independent symbolic replay tests all 7 nonzero offset patterns for order two and all 26 for order three. It computes the marks by the group law over a rational function field, clears the denominators of the ordinate product equation, and finds the rational roots of the exact numerator. On a nontorsion specialization every nonzero multiple plus torsion stays finite. The roots have $t=0,-1,8$, which are degenerate or torsion.

For the other 293 words, $g_{\max}\le0.3854$ and $H(t)\le72e^{6g}$. On the order-three family $H(t)\ge H(Y)^2/2$, and on the order-two family $H(t)=H(r)^3$. The certified parameter bounds are $H(Y)\le38$ and $H(r)\le8$. For each reduced fraction and admissible word and offset pattern, retain a case at a prime if the parameter has a pole, the model has bad reduction, a mark reduces to the identity, or the ordinate relation holds modulo the prime. Every rational candidate survives each such necessary test. All candidates disappear by 43 for order two and 67 for order three. This replaces the original enumeration's uncertified floating-point height filter. [Completeness and exact replay](../rankone-review/REVIEW.md#3-torsion-and-elimination) · [Symbolic program](../rankone-review/audit_symbolic.gp) · [Exact modular program](../rankone-review/audit_large.py)

The separate all-equal case in §3 applies to scalene packets. A positive non-scalene counterexample is $(1,1,2)$, with marks $(G,G,G+T)$, where $G=(8,-32)$ and $T=(-8,0)$ on $y^2=x^3+512$.

## 5. Theorem, proof summary and dependencies (item 4)

The proof chain:

1. A scalene cyclic packet has an admissible word (§2), or is $(n,n,n)$.
2. $(n,n,n)$ is excluded by §3.
3. Torsion-free admissible scalene words are settled by `small_words.gp` (only $d=432$, non-physical).
4. Torsion-shifted words are settled by §4.

Dependencies:

- [Gram report](../gramproof/REPORT.md): Theorem A and the finite-place Theorem B.
- [Referee report](../gramproof-review/REVIEW.md):
  - corrected Ξ bounds $L_\pm$, $U$;
  - $R_2$, $R_3$ sets;
  - the real-place bound on $\delta_\infty$, re-checked here.
- [Packet report](../packet/REPORT.md):
  - §1: conventions — physical marks are non-torsion with positive abscissae, and at least five transversals are scalene;
  - §3: $\hat h(G)>0.074$, $h(W)\le6\hat h+\log18$, and `small_words.gp`;
  - §4: torsion classification.
- Classical: rank 0 of $y^2=x^3+1$ and $y^2=x^3-432$.
- The finite word list, the small pure-word census and the referee’s exact shifted-word replay.

The proof uses exact rational and finite-field arithmetic for the word eliminations. The word and height inequalities use the certified constants in the referee report.
