# Referee report on cyclic Heron packets

**Verdict.** The scalene classification and the rank-two corollary are correct with the repairs below, taking the refereed Gram formulas, height comparisons, and pure-word enumeration as inputs. The published off-diagonal constants and the list of 457 finite words are correct. The original large-index run has a proof gap because its candidate filter uses an uncertified numerical height. The exact sieve accompanying this review closes that gap. The unrestricted claim about non-scalene packets is false. [Report under review](../rankone/REPORT.md)

## 1. Two-sided Gram inequality

**Correct as stated for the assembled constants.** With the local convention of the Gram referee, the off-diagonal leading term is $2X_i-3X_i^\omega$ and its error is $\delta_\infty+E_i$, where $E_i=R_2+R_3+\Delta\Xi_\infty$. The exact finite sets and $-L_\pm\le\Xi_\infty\le U$ give
$$
-\log 3-L_\pm-2U\le E_i\le \tfrac23\log 2+U+2L_\pm .
$$
The following real-place calculation confirms the use of the sharper constants from the Gram referee's case bounds. [Safe inequalities](../gramproof-review/REVIEW.md#safe-inequalities)

Normalize $H=\max(|a|,|b|,|c|)=1$ and single out $c$, with $|a|\ge |b|$. Put $B_i=\max(|D|,4|a_j a_k|^3)$, $B_*=\min_i B_i$, and $M_c=\max(4|N_c|^3,|c|^6|D|)$. The ratio for the defect is
$$
e^{6\delta_\infty}=\frac{M_c}{B_aB_b}\left(\frac{B_*}{B_c}\right)^2 .
$$
Here $1/2\le\max B_i\le5$ and $M_c\le5324$. For the lower bound on $\max B_i$, either a second magnitude is at least $1/2$, or $|D|\ge(1-2/8)^2-4/64=1/2$ by using the largest coefficient in the discriminant formula. For the ratio between the two smaller $B_i$, order the cubed magnitudes as $(\lambda,1,w)$ after dividing by the middle one, with $\lambda\ge1\ge w$. Their ratio is at most $\lambda$. If $\lambda\ge J=2+\sqrt 8$, then the normalized $D$ is at least $\lambda(\lambda-4)>0$ and the ratio is at most $\max(1,4/(\lambda-4))\le J$. When $D<0$, $\lambda<4$.

The identity $N_c=(a+b)W_0+ab(a^2+3ab+b^2)$ with $W_0=a^3+b^3-c^3$ and $W_0^2=D+4(ab)^3$ follows by expansion. If $|D|\le|ab|^3$, then $ab>0$. For $z=|a+b|/\sqrt{ab}\ge2$, one has $N_c/(ab)^2\ge z^2+1-\sqrt5z\ge z^2/8$, where the last difference is positive at $z=2$ and increasing afterwards.

- If $c$ has smallest magnitude, $B_c$ is largest and $B_*^2/(B_aB_b)\in[1/J,1]$. If $|c|<1/2$, the numerator satisfies $M_c\ge4(5/16)^3$ by the bound on $N_c=(a^2+ab+b^2)^2-c^3(a+b)$. Otherwise the auxiliary inequality gives $N_c\ge1/32$ when $|D|\le|ab|^3$, and $M_c\ge |c|^6|ab|^3$ suffices when $|D|>|ab|^3$. Consequently the ratio is between $1/(25J2^{13})$ and $4\cdot5324$.
- If $|c|\ge|b|$, $B_b$ is largest and $B_*/B_c\ge1/J$. When one of $|a|,|c|$ is below $1/2$, $|D|\ge1/2$ and $M_c\ge1/128$. Indeed, if $|c|\ge1/2$ use the second entry of $M_c$. Otherwise $|a|=1$ gives the preceding bound $4(5/16)^3$. The ratio lies between $1/(128\cdot25J^2)$ and $4\cdot5324$. When both are at least $1/2$, put $B=\max(|D|,|b|^3)$. Then $B/2\le B_a\le4B$, and $|W_0|\le\sqrt{5B}$ gives $|N_c|\le(2\cdot5^{2/3}+5)B^{1/3}\le11B^{1/3}$. This yields $M_c\le5324B$. For $|D|>|ab|^3$, $|D|\ge B/8$ and $M_c\ge B/512$. Otherwise $N_c\ge |b|/64$, $B=|b|^3$, and $M_c\ge B/65536$. The ratio lies between $1/(65536\cdot20J^2)$ and $4\cdot5324$.

**Decimal endpoints need outward rounding.** The exact logarithmic endpoints just established are $-2.872521449612\ldots$ and $1.661045756772\ldots$. Use $[-2.872522,1.661046]$ at six decimal places or $[-2.8726,1.6611]$ at four. The intervals for $E_i$ should read $[-1.615857,1.091122]$ for $D>0$ and $[-1.599972,1.059352]$ for $D<0$ if stated with six decimal places. The exact $D<0$ lower diagonal endpoint is $-\log 3/4-\log 2/3$, with safe decimal $-0.505703$. These corrections concern decimal displays of the intermediate bounds. Adding the **exact** endpoints before rounding gives $\delta_\infty+E_i\in[-4.488378,2.752168]$ and the stated common diagonal interval $[-0.521588,0.366205]$. I certified these comparisons with rational bounds on the logarithms. Since $0\le X_i^\omega\le X_i$, the result is
$$
-X_i-4.488378\le 2\langle P_j,P_k\rangle\le 2X_i+2.752168 .
$$
[Constant certificate](audit_words.py) · [Output](audit_words.txt)

## 2. Index bounds and completeness

**Correct as stated for the six inequalities and the word list.** Torsion pairs to zero in the height form. Substituting $X_i=n_i^2g-K-\Xi_i$ and using the lower endpoint of $\Xi_i$ in both substitutions gives
$$
(n_jn_k-n_i^2)g\le 1.897672-K,\qquad
-(2n_jn_k+n_i^2)g\le5.009966-K .
$$
Each local depth is nonnegative, so $K\ge0$, and setting $K=0$ relaxes all six inequalities simultaneously. At that value, nonpositive coefficients are automatic, and positive coefficients give the minimum of rational upper bounds on $g$. This explains why the weakest height test is at the floor $0.074$. The closed floor used by the search gives the same list as the strict floor, because no finite word has $g_{\max}=0.074$.

Nontorsion marks give $n_i\ne0$. Changing the sign of $G$ negates all indices and preserves the offsets. Permutations move offsets with their indices. Thus take either $1\le a\le b\le c$ as indices, or $1\le a\le b$ and $c=-s<0$. With $A=1.897672/0.074$ and $B=5.009966/0.074$, the all-positive, unequal case gives $a(c-a)\le A$, hence $a\le25$ and $c\le26$ by maximizing $a+A/a$ at the endpoints. In the mixed case,
$$
s\le a/2+B/(2a),\qquad a^2\le ab\le s^2+A.
$$
Combining these gives $3a^2/4\le A+B/2+B^2/(4a^2)$, which fails at $a=10$ and thereafter. For $1\le a\le9$, the bound on $s$ is at most its maximum at an endpoint, so $s\le34$. Finally $b\le(a^2+B)/(2s)<75$. These bounds make the search finite apart from the same-sign equal words $(n,n,n)$.

Independent enumeration matches the source file word for word, including its exact height caps. There are 457 finite words, of which 184 have distinct absolute indices with maximum 17, and 273 have a repeat with maximum 34. The 153 finite words with $g_{\max}>0.15$ have maximum index 17. Among the 40 finite words of maximum index at least 19, the largest height cap is $2504983/18500000=0.135404486486\ldots$ at $(1,1,-19)$. Thus $0.13541$ as written in the report is safe and $0.1354$ is too small as a cap from these inequalities. Every one of these words has repeated absolute indices. A zero-offset scalene packet cannot use such a word. The exact shifted sieve in §3 covers all forty. The all-equal words of arbitrarily large index are handled by the separate orbit argument. [Enumeration](audit_words.py) · [Output](audit_words.txt)

## 3. Torsion and elimination

**The families and the order-three orbit identity are correct.** By the rational Mordell torsion classification, the rank-zero cases $k\in\mathbb Q^{\times 6}$ and $k\in-432\,\mathbb Q^{\times 6}$ can be removed. The remaining nontrivial torsion groups are order three for $k$ square with generator $(0,\sqrt{k})$, and order two for $-k=e^3$ with generator $(e,0)$. For a nontorsion $G$, $t=x(G)^3/k$ avoids $0,-1$. The representative
$$
(x(G),y(G),k)=(t(t+1),t(t+1)^2,t^2(t+1)^3)
$$
is obtained by rational Weierstrass scaling. For instance the ratio of $y/x$ on two models with the same $t$ yields the scaling factor. The square condition is exactly $t=Y^2-1$ and the cube condition is exactly $t=r^3$. Taking all offsets in the corresponding cyclic group accounts for either choice of order-three generator. [Torsion input](../packet/REPORT.md)

The chord from $P$ to $T=(0,m)$, where $k=m^2$, gives $F(Y)=(Y-3)/(Y+1)$ for $Y=y(P)/m$. The second iterate is $(-Y-3)/(Y-1)$, the third is $Y$, and $YF(Y)+YF^2(Y)+F(Y)F^2(Y)=-9$. The poles $Y=\pm1$ correspond to torsion, which the hypotheses exclude. Thus the orbit product sum is $-9k$. An all-equal index scalene packet requires three different offsets, hence precisely this orbit on an order-three family. The Heron mark condition is $\sum_{i<j}y_i y_j=-k$, obtained by expanding the marks. Since $k\ne0$, the orbit is excluded. On the order-two family the chord with $(e,0)$ gives $x(P+T)=e(x+2e)/(x-e)$ and $y(P+T)=-3e^2 y/(x-e)^2$. The denominator vanishes only at the torsion point on the curve. Both translation formulas and the orbit identity were checked independently by symbolic arithmetic and the order-three identity was also checked at a rational nontorsion point. [Exact GP checks](audit_symbolic.gp) · [Output](audit_symbolic.txt)

**Part A is correct.** For the 164 finite words of maximum index at most six, I rebuilt the coordinates with PARI's group law over a rational function field, using independent words and all nonzero offset patterns. For a nontorsion specialization, no nonzero multiple plus torsion can equal $O$. In the source recurrence, equality of $x(iG)$ and $x(G)$ for $i\ge2$ implies $iG=\pm G$, so the recurrence's chord denominators also cause no lost nontorsion cases. Translation denominators can vanish only at torsion. Clearing denominators is therefore valid on the required domain. The 1,148 order-two and 4,264 order-three nonzero polynomials give 248 and 3,462 rational root occurrences, respectively. All have $t=0,-1,8$, with the first two degenerate and $t=8$ torsion, checked by $[6]G=O$. I also replayed the four pure sign patterns on $(1,2,3)$, obtaining just the nontorsion root $t=2$ with both relative signs positive. The full pure-word census through index 18 is used as the refereed input. [Symbolic replay](audit_symbolic.gp) · [Output](audit_symbolic.txt) · [Pure-word input](../packet/REPORT.md)

**Part B is correct with an exact replacement for the height filter.** In the 293 remaining words the largest $g_{\max}$ is $0.385382$. With multiplicative height $H=\exp(h)$, $W=t/4$ gives $H(t)\le72e^{6g}$. If $Y=u/v$ in lowest terms, $\gcd(u^2-v^2,v^2)=1$ and $\max(|u^2-v^2|,v^2)\ge\max(|u|,v)^2/2$. For the order-two family $H(t)=H(r)^3$. The parameter bounds are therefore correctly derived. Even with $g\le0.3854$, $12 e^{3g}<39$ and $72e^{6g}<9^3$, certified by rational exponential bounds. It suffices to take $H(Y)\le38$ and $H(r)\le8$. The original parameter loops cover these. Running through reduced fractions with positive denominator reproduces their reported counts of 17,543 and 1,111 in the larger boxes. The filter at line 105 of the source GP script discards candidates using an absolute margin of $10^{-9}$ on a numerical PARI height with no certified error bound. That run by itself does not establish exact exhaustiveness. Source filter · [Rational bounds](audit_words.txt)

The replacement enumerates **every** reduced rational in the required boxes and every one of the 293 words and its nonzero offset patterns. It skips parameters $t=0,-1,8$ for the proved degeneracy or torsion reasons. For each tested prime it retains a case if the parameter has a pole, the model has bad reduction, any mark reduces to $O$, or the finite ordinate equation holds modulo the prime. All finite points can be reduced through the group law at the good primes used. Any rational solution must therefore survive every prime. There are 84 eligible order-two parameters with 2,051 word–offset pairs each and 1,794 order-three parameters with 7,618 pairs each. All disappear by $p=43$ and $p=67$, respectively. This supplies a complete exclusion without a pointwise height filter. [Exact sieve](audit_large.py) · [Output](audit_large.txt)

**The unrestricted non-scalene assertion is wrong.** The primitive positive line $(1,1,2)$ has $D=32$ and marks $(G,G,G+T)$ on $y^2=x^3+512$, where $G=(8,-32)$, $T=(-8,0)$, and $G+T=(4,24)$. The torsion classification gives order two as the only possible nontrivial torsion on this curve, and $G$ has nonzero ordinate. The product sum is $1024-2\cdot32\cdot24=-512$. This is an all-equal word with two different offsets. The source computations cover the 457 finite words and the orbit argument covers all-equal **scalene** words. Restrict the universal exclusion of torsion-shifted packets to scalene packets. [Assertion being corrected](../rankone/REPORT.md) · [Counterexample replay](audit_symbolic.txt)

## 4. Scalene transversals, the exceptional line, and rank

**Correct with simultaneous sign included in the line symmetry.** Since $a,b,c\ne0$, equality of two mark abscissae is exactly equality of the corresponding two coefficients. For a positive grid the three coefficients are products of positive off-transversal cell roots. Dividing them by their gcd and transferring all three marks by the resulting rational isomorphism preserves positivity, distinct abscissae, rank, and the sextic class. The physical nontorsion hypotheses apply to these cell marks. [Grid marks](../kill/REPORT.md) · [Nontorsion of the cell marks](../ranksieve/REPORT.md)

The surviving pure word gives $x(G)=6s^2$, $y(G)=18s^3$, $k=108s^6$ for $s=y(G)/(3x(G))$. In the model $k=6912=16\cdot432$ the checked multiples are $(24,144),(-12,72),(-8,-80)$. Undoing the scaling on $E_D$ and using $a^3=-(y_b+y_c)/8$ and its cyclic analogues gives $(a,b,c)=(s/2)(1,-2,-3)$ up to permutation. Integral primitivity forces $s/2=\pm1$. Replacing a generator by its negative changes all free index signs, and simultaneously negating the coefficients negates the marks. The latter is the line symmetry needed to list just one signed representative. A fixed rational model change preserves each abscissa sign. [Coordinate replay](audit_symbolic.txt)

For a rank-one subgroup $\Gamma\subset E(\mathbb Q)$, take its image in the finitely generated free group $E(\mathbb Q)/E(\mathbb Q)_{\rm tors}$. The saturation is the intersection of its one-dimensional rational span with that free lattice. It is generated by a primitive lattice vector, and any rational lift $G$ of this vector writes each original mark as $n_iG+T_i$. Rank zero would make every mark torsion. The theorem then excludes rank one on every positive scalene transversal. No assumption on the ambient rank is needed.

The stronger count of at least five scalene transversals uses the earlier at-most-one-per-parity bound and the shared-cell argument. At a shared cell, order the row and column arms. The two crossed products are strictly between the two uncrossed extremes. Isoscelesness of both triples would make the equal crossed products the middle term of a nonconstant progression of positive rational cubes, which the cited cubic progression theorem excludes. One scalene transversal already implies the ambient rank bound. There is also a direct way to see one exists. After sorting rows and columns the semi-magic grid has entries $M_{ij}=m+x_i+y_j$, strictly increasing along both axes. Along the increasing diagonal the three cubed coefficients $M_{01}M_{10}<M_{02}M_{20}<M_{12}M_{21}$ are distinct. [Parity calculation](../lines/REPORT.md) · [Shared-cell argument](../shapes/REPORT.md)

## 5. Reproduction and safe statement

From this directory, set GP to the supplied PARI executable and run the following in Bash. The symbolic run should end in PASS with no GP error, and the modular run should end with zero survivors.

~~~bash
nice -n 19 python3 -B audit_words.py
nice -n 19 "$GP" -fq audit_symbolic.gp < /dev/null
nice -n 19 python3 -B audit_large.py
~~~

**Safe to use.** Subject to the stated refereed inputs and the exact large-word replacement above, a primitive integral Heron line with $abcD\ne0$, three nontorsion marks and pairwise distinct abscissae has rank-one mark span exactly for the permutations and simultaneous negations of $(1,-2,-3)$. Its class is $d=432$, and two abscissae are negative. Consequently each scalene transversal of a positive $3\times3$ semi-magic square of nine distinct integer cubes has rational mark rank at least two, and every sextic class carrying such a square has Mordell–Weil rank at least two.

