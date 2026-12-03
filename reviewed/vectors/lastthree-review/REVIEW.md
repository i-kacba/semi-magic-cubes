# Referee report: "The last three sextic classes: a modulo-72 profile for all nine cells" (vectors/lastthree/REPORT.md)

## Verdict

**The report is correct. I found no wrong step and no gap in anything its four claims use.**

- **(a)** For $d=68$ every configuration with a line of direction 2 is excluded, so all six lines have direction 4.
- **(b)** Modulo $72E_d(\mathbb Q)$, after a possible transposition, the nine cell points are constant along rows, with residues $(O,R,-R)$ in the zero-axis cases and $\pm(-2B,-2A,-A-B)$ in the remaining case of 68.
- **(c)** The size bounds $Z>10^{438}$, $10^{413}$, $10^{2453}$, $10^{4850}$ follow. I recomputed all four numbers.
- **(d)** The 7-adic statements for 181 and 199 are correct. They are not used as exclusions anywhere.

The three classes stay open, as the report says. Nothing in it claims otherwise.

Recomputed with code I wrote myself, all in agreement with the report:

- the cell sieve for **all four cases at moduli 12, 36 and 72**, with a different prime schedule (every good prime up to a bound, in increasing order), with and without the inert deletion rule;
- the class table of $iA+jB$ and the four direction fields of 68, from actual points;
- the argument at 373 for direction 2 (all 387 tuples, two independent zero-class tests, logarithm digits by two methods);
- canonical heights, the minimal-height enumeration, the full-basis argument and the four size bounds;
- thirteen exact lines of my own choice against the 7-adic direction table.

No step needs GRH, a parity conjecture, BSD or a numerical rank (item 6).

On the question beyond the report: I see no reason why the boundary-only outcome must persist, and no way for sieving alone to turn it into an exclusion. Persistence at every modulus would imply that the class contains no rational line at all, signed lines included, which is a harder statement than the one wanted. A real line in class 432 is a boundary configuration modulo 3, so no formal lifting step exists. Details are in the last section.

| Item | Verdict |
|---|---|
| 1. Section 1, $d=68$: class bookkeeping, all-2 case at 463, mixed case at 373 | Correct. 373 and 463 recomputed. |
| 2. Section 2, cell sieve: basis, local lists, quotient, lifting, schedule | Correct. Survivor sets recomputed independently at 12, 36, 72 for all four cases. |
| 3. Section 3: row-constant residues, boundary configurations | Correct. |
| 4. Section 4: heights and bounds on $Z$ | Correct. All constants and the four exponents recomputed. |
| 5. Section 5: 7-adic analysis for 181, 199 | Correct, and not used as an exclusion. |
| 6. Strongest statements and dependencies | Listed below. No GRH, parity or BSD. |

## Findings, most severe first

There is no defect and no gap. What follows are doubts and optional remarks.

**D1 (doubt, where the weight sits for "all six in direction 2").** This case rests on the refereed injectivity lemma of the paired sieve, exactly as four of the five two-line exclusions did. The report extends the certificate at 463 from a shared *zero* mark to *any* shared mark by citing the previous referee's observation. I checked the fact behind it directly: at 463 all 648 arm–scale combinations of the 36 admissible tuples have a rooted trace cubic, so the root filter removes nothing and the refereed computation is literally the one needed. The extension is sound. [Output](mixed_check.txt)

**D2 (doubt, scope).** I did not re-referee the inputs: the forced shapes, the field of each direction, the rank bounds over $\mathbb Q$ and over the cubic fields, the maximal-exponent lemma, the Vandermonde digit, the injectivity lemma, and the census leaving 68, 181, 199. I re-derived the one input the sieve leans on most, the one-pole rule, from the two factorisations $(y_a+y_b)(y_a+y_c)=x_a^3$, $(y_b+y_a)(y_b+y_c)=x_b^3$.

**D3 (doubt, common-mode software).** The rank of $E_d(\mathbb Q)$ is PARI's `ellrank` upper bound. The sieve itself is confirmed by two unrelated implementations (the authors' C++, my numpy code), which agree prime by prime.

**O1 (optional, the inert deletion rule is not needed).** The rule is correct (item 2). It is also immaterial: without it my sieve returns the same survivor sets at 36 and 72 in all four cases. Dropping it removes the dependence of Section 2 on the identification of the line field. For 181 and 199 the sieve then uses only the basis, the class table and the packet identities. [199 and 68](exp_noinert.txt) · [181](exp_181_noinert.txt)

**O2 (optional, a missing end-to-end control).** The report's controls test the reduction rules on real packets, but never the whole pipeline (basis, coset labels, class order, lifting) on a class that contains a real line. I ran it. In class 96 the survivors modulo 72 are the 1,728 boundary triples plus exactly two more: the packet of the real line $(1,9,10)/3$ and its negative. In class $-23$ the packet of $(2,3,4)$ survives every stage. This shows the sieve neither loses a real packet nor keeps spurious ones in class 96, and it is the best evidence that "boundary only" for 181 and 199 reflects the absence of small lines. [Bases](control_basis.txt) · [Result](control_lines2.txt)

**O3 (optional, an elementary reading of the result).** A point of $72E_d(\mathbb Q)$ reduces to $O$ at every good $p$ with $\exp E_d(\mathbb F_p)\mid72$. The abscissa of a zero-row cell is $4b_0c_0/v^2$, so each such prime divides the scale $v$. Up to 20,000 these primes are $5,11,13,17,23,37,71,193,1801,5113$ for 181, $5,7,11,13,17,19,23,71,307,433,1657,1801$ for 199 and $5,11,19,23,71,73,307$ for the zero-axis case of 68. This is weaker than the height bound but needs no heights, and it is the form in which the question beyond the report is easiest to think about. [List](scale_primes.txt)

**O4 (optional, the bounds can be raised cheaply; not refereed).** With the same code I lifted the modulo-12 survivors to modulus 60. For 199 and for the zero-axis case of 68 the survivors are exactly the boundary triples. For 181 the 16 other survivors all project to triples that are already excluded modulo 36. So in all three zero-axis cases the zero-row points would lie in $360E_d(\mathbb Q)$, which multiplies the three exponents by 25. For 199 modulus 216 is also boundary-only. Modulus 144 is not, with the primes I used: all primes up to 3000 and six larger ones (up to 7487) leave 134 other survivors, each differing from a boundary triple only by the single class $72(A+B)$ in the zero mark or in the sum of the other two. So the prime 5 and a further factor 3 come cheaply, a further factor 2 does not. These are experiments with my code, not certified statements; the authors can certify them with their own verifier. [60, class 199](exp_m60_199.txt) · [60, class 68](exp_m60_68.txt) · [60, class 181](exp_m60_181.txt) · [181 analysis](exp_m60_181_analysis.txt) · [216](exp_m216_199.txt) · [144](exp_m144b_199.txt) · [144 analysis](exp_m144_199_analysis.txt)

**O5 (optional, wording).** The table "Mod 12" column counts survivors that are not all boundary triples (62 against 48 for 181, 54 against 48 for 199, 18 against 16 and 6 against 1 for 68). They die at 36. The text is correct, but a reader may assume the boundary shape already holds at 12. The exponent 413 is conservative; with the same constants and exact square roots it is 414.

## 1. Section 1, $d=68$: correct

**Bookkeeping.** With $\sigma=0$ the three lines of parity $\epsilon$ all have class $\alpha-\epsilon\beta$, so the direction is constant on each parity. The possible assignments are (2,2), (4,4), (2,4), (4,2).

- If the directions differ, $\alpha\pm\beta$ are independent, hence $\alpha,\beta$ are, and $(i,j)\mapsto c+i\alpha-j\beta$ is a bijection onto the plane. There is exactly one zero cell.
- If they coincide, $\alpha-\beta=\pm(\alpha+\beta)$ gives $\alpha=0$ or $\beta=0$, not both.

Directions are numbered $A,\ B,\ A+B,\ A+2B$ in the input script, so direction 2 is $\langle(0,1)\rangle$ and direction 4 is $\langle(1,-1)\rangle$. I confirmed this from actual points: for all $|i|,|j|\le4$ the trace cubic of $iA+jB$ has a rational root exactly when $3\mid i,j$, and otherwise defines the field predicted by the table. [Script](classes_check.gp) · [Output](classes_check.txt)

**All six in direction 2.** An even and an odd line share a cell, lie over the same rank-one field, and have inequivalent positive triples. The paired certificate at 463 applies to any shared mark (D1). No singular disk is admissible at 463: no double collision, and the flex digit rejects triple collisions.

**Mixed assignment, at 373.** I recomputed this without the authors' code.

- The witness has order 129 in $C(\mathbb F_{373})^3$ and modulo diagonal torsion, and 129 is the exponent of $C(\mathbb F_{373})$. The maximal-exponent lemma applies.
- I listed all $3\cdot129$ tuples $j\bar G+\operatorname{diag}(\tau)$, with no reduction by sign or torsion. Trace zero and the sextic condition leave 72 regular tuples, with indices $\pm\{1,4,7,10,11,14,16,19,29,34,37,41\}$ as in the report.
- For each tuple, all six scales and all three arms, I tested the zero class twice: by a root of $t^3-3ut-l$ and by the cube test on $(l+\sqrt{68})/2$ in $\mathbb F_{373}$. **None of the 1,296 tests is positive**, and the two tests never disagree.
- There is no double collision. The only triple collision is $j=0$.
- The logarithm digits are $(150,363,233)$, by $z([129]G)$ and by the chord slope between $[130]G$ and $-G$. They are distinct, have trace zero, and $-V^2/(27\cdot68)$ is not a sixth-power residue, so the triple branch is rejected at every depth.

A rational root of the monic trace cubic is integral at 373 for a regular line and reduces to a root. So no direction-2 line contains a zero mark. In a mixed grid the unique zero cell lies on one of the three direction-2 lines. The contradiction is complete. [Script](mixed_check.gp) · [Output](mixed_check.txt)

**Why 373 works (not in the report, and a useful check).** The flag is the local descent class at 373. That prime splits completely in the direction-2 field, so the class of $B$ dies locally, and it is inert in the direction-4 field, so the class of $A$ survives. The local class of a mark $iA+jB$ is therefore $i$ times a nonzero class. "All flags vanish" says that every mark of every direction-2 line has $i\not\equiv0\pmod3$. The known signed line $(2,1,-1)$ has marks $-A-B,\ -A,\ -A+B$, in agreement. At 463 both fields split, and all flags are 1, also in agreement.

## 2. Section 2, the cell sieve: correct

**Basis and saturation.** The sieve needs only that every cell point is $iA+jB$ with integers $i,j$.

- Section 4 proves that $(A,B)$ is a full basis (item 4). This alone suffices, for any good prime.
- The alternative route in the report also works: if the index $n$ of $\langle A,B\rangle$ is prime to $\#E(\mathbb F_p)$, then multiplication by $n$ is bijective on the reduction of $E_d(\mathbb Q)$ and maps it into $H$, so the reduction equals $H$. The saturation replay at 2, 3, 5, 7, 11, 13 passes, and the program aborts on any prime whose group order has another prime factor.
- The saturation test is right: $(e/q)\bar R\ne O$ with $e$ the exponent rules out $R\in qE(\mathbb Q)$. It also proves independence.

**The list of local reductions is a superset.** Let $p>3$, $p\nmid d$, and take any three rational points $P_a,P_b,P_c$ coming from rational $a,b,c$ with $\lambda(a^3,b^3,c^3)=d$, at any scale and with any signs.

- *No pole.* $c^3=-(y_a+y_b)/8$ is $p$-integral, so $c$ is, and likewise $a,b$. The reduced triple satisfies the same equation over $\mathbb F_p$ and gives the reduced points by the same formulas. The code lists every solution: it runs over $a\le b$, both square roots of $d+4a^3b^3$, and all cube roots $c\ge b$; the equation is symmetric in the three cubes.
- *Exactly two poles.* Impossible: in $y_ay_b+y_ay_c+y_by_c=-16d$ the product of the two polar ordinates has strictly smallest valuation.
- *One pole.* From the two factorisations in D2, $v(x_a)=v(x_b)$, $y_a+y_b\equiv0$ and $(x_b/x_a)^3\equiv1$. So $\bar P_b=-[\zeta]\bar P_a$ with $\zeta^3=1$ in $\mathbb F_p$, including $x\equiv0$. The code lists $(O,S,-[\zeta]S)$ for every nonzero $S\in H$ and every $\zeta$.
- *Three poles.* $(O,O,O)$ is kept, except at primes where the cubic polynomial of the line field has no root modulo $p$. The deletion is valid: formal points are divisible by 3, so all three local classes vanish, the difference class is locally trivial, and its cubic, which defines the line field, has a root in $\mathbb Q_p$. See also O1.
- *Tangent and flex lines, denominators.* They need no separate treatment: the trichotomy is by the number of poles, and the no-pole case forces integral coefficients whatever the scale.

A candidate is accepted if its three cosets occur in the list in some order. Ignoring the order only enlarges the list.

**Quotient and lifting.** A cell with indices $(i,j)$ modulo $m$ reduces into the coset $i\bar A+j\bar B+mH$, and every element of that coset arises. The starting set at 12 is all ordered triples with the three global classes: $i-j\equiv0,1,2$ for 181 and 199, and $i\equiv0,1,2$ inside $i+j\equiv c$ for 68. Every survivor is lifted to all 729 triples at 36 and then all 64 at 72. A physical packet projects to a survivor at each stage, so the final set contains its residue. Negating all points preserves every local list, which justifies treating $c=2$ through $c=1$.

**Independent recomputation.** My program is in Python with numpy and shares nothing with `local.cpp`. It builds the list from the full $(a,b)$ grid without symmetry reduction, and I checked that against a plain enumeration of all $p^3$ triples for every good $p<80$ (177 rows). It uses **every** good prime up to a bound, in increasing order, with no condition on the group order.

| Case | Start | Mod 12 | Mod 36 | Mod 72 | Primes used at 12, 36, 72 |
|---|---:|---:|---:|---:|---|
| 68, $c=0$ | 4,096 | 18 | 144 | 576 | all $\le1000,\ 1000,\ 2500$ |
| 68, $c=1$ | 4,096 | 6 | 1 | 1 | all $\le1000,\ 1000,\ 2500$ |
| 181 | 110,592 | 62 | 432 | 1,728 | all $\le400,\ 4000,\ 5200$ |
| 199 | 110,592 | 54 | 432 | 1,728 | all $\le500,\ 1000,\ 1500$ |

- At 36 and 72 the survivor **sets** equal the formulas of Section 3 in all four cases: $(O,R,-R)$ with $R$ running over the whole class, and the single triple $(-2B,-2A,-A-B)$.
- The intermediate counts equal the certificate prime by prime. The authors' schedule is exactly the list of primes that remove something, plus a few that remove nothing. The one difference: for 181 at 36 my run also removes 16 triples at 2591, between 2251 and 3907; the final set is the same.
- The authors' verifier replays in 9 s on a private copy and reproduces all twelve stored outputs.

[Program](mysieve.py) · [Check against full enumeration](brute_check.py) · [68](my_68.txt) · [181](my_181.txt) · [199](my_199.txt) · [Replay](replay.txt)

**The extra pattern for 68.** The signed line $(-9,-8,1)/3$ has marks $(-32/9,-872/27),(32,184),(-4,32)$. I checked by hand that these are $-2B,-2A,-A-B$ exactly. It is a real rational packet, so it must survive at every modulus, and it does.

## 3. Section 3, from packets to the square: correct

- *Zero axis.* For a packet through $(1,j)$ and $(2,j')$, $j\ne j'$, the residues are opposite. Every ordered pair $j\ne j'$ occurs in one transversal. The graph on the six cells of rows 1 and 2 with these edges is a 6-cycle, hence connected. So row 1 is constantly $R$ and row 2 constantly $-R$. The zero row is $O$ from each packet separately; the size bounds need only that.
- *Nonzero coset of 68.* Each residue is fixed by the cell's class, and classes are constant on rows.
- *Why the boundary triples pass everywhere.* If $R$ is affine modulo $p$, $(O,R,-R)$ is in the one-pole list with $\zeta=1$. If $R$ reduces to $O$, its local class vanishes, so the field of its class has a place of degree one above $p$ and $(O,O,O)$ is kept. The argument works for every rational $R$ of the right class and every good prime, so these triples survive at every modulus. This is the correct explanation of the survivor sets.

## 4. Section 4, heights and bounds: correct

**Normalisation and the uniform estimate.** With $t=x^3/16d$, duplication is $t\mapsto t(t-8)^3/64(t+1)^3$. I rederived both constants.

- For coprime $U,V$ the gcd of $U(U-8V)^3$ and $64V(U+V)^3$ divides $2^63^6$: only 2 and 3 can occur, the 2-part is at most $2^6$ (it needs $U$ even), and $U-8V=(U+V)-9V$ limits the 3-part to $3^6$.
- For $M=\max(|U|,|V|)$ the larger of the two absolute values lies between $(7/8)^3M^4$ and $729M^4$. I checked both cases $|U|\ge|V|$ and $|V|\ge|U|$. The lower bound is valid and not sharp.
- Hence $|\hat h-h(t)/6|$ is bounded by $\log(2^63^6(8/7)^3)/18=0.6195$ below and $\log(729)/18=0.3662$ above. The stated $0.62$ and $0.37$ are right. Here $\hat h=\tfrac12\lim4^{-n}h(x(2^nP))$, half of PARI's `ellheight`.
- On 224 points per curve the difference $\hat h-h(t)/6$ stays in $[-0.51,0.33]$.

**Minimal height.** $\hat h\le L$ forces $H(t)\le2^m$ with $m=8,14,30$. My own enumeration over the same box finds 4, 1, 1 abscissae, as reported: $-8,-4,8,16$ for 68, $12$ for 181, $249/4$ for 199. Their heights exceed $L=0.22,\,0.93,\,2.8$.

**Full basis and second minimum.** PARI gives

| $d$ | $\hat h(A)$ | $\hat h(B)$ | $\langle A,B\rangle$ | $(\hat h(A)+\hat h(B))/4$ |
|---:|---:|---:|---:|---:|
| 68 | 0.22731 | 0.39459 | 0.04533 | 0.15547 |
| 181 | 0.93542 | 2.19065 | −0.42455 | 0.78152 |
| 199 | 2.83214 | 4.32016 | −1.31201 | 1.78807 |

- The rounding argument is right: independent unbiased rounding of the two coordinates has variance at most $1/4$ each and zero covariance, so some lattice point is within squared distance $(a+b)/4<L$ of any given point. The difference is a rational point of height at most $L$, hence $O$.
- The inequalities $a<b<4a$ and $2|h|<a$ hold in all three cases (the tightest is 181, $0.849<0.935$), and the three-case argument for "every point outside $O,\pm A$ has height at least $b$" is correct. The five smallest values of the form confirm it numerically.
- The stated lower bounds $0.39,\,2.18,\,4.31$ for $b$ hold.

**Cell points.** $t=4b_0^3c_0^3/D$ with numerator at most $4Z^{12}$ and $|D|\le3Z^{12}$, so $\hat h\le2\log Z+\log(4)/6+0.37<2\log Z+0.61$.

**Three distinct nonzero points.** I verified the identity $l_{ij}-l_{ij'}=2(M_{ij'}-M_{ij})M_{ij''}$ from the definitions, so the ordinates on one axis are pairwise distinct. The zero-row points are $72Q_i$ with distinct $Q_i\ne O$. At most two of them are $\pm A$, so one has $\hat h(Q_i)\ge b$.

**The numbers.** $\lfloor(72^2b-0.61)/(2\cdot2.303)\rfloor$ gives 438, 2453 and 4850. For the nonzero coset of 68, $x(\pm2B)=-32/9<0$ while physical abscissae are positive, so no $Q_i$ is $O$; the triangle inequality with $\hat h(2B)<1.26^2$ gives 413. The single-line bounds $10^{494},10^{2093},10^{6302},10^{458}$ follow in the same way with $\hat h\le\log H+0.74$. [Heights](heights_check.txt) · [Minimal height](minheight_check.txt) · [Bounds](bounds_recomputed.txt)

## 5. Section 5, the 7-adic analysis: correct, and not an exclusion

**Not used as an exclusion.** Sections 1–4 do not use Section 5. The only link goes the other way: the two branches for 199 use the modulo-2 part of the sieve result.

**Discriminant at every depth.**

- The three logarithms sum to zero and two are conjugate, so they are $(r,-r/2\pm sw)$. The squared Vandermonde is $-4s^2(9r^2/4+s^2)^2$, which gives $\Delta(r,s)$.
- The step that matters is the pairwise difference quotient. For an integral series the quotient of the degree-$n$ term has valuation at least $n-1$; for the logarithm the coefficient costs $v_7(n)$, and $n-1-v_7(n)\ge1$ for $n\ge2$. So each ratio $(t_i-t_j)/(\ell_i-\ell_j)$ is congruent to the same unit, also when two logarithms agree to greater depth. The product of the squared ratios is a sixth power times a principal unit, and $1+7\mathbb Z_7$ consists of sixth powers.
- $9r^2/4+s^2$ cannot vanish modulo 7 for a nonzero digit pair, because $-1$ is not a square. So "three different digits" is exactly $s'\ne0$, and then the test is $\Delta\equiv d\pmod7$.
- For $s'=0$: $v(\Delta)=6v(r)+2m$ and the leading unit of $\Delta/r^6$ is $6\sigma^2$. With $181\equiv6$ and $199\equiv3$ this gives $3\mid m$ and $\sigma\equiv\pm1$, respectively $\pm2$. Correct.

**Direction lists.** Evaluating $\Delta$ on all eight directions for both digit matrices gives the table: $(2:1),(6:1)$ and deep $(0:1)$ for 181; $(2:1)$ and deep $(4:1)$ for 199. [Output](small_checks.txt) The matrices themselves come from the refereed logarithm routine. As an independent test of both I computed thirteen exact lines through the conjugates of $iA+jB$ for points of my choice, with my own arithmetic in the cubic field. In every case the valuation of the discriminant, its unit and the coefficient valuations $(0,0,2e)$ equal the prediction, including two deep directions with $m=1$. [Script](seven_my.gp) · [Output](seven_my.txt)

**Divisibility by 7 for 199.** The refereed flex condition $j\equiv i\pmod7$ gives direction $(1:1)$ for a pair that is primitive at 7, and $\Delta(1:1)\equiv5\ne3$. So $7\mid i,j$. Since the index of the witness pair is prime to 7, the point lies in $7E(N)$ plus torsion.

**Poles.** In the three-digit case $v(C)\ge2e$ and the scale has valuation $e$, so exactly the mark opposite $C$ is a pole. In the two-digit case $e_2$ of the digits is $-3r'^2/4\ne0$, so $v(C)=2e$ exactly, the scale has valuation $e+m/3$, and all three marks are poles.

**Two branches.** $E_{199}(\mathbb F_7)=\{O,(1,0),(2,0),(4,0)\}$ and $A,B$ reduce to $(1,0),(4,0)$, so a rational point reduces to $O$ exactly when it is even. Row-constancy then gives one branch for all six lines. In the odd branch the two finite marks reduce to the same 2-torsion point, their abscissae differ by the ratio of the two unit coefficients, so the reduced line is $X+Y=0$ up to permutation and the flex is rational. The degree-one reduction $(0,3)$ of the second witness is outside $\{O,(5,\pm1)\}$ and has order 3, which gives $3\mid j$. All correct.

## 6. Strongest statements I consider proved

1. **Lines of direction 2 in class 68.** No rational line with $\lambda(a^3,b^3,c^3)\in68\,\mathbb Q^{\times6}$ whose Fermat point lies in the field of $y^3-y^2+y-3$ has a cell mark of zero class. Signs and scale are unrestricted.
2. **Squares in class 68.** All six lines have direction 4.
3. **Single lines.** Let $a,b,c$ be rational, nonzero and pairwise distinct with $\lambda(a^3,b^3,c^3)\in d\,\mathbb Q^{\times6}$.
   - For $d=181,199$ the three marks are $(O,R,-R)$ modulo $72E_d(\mathbb Q)$ in class order, and the primitive height exceeds $10^{2093}$, respectively $10^{6302}$.
   - For $d=68$ and direction 4 the same holds in the zero coset with $10^{494}$. In the other cosets the marks are $\pm(-2B,-2A,-A-B)$, and every line other than $(-9,-8,1)$ has height above $10^{458}$.
   - Signs are unrestricted. No grid is needed.
4. **Squares.** A positive square of nine distinct cubes with $|d|\le200$ satisfies one of the four alternatives of the opening table, with the stated bounds on $Z$. In the zero-axis cases the scale $v$ is divisible by the primes listed in O3.
5. **7-adic structure.** The statements of Section 5, as necessary conditions.

**Dependencies.**

- *Statement 1:* the field of each direction; rank one and torsion $\mathbb Z/3$ of the Fermat curve over the direction-2 field (certified descents); the maximal-exponent lemma; the Vandermonde digit.
- *Statement 2:* statement 1; the forced shape for 68 ($\sigma=0$, six scalene lines, directions 2 and 4 only); the paired certificate at 463 with the injectivity lemma and the distinct-line theorem.
- *Statement 3:* rank two of $E_d(\mathbb Q)$; the full basis, proved by heights; the class table; the packet identities; the finite computation. For 181 and 199, "scalene implies three distinct classes". For 68, the direction. By O1 the line field is not needed.
- *Statement 4:* statements 2 and 3; the census leaving 68, 181, 199 with all its inputs; the forced zero axis for 181 and 199.
- *Statement 5:* the rank-two pairs over the cubic fields with saturation at 2, 3, 5, 7; the flex conditions at 7; statement 4 for the two branches.

**Conditional hypotheses.** None. No step uses GRH, a parity conjecture, BSD or a numerical rank. The rank bound over $\mathbb Q$ is the unconditional 2-descent bound of `ellrank` (it returns $[2,2]$ for all three curves). The cubic-field ranks rest on class groups certified with `bnfcertify` in the refereed reports. Heights enter the proofs only through integer arithmetic with explicit constants; my PARI heights are a cross-check.

## Beyond the report: must the boundary-only outcome persist?

**Short answer.** There is no reason that forces it, and sieving alone cannot convert it into an exclusion. I expect it to persist at every modulus that is actually tested, if and only if the class contains no rational line at all. Each modulus is then a separate finite computation, and no finite number of them excludes the class.

**1. What persistence would mean.** If the survivors were boundary triples at every modulus, the zero-class mark of every packet would lie in $\bigcap_m mE_d(\mathbb Q)=\{O\}$. The sieve uses neither positivity nor the grid. So persistence implies that no rational line $aX+bY+cZ=0$ with pairwise distinct coefficients has $\lambda(a^3,b^3,c^3)\in d\,\mathbb Q^{\times6}$, for any signs (for 68: no such line of direction 4 in the zero coset). That is a statement about all rational points of the sextic surface $\lambda(a^3,b^3,c^3)=dv^6$. It is stronger than what the square problem needs, and I know of no method that proves such a statement. In the form of O3: persistence says that every good prime divides $v$.

**2. No formal lifting step exists.** The local lists have the same shape in every class. Three facts show that their shape cannot carry an induction.

- In class 96 the same sieve keeps a non-boundary survivor at every modulus, because the line $(1,9,10)/3$ exists (O2). So boundary-only is a property of the class, not of the method.
- In the nonzero cosets of 68 the signed line $(-9,-8,1)/3$ is a permanent survivor, as the report shows.
- The real line $(-3,-2,1)$, $D=432$, has marks $(3P,2P,P)$ with $P=(24,144)$ on $y^2=x^3+6912$. Modulo $3E(\mathbb Q)$ this is $(O,-P,P)$: a boundary triple at modulus 3 whose zero-class mark is not $O$. Two further lines up to height 40, in classes 1188 and 231525, have a zero-class mark in $3E_d(\mathbb Q)$. So "boundary at $m$" does not imply "boundary at $3m$" for any reason visible in the local conditions. [Example](example432.py) · [Search](divisible_marks.txt)

Only at very small primes is a pole forced locally. At 7 the cubes are $0,\pm1$, so $\lambda$ misses the residues of 181 and 199 and $7\mid v$. Below 400 the only primes where $\lambda(a^3,b^3,c^3)$ misses a nonzero residue are 7, 13 and 19, and at 13 and 19 the residues of 68, 181 and 199 are not among the missing ones. At every other prime the conclusion $p\mid v$ comes only from the interplay of many primes. [Check](small_checks.txt)

**3. Why I expect it to persist where it is tested.** The primes that carry information at modulus $m$ are those whose group exponent divides $m$ or nearly does; each kills a wrong candidate with probability about $1-1/p$, and highly divisible $m$ have many of them. This is Poonen's heuristic for the Mordell–Weil sieve. My experiments agree in part: boundary-only at 60 in all three zero-axis cases (for 181 after intersecting with the proved shape modulo 12) and at 216 for 199, and exactly "boundary plus the real line" in class 96. For 199 at modulus 144 the primes up to 3000, and six more up to 7487, still leave 134 other survivors (O4). I do not know whether larger primes remove them. Either way it shows that a new modulus is not automatic: each one needs its own supply of informative primes.

**4. The obstruction to finishing by sieving.**

- The triples $(O,R,-R)$ are the rational points of an elliptic curve of rank two lying in the closure of the packet surface inside $E_d^3$: it is the limit $a,b\to\infty$, $a/b\to1$, $c\to0$ with $ac$ free. A Mordell–Weil sieve proves emptiness when a single modulus has no survivor. Here every modulus has survivors, so no single modulus can decide anything, and "$\equiv O$ modulo $m$" never becomes "$=O$".
- Even in the limit over all moduli, equality of the survivor set with the closure of the rational points is not a theorem. It is Stoll's adelic Mordell–Lang question, proved by Poonen and Voloch over function fields under a non-isotriviality hypothesis and open over number fields; Creutz's recent results over number fields are conditional on it. The surface here also contains the boundary cosets, which the original form of the question excludes.
- Finiteness of the real packets outside the boundary curves does follow from Faltings's theorem on subvarieties of abelian varieties, but ineffectively.

**5. What would finish.** Either of two inputs that are not sieve statements.

- An explicit upper bound for the height of a zero-row cell point, or for $Z$, in a fixed class. Boundary-only at one modulus $m$ with $m^2\,\hat h(B)$ above that bound would then exclude the class. This is how the rank-one classes fell: there the cyclic-packet cap supplied the bound. Nothing comparable is known for a packet of rank two.
- Information that separates a real packet near the boundary from the boundary itself at a finite level. The depth relation is of this kind: a pole of depth $e$ at the zero mark forces the sum of the other two marks, after the cube-root action, to depth $3e$. The report's proposed next step for 199 at 7 goes in this direction. I cannot say whether it closes.

Sources for the heuristic and for the status of the sieve conjectures: [Poonen, Heuristics for the Brauer–Manin obstruction for curves](https://math.mit.edu/~poonen/papers/heuristic.pdf) · [Stoll, Finite descent obstructions and rational points on curves](https://arxiv.org/abs/math/0606465) · [Poonen–Voloch, The Brauer–Manin obstruction for subvarieties of abelian varieties over function fields](https://arxiv.org/abs/math/0612263) · [Creutz, Adelic Mordell–Lang and the Brauer–Manin obstruction](https://arxiv.org/abs/2510.25931)

## Reproduction of my checks

From this folder, with `GP` set to the PARI/GP executable. One core. The three sieve runs take about 35 s (199), 4 min (68) and 16 min (181); everything else is under a minute, except the experiments at 144 and 216 (about 4 min each).

```sh
nice -n 19 python3 -B brute_check.py
nice -n 19 python3 -B mysieve.py 199 0 --bound 500,1000,1500
(nice -n 19 python3 -B mysieve.py 68 0 --bound 1000,1000,2500; nice -n 19 python3 -B mysieve.py 68 1 --bound 1000,1000,2500)
nice -n 19 python3 -B mysieve.py 181 0 --bound 400,4000,5200
nice -n 19 python3 -B experiments.py noinert && nice -n 19 python3 -B exp_181_noinert.py
nice -n 19 "$GP" -fq classes_check.gp < /dev/null
nice -n 19 "$GP" -fq mixed_check.gp < /dev/null
nice -n 19 "$GP" -fq heights_check.gp < /dev/null
nice -n 19 "$GP" -fq minheight_check.gp < /dev/null
nice -n 19 "$GP" -fq ../zerorow2-review/points.gp seven_my.gp < /dev/null
nice -n 19 "$GP" -fq control_basis.gp < /dev/null && nice -n 19 python3 -B control_lines2.py
nice -n 19 "$GP" -fq scale_primes.gp < /dev/null
nice -n 19 python3 -B experiments.py m60 199 500 1500
nice -n 19 python3 -B experiments.py m60 68 1000 2000
nice -n 19 python3 -B experiments.py m60 181 400 2000 && nice -n 19 python3 -B exp_m60_analyse.py 181 400 2000
nice -n 19 python3 -B experiments.py m144 199 3000
nice -n 19 python3 -B experiments.py m216 199 3000
nice -n 19 python3 -B exp_m144b.py && nice -n 19 python3 -B exp_m144_analyse.py
nice -n 19 "$GP" -fq divisible_marks.gp < /dev/null && python3 -B example432.py && python3 -B small_checks.py
```
