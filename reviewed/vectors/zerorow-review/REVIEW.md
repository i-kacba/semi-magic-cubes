# Referee report: "The common cubic Fermat field and the sextic discriminant" (vectors/zerorow/REPORT.md)

## Verdict

**The report is correct. I found no wrong step and no gap in anything it uses for an exclusion.** All 22 exclusions among the 33 forced-zero-axis classes hold, all four directions of $d=117$ are excluded, and for $d=68$ only directions 2 and 4 survive. The surviving list for $|d|\le200$ is the stated one: $-182,-157,-109,-107,-23,33,68,96,173,181,182,199$.

Every load-bearing computation was redone with code I wrote myself, and every result agrees:

- all 41 field polynomials, from PARI's own generators of $E_d(\mathbb Q)$;
- the rank upper bound over all 41 cubic fields, by my own 2-descent on the *other* isogenous model and by Denis Simon's script;
- all 239 prime rows of the sieve tables (the orders $g$, the sets of possible $h$, the flex flag), by enumerating every line of $\mathbb P^2(\mathbb F_p)$ and with a different $p$-adic logarithm;
- the 18 relative-index contradictions and the $d=-31$ residue argument.

No step is conditional on GRH (details in the last section). My remarks are optional; none needs a repair before the result is used.

| Item | Verdict |
|---|---|
| 1. Section 1: six scalene lines, fixed field $N$, construction from the descent representative, torsion, directions for 68 and 117 | Correct. All 35 classes recomputed from scratch. |
| 2. Section 2: 3-isogeny descent and 2-descent over $N$, local images, index formula, real places | Correct. Rank bounds recomputed independently for all 41 fields, including the nine rank-zero ones. |
| 3. Section 3: relative index, cyclicity test, sextic condition, completeness of the enumeration, triple collisions, precision, valuation rules, maximal exponent | Correct. All 16 class exclusions and the three directions of 117 verified in full. |
| 4. Section 4 unused; Section 6 examples and genus computations | Correct. Section 4 enters no exclusion. |
| 5. Final list of 12 and its logic | Correct, with the dependencies listed at the end. |

## Findings, most severe first

There is no defect and no gap. What follows are doubts and optional remarks.

**D1 (doubt, common-mode software).** All three 2-descents (the authors', mine, Simon's) build on PARI's `bnfinit` for the same degree-9 fields $N(\sqrt[3]2)$. The authors' and mine certify it with `bnfcertify`. A fault inside PARI's class-group code would affect all three. Six of the nine rank-zero fields are also covered by the authors' 3-isogeny descent (degree-6 fields); the three that rest on 2-descent alone are $d=-156,-87$ and direction 1 of $d=68$. I consider this standard and acceptable.

**D2 (doubt, scope).** I did not re-referee the upstream reports. I checked the specific inputs this report takes from them: the one-discriminant identity for the six transversals, the field of every direction, the torsion over every field, and that a line's class lies in the descent image. The count "35 classes" and the forced-shape theorem are taken as refereed.

**O1 (optional, labelling).** The header says PROVEN / CHECKED for "12 classes remain". That sentence inherits whatever the 35-class input depends on (the packet theorem and the height cap, both refereed). A statement that needs neither is available and is stronger at the level of lines; see "Strongest statement" below. It would be worth stating it separately.

**O2 (optional, clarity).** The `abc` column of [witnesses.txt](../zerorow/witnesses.txt) lists a rational line whose discriminant has the same *square* class as $d$, not the same sextic class. For $d=-31$ the line $(10,63,64)$ has $D=-31\cdot3^6\cdot197^2$, sextic class $-1\,203\,079$; for $d=-188$ the line $(9,27,28)$ has $D=-188\cdot541^2$. A reader could take these for physical lines in an excluded class. Only $(2,3,4)$, $(3,11,12)$, $(1,9,10)$ are lines in their own class. A one-line note in the file or in §2 would prevent the misreading.

**O3 (optional, strengthening).** No test uses positivity of $a,b,c$. The exclusions therefore hold for signed lines as well, which the report does not say. My search confirms it at small height (item 5 below).

**O4 (optional, unused constraint).** The three conjugates of a line point sum to $O$, so $n\cdot\mathrm{Tr}(H)=0$. When $\mathrm{Tr}(H)\ne0$ this forces $3\mid n$. The sieve uses the trace only inside the maximal-exponent routine. It could sharpen an open class; it is not needed for any exclusion.

**O5 (optional, reproduction).** `verify.py` writes a temporary `.gp` file into the report folder, and `shared.py` needs `../packet/controls.py`. A read-only replay therefore needs a copy of the folder with its siblings. On such a copy the full verifier passes in 78 s and reproduces [certificates.csv](../zerorow/certificates.csv) byte for byte.

## 1. Section 1: correct

**Shape and scaleneness.** With $a_E=1$ the cell classes span a line, so by the shapes report the grid has a full zero axis, $\sigma=0$, exactly one nonzero slope, and all six transversals are scalene with classes $\pm$ one generator. I checked the polynomial identity behind "one discriminant": for an additive grid, $\lambda$ of the three off-transversal pair products equals $\operatorname{disc}_T\bigl(\prod(T-Q_j)-\prod(T-P_i)\bigr)$ for all six transversals. [Check](onedisc_check.gp) · [Output](onedisc_check.txt)

**Construction of $N$.** For $\xi^3=a+b\sqrt k$, $\xi\bar\xi=n$, the trace $T=\xi+\bar\xi$ satisfies $T^3-3nT-2a=0$. The discriminant is $-27$ times a square times $d$, so the resolvent is $\mathbb Q(\sqrt{-3d})$. The splitting field $L$ is the unique cubic subextension over $\mathbb Q(\sqrt{-3d})$ of the cyclic sextic $B(\sqrt[3]\mu)$, $B=\mathbb Q(\sqrt d,\omega)$. That field depends only on the class of $\mu$ up to cubes and inversion, and restriction of cube classes from $\mathbb Q(\sqrt d)$ to $B$ is injective. Scaling by $v$ multiplies the Kummer element $y+4\sqrt D$ by $v^3$. The argument is complete.

**Recomputation of the directions.** For all 35 classes I took generators from PARI's `ellrank` on $E_{16d}$ and on $E_{-432d}$, with no use of the authors' point tables, and tested cubes with `nfroots` over the quadratic field (not with the trace cubic). Results:

- in every class the independent classes found on the two sides add up to the rank, so $a_E,a_F$ are exact: $a_E=1$ in 33 classes, $(a_E,a_F)=(2,0)$ for 68 and 117, $(1,2)$ for $-107$;
- the set of cubic fields equals the set in certificates.csv for all 35 classes, 41 fields in total, including the four fields each for 68 and 117.

[Script](fields_check.gp) · [Output](fields_check.txt)

**Torsion.** The written proof is right: prime-to-$p$ torsion injects at 2 and 5 even at ramified places, the orders $3,9$ and $6,126$ leave a divisor of 18, 2-torsion needs $\mathbb Q(\sqrt[3]2)$, and order 9 would make $N$ normal. PARI's `elltors` over each of the 41 fields returns $\mathbb Z/3$. Each field is non-normal and its discriminant is $-3d$ times a square, so the resolvent is never $\mathbb Q(\omega)$. [Script](tors_check.gp) · [Output](tors_check.txt)

**Directions for 68 and 117.** The image is a plane over $\mathbb F_3$ with four directions.

- Five scalene transversals need all four directions.
- Six scalene with $\sigma\ne0$ need the three directions other than $\langle\sigma\rangle$ in each parity.
- For 68 two directions have rank zero, so both cases are impossible. What remains is $\sigma=0$ with six scalene lines in directions 2 and 4 (one of them, or both). A zero axis is then optional, as the report says.
- For 117 every direction is excluded, so no grid exists.

Both conclusions follow from the lines table as stated.

## 2. Section 2: correct

**Set-up.** I checked each ingredient by hand.

- *Index formula.* For $\phi:C_+\to C$ the kernel is rational, the dual kernel $(0,\pm12\sqrt{-3})$ is not rational over $N$, so the two image dimensions sum to $\operatorname{rank}+1$.
- *Valuations.* $y(y+1)=x^3$ makes $v(y)\equiv0\bmod3$ at every prime, including above 3. On $C$, $z\bar z=x^3$ and $z-\bar z=3\sqrt{-3}$ give the same away from 3. The code imposes exactly these conditions (all of $S$ for plus, $S$ minus the primes above 3 for minus).
- *Global representatives.* $S$ contains the primes below the norms of the class group generators, so the $S$-class group is trivial and every candidate is an $S$-unit times an $l$-th power. The minus projection $u\mapsto u/\bar u$ is onto the minus part since $S$ is stable under conjugation.
- *Local sizes.* From the six-term sequence, $\#(A/\hat\phi B)\cdot\#(B/\phi A)=3^{[N_v:\mathbb Q_3]}\cdot\#A[\phi](N_v)\cdot\#B[\hat\phi](N_v)$, which is $3^{[N_v:\mathbb Q_3]+1+\mathbf 1_{\omega\in N_v}}$. For the 2-descent, $\#E(N_v)/2E(N_v)=2^{g_v-1}\cdot2^{[N_v:\mathbb Q_2]}$ at $v\mid2$ and $2^{g_v-1}$ at $v\mid3$.
- *Sampling.* Every sampled class comes from an actual local point, so each sampled subgroup lies inside the true image. The loop stops only when the product of the two sizes (or the single size) equals the theoretical order. Equality then forces each sampled subgroup to be the full image. A missed generator would make the program stop with an error, never produce a smaller bound.
- *Real places.* $X^3+16$ has one real root at each real place of $N$, $E(\mathbb R)$ is connected, and the image is trivial. Positivity at all real places of $N(\sqrt[3]2)$ is the right condition. The 3-descent needs none.
- *Certification.* Both scripts call `bnfcertify` at flag 0 on every `bnf` they use.

**Replay.** The authors' verifier reproduces descent.txt, two.txt and the CSV exactly.

**Independent rank bounds.** I wrote a separate 2-descent on $C:Y^2=X^3-432$ itself (the authors use $Y^2=X^3+16$). It reads squareclasses from `ideallog` in $(\mathcal O/\mathfrak q^{2e+1})^\times$ instead of `nfislocalpower`, replaces the norm condition by quadratic characters at about 130 good primes, and solves one linear system over $\mathbb F_2$. The class groups are certified. Where a witness exists I also checked that its image passes every local test, which guards my own local images.

| Field class | Authors, 3-descent | Authors, 2-descent | Mine, 2-descent on $C$ | Simon, 2-Selmer rank on $C$ and $C_+$ |
|---|---:|---:|---:|---:|
| $-156$ | 2 | 0 | 0 | 0, 0 |
| $-87$ | 2 | 0 | 0 | 0, 0 |
| 68, direction 1 | 2 | 0 | 0 | 0, 0 |
| 68, direction 3 | 0 | 0 | 0 | 0, 0 |
| 82 | 0 | 0 | 0 | 0, 0 |
| 109 | 0 | 0 | 0 | 0, 0 |
| 117, direction 3 | 0 | 0 | 0 | 0, 0 |
| 148 | 0 | 0 | 0 | 0, 0 |
| 172 | 0 | 0 | 0 | 0, 0 |

For the other 32 fields my bound and Simon's Selmer rank equal the authors' `rank_upper_2` in every row: 1 everywhere except 2 for direction 4 of 68 and for 181, 199. All 27 witnesses pass my local tests. Simon's script does not certify its class groups, so it is a cross-check only. Your root numbers ($+1$ on the rank-zero fields) are consistent with all of this. [My descent](my2descent.gp) · [Output](my2descent.txt) · [Simon run](simon_check.gp) · [Output](simon_check.txt)

## 3. Section 3: correct

**Theory, checked by hand.**

- *Relative index.* With $C(N)_{\rm tors}=T$ rational, the reductions of $P=nH+T_P$ and $G=mH+T_G$ lie in the cyclic group generated by $\bar H$ in $\prod_w C(k_w)/\operatorname{diag}(T)$.
- *Cyclicity test.* The stated criterion is right and needs the subgroups of order $\gcd(h,g)$. Agreement of the subgroups of prime order alone would not suffice (take $(1,0)$ and $(1,1)$ in $\mathbb Z/\ell^2\times\mathbb Z/\ell$). The code implements the correct form.
- *Sextic condition.* Removing the $p$-content $p^e$ changes $D$ by $p^{6e}$. If the reduced $D$ is a unit then $v/p^e$ is a unit and $D_{\rm red}/d$ is a sixth power. $D_{\rm red}=0$ exactly when the reduced line meets the reduced curve with multiplicity.
- *Completeness.* The reduced intersection divisor is the reduction of the three conjugates.
  - Inert: it is a Frobenius orbit, so either three distinct conjugate points (irreducible cubic) or one rational point three times, which is a flex. A reduced line through a rational point, including one meeting $Z=0$, cannot occur except in that triple case.
  - Split: any ordered triple of $C(\mathbb F_p)$ with sum zero.
  - Mixed: $(R,Q,Q^p)$ with $R\in C(\mathbb F_p)$, and a double collision can only be $(-2Q,Q,Q)$ with $Q$ rational.
  - Coordinate permutations act as $\pm1$ plus translation by $T$, so they preserve orders modulo $T$ and the cyclic test; the normalisation $(1,b,c)$, $b\le c$, loses nothing.
  - The flex $O$ (the point at infinity of the short model) is in the point lists.
- *Triple collision.* Monomial automorphisms over $\mathbb Q_p$ move the flex to $O$ and leave $D$ unchanged. Then $\log\alpha(P)=us\log G$ with $u\in\mu_6(\mathbb Q_p)$, $t=6z+O(z^2)$, the intersection polynomial $1+t^3-(B+Ct)^3$ has discriminant $-27D$ and leading coefficient $\equiv1$. With distinct leading digits this gives $v_p(D)=6e$ and unit part $\delta=-\prod(c_i-c_j)^2/27$ up to sixth powers. The trace-zero statement holds because $C(\mathbb Q)$ is torsion. A deeper component counts as digit zero; equal digits or an undetermined digit keep the flex branch.
- *Precision.* All chord steps before the last have unit denominators; the last step yields the leading digit of $z$ as the reciprocal slope. Depth beyond $p^7$ raises an error (inert) or keeps the flex branch.
- *Valuation rules.* With $b_\ell$ the exponent of the order of $\bar H$, $g_\ell=\max(0,b_\ell-v_\ell(m))$ and $h_\ell=\max(0,b_\ell-v_\ell(n))$ give the three stated cases.
- *Maximal exponent.* If $g$ equals the exponent of $C(\mathbb F_p)$, then $\bar H$ has order $g$, $m$ is prime to $g$, and $\bar P\equiv j\bar G$ with $j\equiv s\bmod g$. A diagonal torsion shift permutes Fermat coordinates and changes neither $D$ nor the collision type.

**Independent recomputation of the tables.** My code differs from the authors' in three ways.

1. It enumerates every line $(a:b:c)\in\mathbb P^2(\mathbb F_p)$ with no symmetry reduction, computes the intersection points from the line and $D$ from its coefficients, and generates double and triple collisions directly from the points of $C(\mathbb F_p)$.
2. It computes the $p$-adic logarithm from an elliptic divisibility sequence (division polynomials in $(\mathbb Z/p^8)[y]/(g)$) at the single index $\#C(\mathbb F_{p^f})$, common to all embeddings.
3. It tests cyclicity one prime power at a time.

Result: **all 239 rows of inert.txt and other.txt agree** in residue type, $g$, the set of possible $h$, and the flex flag. That covers every decisive prime, including 127, 139, 163, 373 and 463. [My sieve](mysieve.gp) · [Rows](mysieve_rows.txt) · [Comparison](compare_rows.txt)

**The contradictions.** From my own rows, a brute force over all combinations of admissible $h$ confirms that the constraints on $v_\ell(s)$ are contradictory at the stored decisive primes for all 15 classes $-199,-188,-139,-118,-104,-83,-59,-38,-29,29,60,74,83,105,137$ and for directions 1, 2, 4 of 117. That is more than the six you asked for: it is every relative-index certificate. With all computed primes, the classes my rows leave open are exactly $-107,-31,-23,33,96$ and direction 2 of 68, as in indices.txt. [Script](myindices.py) · [Output](myindices.txt)

**$d=-31$.** My own enumeration of $j\bar G$ gives the same residue lists at 211, 2179 and 2341, with $g$ equal to the exponent (15, 126, 126). Their intersection modulo 42 is the displayed 16-element set; each element is even or divisible by 3, while 19 forces $s$ odd and 211 forces $3\nmid s$. The 16th "relative index" class is confirmed. [Script and output](mymax.txt)

**End-to-end controls on genuine lines.** These test the theory and both implementations together, with no rank hypothesis (the witness is a multiple of the line point).

- Ten rational lines, each with its own class $d'$ and field, witness $G=kP+T$ for $k\in\{2,4,5,7\}$, primes up to 109: in all 116 rows both my code and the authors' `probe`/`other` retain the true order of $\bar P$. [Script](controls_lines.gp) · [Output](controls_lines.txt)
- 2368 rational lines built to reduce to a flex tangent at $p\in\{7,13,19\}$ with $p\nmid d'$ (224 split, 1288 mixed, 856 inert). In every one $v_p(D)=6$, the three digits are distinct, and $\delta/d'$ is a sixth-power residue, by my logarithm and by the authors'. The classes $d'$ fall in all six cosets of sixth powers, so a wrong $\delta$ would pass only one time in six. [Script](controls_flex.gp) · [Output](controls_flex.txt)

## 4. Sections 4 and 6

**Section 4 is not used.** `verify.py` derives every status from descent.txt, two.txt, witnesses.txt, inert.txt, other.txt and maximal.txt. Nothing from the determinant condition enters. Its own controls replay identically.

**Section 6 examples: correct.** Recomputed with my own script:

| $d$ | Line | $D$ | $v$ | Field equals the certified one | Zero cell classes |
|---:|---|---:|---:|---|---|
| $-23$ | $(2,3,4)$ | $-23$ | 1 | yes | $0,1,0$ |
| $-107$ | $(3,11,12)$ | $-6848$ | 2 | yes | $0,0,1$ |
| 96 | $(1,9,10)$ | $69984$ | 3 | yes | $0,1,0$ |

The signed lines $(1,-8,9)$ for $d=33$ at scale 6 and $(2,-1,1)$ for $d=68$ at scale 1 also check. These five lines are consistent with the sieve: each lies in an open class, and the open rows contain the order $h=g$ at every prime. [Script](section6_check.gp) · [Output](section6_check.txt)

**Genus computations: correct.**

- $W^3=B^6+lB^3+u^3$ has six simple branch points (the discriminant is a power of $u$ times a power of $d$) and no branching at infinity, so Riemann–Hurwitz gives genus 4.
- $h^2=a^6-2la^3+d$ is squarefree since $d(l^2-d)=4du^3\ne0$, so genus 2, and $(b,c)\mapsto(\omega b,\omega^2c)$ has it as quotient.
- $(h-a^3+l)(h+a^3-l)=-4u^3$ gives the order-three class at infinity.
- $d=n^2(t^2-4u)$ and the map $\phi$ to $Y^2=X^3-432d$ are polynomial identities; I verified both symbolically.
- The two automorphisms generate $S_3$ with quotient of genus 0, so the isogeny $\operatorname{Jac}(\mathcal C)\sim\operatorname{Jac}(\mathcal H)\times F^2$ also follows from Kani–Rosen.

## 5. Final list and strongest statement

**Logic.** The 35 classes split into 33 with $a_E=1$ and the two with $a_E=2$. Of the 33: six have rank zero over $N$ and sixteen have rank one with a contradictory sieve, which leaves $-182,-157,-109,-107,-23,33,96,173,181,182,199$. Class 117 is excluded in all four directions, 68 survives in two. That is 12 classes, as claimed. The CSV statuses, the ranks and the decisive primes agree with my recomputation in every row.

**Falsification search.** A rational line with pairwise distinct coefficients gives three rational points on $E_{16D}$, and its class is a difference of two of them. So in an excluded class with $a_E=1$ there can be no such line at all, with any signs. I searched all 1 774 630 integer triples $-110\le a<b<c\le110$. Exactly 252 fall in one of the 35 classes: multiples of $(2,3,4)$, $(3,11,12)$, $(1,9,10)$, and signed lines for 33 and 68. None lies in an excluded class, none in class 117, and all 134 lines for 68 have the field of direction 2 or 4. [Script](linesearch.gp) · [Output](linesearch.txt)

**Strongest statement I consider proved.**

1. *At the level of lines, independent of the packet theorem and of any height bound.* Let $d$ be one of the 22 excluded forced-axis classes or 117. Then no line $aX+bY+cZ=0$ with rational, pairwise distinct $a,b,c$ has $\lambda(a^3,b^3,c^3)\in d\,\mathbb Q^{\times6}$. For $d=68$ every such line has its Fermat point in the field of $y^3-y^2+y-3$ or of $y^3-6y-10$. Signs are unrestricted.
2. *For grids.* A positive $3\times3$ additive grid of nine distinct cubes with $D=dv^6$, $|d|\le200$, has $d$ in the list of 12, at every scale $v$. For the eleven classes other than 68 it has a full zero axis and six scalene lines over the fixed field $N_d$, with $\operatorname{rank}C(N_d)=1$ certified for $-107,-23,33,96$, at most 1 for $-182,-157,-109,173,182$, and in $[1,2]$ for 181, 199. For 68 it has $\sigma=0$ and six scalene lines in directions 2 and 4.

**Dependencies.**

- *Statement 1* uses: the field identification and scalene criterion of the lines report §1; exactness of $a_E,a_F$ (explicit points plus the rank upper bound from `ellrank`); torsion over $N$; the two descents; the sieve.
- *Statement 2* uses in addition: the forced-shape theorem (shapes, zeroaxis), "at least five scalene transversals", and the list of 35 classes from the packet theorem with its two reviews, including the single-packet height cap.
- *PARI/GP 2.17.4 functions assumed correct:* `bnfinit` with `bnfcertify` (fields of degree 6 and 9), `bnfunits`, `bnfisunit`, `nfislocalpower`, `idealprimedec`, `nfeltval`, the `rnf` norm and embedding functions, `polredabs`, `nfroots`, finite-field elliptic arithmetic (`ellorder`, `ellgroup`, `elladd`), `ellrank` over $\mathbb Q$, and exact arithmetic in $\mathbb Q[y]/(g)$ truncated modulo $p^7$.

**GRH.** No step is conditional on GRH.

- Every class group and unit group behind an upper bound is certified with `bnfcertify` at flag 0, which the PARI manual describes as removing the GRH assumption of `bnfinit`.
- For `ellrank` the manual states that the 2-Selmer rank, the 2-torsion rank and the rank of the relevant part of Sha are computed unconditionally, so its upper bound is unconditional. I rely on the manual here; I did not audit the source.
- The sieve uses only finite-field and $p$-adic arithmetic.
- The one uncertified computation is my run of Simon's script, which is a cross-check and carries no claim.

## Reproduction of my checks

From this folder, with `GP` set to the PARI/GP executable. The optional Simon cross-check uses `SIMON` set to an installed copy of Simon’s descent script. Total time is about eight minutes on one core (the line controls take half of it).

```sh
Z=../zerorow
nice -n 19 "$GP" -fq fields_check.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp tors_check.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp my2descent.gp my2descent_run.gp < /dev/null
nice -n 19 "$GP" -fq "$SIMON" $Z/input.gp simon_check.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp mysieve.gp mysieve_run.gp < /dev/null > mysieve_rows.txt
nice -n 19 python3 -B compare_rows.py && nice -n 19 python3 -B myindices.py
nice -n 19 "$GP" -fq $Z/input.gp mysieve.gp mymax.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp $Z/inert.gp $Z/log.gp $Z/other.gp mysieve.gp controls_lines.gp < /dev/null
nice -n 19 "$GP" -fq $Z/inert.gp $Z/log.gp mysieve.gp controls_flex.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp section6_check.gp < /dev/null
nice -n 19 "$GP" -fq onedisc_check.gp < /dev/null
nice -n 19 "$GP" -fq linesearch.gp < /dev/null
```
