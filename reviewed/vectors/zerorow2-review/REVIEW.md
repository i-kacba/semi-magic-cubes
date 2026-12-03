# Referee report: "Nine further exclusions for the semi-magic square of cubes" (vectors/zerorow2/REPORT.md)

## Verdict

**The report is correct. I found no wrong step and no gap in anything it uses for an exclusion.** The nine classes $-182,-157,-109,-107,-23,33,96,173,182$ are excluded at every scale, and the open list for $|d|\le200$ is $68, 181, 199$.

The new two-line sieve of Section 2 is sound. I rederived its analytic and algebraic steps by hand, recomputed every paired certificate with code that shares nothing with the authors' (no logarithm digits, no derivative formula), and tried to break the injectivity lemma numerically on the certificate fields and on the 400 control grids. Nothing failed.

Recomputed with my own code, all in agreement with the report:

- all sixteen catalogue points (curve equation, non-torsion, field);
- all seven one-line rows and their four contradictions;
- all eleven paired rows (not only three of five): residue lists, raw and surviving counts, survivors;
- rank one for the three genus-two Jacobians (own 2-Selmer bound), the logarithm digits at 5, the residue disks at 5 and 37;
- independence and saturation of the three rank-two pairs, and the residue tables at 7 and 19.

No step is conditional on GRH, a parity conjecture, BSD or a numerical non-vanishing (details in item 6). My remarks are doubts about scope and optional comments; none needs a repair before the result is used.

| Item | Verdict |
|---|---|
| 1. Section 1: sixteen points, rank exactly one for the five formerly open fields | Correct. |
| 2. One-line exclusions for $-157,-109,173,182$ | Correct. Rows and contradictions recomputed. |
| 3. Section 2: two-line sieve, parts (a) to (e); exclusions of $-182,-107,-23,33,96$ | Correct. All paired rows recomputed; falsification attempts found nothing. |
| 4. Section 3: 2-descent and Chabauty on the three genus-two curves | Correct. Not used for any class exclusion. |
| 5. Section 4: rank-two pairs, triple flex at 7 | Correct. Not used as exclusions. |
| 6. Final list $68,181,199$ and its dependencies | Correct. No GRH, parity, BSD or uncertified class group. |

## Findings, most severe first

There is no defect and no gap. What follows are doubts and optional remarks.

**D1 (doubt, where the weight sits).** In four of the five two-line exclusions ($-107,-23,33,96$) every coincidence of marks at the decisive prime is between two lines that are images of each other under a Fermat automorphism: raw count equals discarded count (216 of 216, 4050 of 4050). The exclusion therefore rests entirely on the injectivity step (c) and the return step (d), not on a finite incompatibility. I regard both as proved (item 3), and the numerical tests agree to the predicted valuation in every case, but a reader should know that this is the single load-bearing argument.

**D2 (doubt, scope).** I did not re-referee the inputs: the forced zero axis and the common field $N_d$ for the eleven classes, the distinct-line theorem of zerorow §6, the rank upper bounds, and the census of 35 classes. I relied on zerorow and its review for these.

**D3 (doubt, common-mode software).** My checks and the authors' both run on PARI/GP 2.17.4. The functions that matter are finite-field elliptic arithmetic, `polrootspadic`, $p$-adic field arithmetic, `bnfinit` with `bnfcertify`, `bnfunits`, `nfhilbert`, `ideallog`.

**O1 (optional, the zero-mark filter is inactive).** At every decisive paired prime the root condition on the trace cubic removes nothing: each admissible line contributes all 18 normalised marks (three arms, six scales). Over $\mathbb F_p$, a line with three rational intersection points has either all three arms rooted or none, and every admissible line of the witness group has all three. So the certificates prove more than stated: two inequivalent lines over the same rank-one field $N_d$ cannot share *any* cell mark, zero class or not. The report could say this; it does not weaken anything. [Counts](mypair_all.txt) · [Brute force over all lines](rootfilter.txt)

**O2 (optional, a shorter return step).** Once the transformed tuples are equal, $\zeta n_2=n_1$ with $n_1,n_2$ nonzero integers and $\zeta\in\mu_6(\mathbb Q_p)$, so $\zeta=\pm1$ at once. The translation is then $\sigma_1(P_1\mp P_2)$, a torsion point of $C(N)$, hence rational. This gives $P_1=\pm P_2+T$ without the conjugation argument. The report's argument is also correct.

**O3 (optional, unequal depths are not exercised by the certificates).** At all ten paired primes the three embeddings of $[N]G$ have depth exactly 1, so the branch "a deeper component contributes digit zero" never runs in a decisive row. The theory covers it (item 3c) and I tested it on 34 control lines with unequal depths. [Depths](depths.txt) · [Control lines](controls_diag.txt)

**O4 (optional, wording).** "For $p>3$" in the injectivity paragraph can be "for $p>2$". Harmless.

**O5 (optional, Section 4 has a one-line reason).** Every line over $\mathbb F_7$ has $D\in\{0,1,4,5\}$, because cubes are $0,\pm1$. So $d\equiv2,3,6\pmod 7$ forces $7\mid v$ for every line of the class, whatever the rank. The enumeration at 7 is needed only for the index congruences. The same holds for $-109\equiv3$, which is now excluded anyway.

**O6 (reproduction).** The archived verifier also replayed a seed-based shared-cell control. The publication replay uses the saved point coordinates and the bundled Fermat line controls. [Archived replay](replay.txt)

## 1. Section 1, the points: correct

**All sixteen points.** For each row of [points.csv](../zerorow2/points.csv) I checked, with plain arithmetic in $\mathbb Q[y]/(g)$:

- the polynomial is irreducible, equals `polredabs` of the refereed input cubic, and defines an isomorphic field;
- $y_P^2+y_P=x_P^3-7$ holds exactly;
- $[3]P\ne O$ and $[18]P\ne O$ exactly;
- as a second test of non-torsion, the reduction orders at four completely split primes are not all equal and exceed 18 (a torsion point of order $n$ has reduction order $n$ at every good prime not dividing $n$).

All sixteen pass. The canonical heights of the five new single witnesses are about 65.2, 97.7, 77.4, 5.5, 8.3 for $-182,-157,-109,173,182$. [Script](points_check.gp) · [Output](points_check.txt)

**Rank exactly one.** For $-182,-157,-109,173,182$ the refereed table has `rank_upper_3 = rank_upper_2 = 1`. These are the certified bounds (every `bnf` passed `bnfcertify`), and the previous referee recomputed them with an independent 2-descent. `verify.py` asserts that the rank it uses is the minimum of the two certified bounds. With torsion $\mathbb Z/3$ (refereed) and an exact non-torsion point, the rank is exactly one. The logic is complete.

**Search narrative.** The cover search, the CM search and the quadratic-twist construction are search devices. I checked the identities $V^2=U^3+16$ and $v\bar v=n,\ v+\bar v=\theta$ by hand; nothing else there carries a claim.

## 2. One-line exclusions: correct

I recomputed the seven rows with the previous referee's independently written sieve (all lines of $\mathbb P^2(\mathbb F_p)$, logarithm by an elliptic divisibility sequence), fed with the new witnesses. Every row agrees with [certificate-one.txt](../zerorow2/certificate-one.txt) in splitting type, order $g$, set of possible $h$ and flex flag.

| $d$ | $p$ | Type | $g$ | Possible $h$ | Flex allowed |
|---:|---:|---|---:|---|---|
| $-157$ | 13 | inert | 42 | none (no admissible separable line) | no |
| $-109$ | 67 | split | 21 | none (147 admissible lines, none compatible) | no |
| 173 | 43 | inert | 741 | 1, 247 | yes |
| 173 | 67 | inert | 21 | 19, 266 | no |
| 182 | 19 | inert | 21 | 1, 14 | yes |
| 182 | 31 | mixed | 84 | 2, 14, 28 | no |
| 182 | 61 | inert | 60 | 1, 20 | yes |

The contradictions, by my own brute force over all choices of $h$:

- $-157$ and $-109$: the set of possible orders is empty.
- 173: prime 67 forces $v_{19}(s)\le-1$, prime 43 forces $v_{19}(s)\ge0$.
- 182: primes 31 and 61 force $v_2(s)=0$ and $h=28$ at 31, so $v_7(s)=0$; prime 19 with $v_2(s)=0$ forces $h=1$, so $v_7(s)\ge1$.

For 173 and 182 every listed prime is needed. [Rows](oneline_check.txt) · [Contradictions](oneline_orders.txt)

## 3. Section 2, the two-line sieve: correct

### (a) Maximal exponent and the residue of the relative index

Let $Q=C(\mathbb F_p)^3/\operatorname{diag}(T)$ and let $e$ be the order of $\bar G$ in $Q$. The exponent of $Q$ divides that of $C(\mathbb F_p)$. If $e$ equals that exponent, then $\bar H$ has order dividing $e$ and $m\bar H=\bar G$ has order $e$, so $\bar H$ has order $e$ and $\gcd(m,e)=1$. Hence $\bar P=j\bar G$ in $Q$ with $j\equiv n m^{-1}\pmod e$, and $s=n/m$ is integral at every prime dividing $e$. For $-182$ the same rational $s$ is read at two primes, so its residue modulo $\gcd(39,273)=39$ is common. My code checks $e=$ exponent at every row.

### (b) Completeness of the enumeration

- *Tuples.* The true reduction is $\pm j\bar G+\operatorname{diag}(\tau)$. The trace condition does not depend on $\tau$. A shift by $\tau$ is the cyclic permutation of Fermat coordinates and negation swaps two of them, so the set of keys and the orbit class of a marked tuple are unchanged. Enumerating $j\le e/2$ with $\tau=0$ is enough. My code enumerates all $3e$ tuples and gets the same survivors.
- *Scale.* For a regular reduction $D$ of the $p$-primitive line is a unit, so $v$ is a unit and $k=1/v$ is one of the six sixth roots of $d/D$. Content plays no role: the normalisation $D=d$ is intrinsic. All six roots are listed, which also covers the sign of $l$.
- *Root filter.* A rational root of the monic trace cubic is $p$-integral and reduces to a root. See O1: the filter is inactive here.
- *Double collisions.* A tangent at a non-flex has three nonzero coefficients and $D\equiv0$, so $v_p(J)<0$ on all arms, while a regular line has $v_p(J)\ge0$. A double line can therefore pair only with a double or triple line; the code keeps those pairs.
- *Triple collisions.* Handled by the refereed discriminant digit; the code keeps an allowed triple against every single survivor.

### (c) Injectivity: the analytic claim holds

Let $x$ be a tuple in a regular disk and $f(t)=J_a(x\oplus\exp(tc))-J_a(x)$, $t\in p\mathbb Z_p$.

- $J_a=C_jC_k/D$ with $L=F_1\times F_2$ built from $p$-primitive coordinate vectors. The reduced points are distinct, so $L\not\equiv0$, and $D(L)$ is a unit on the whole disk. $J_a$ is an integral analytic function there.
- The invariant vector field $\partial_c=\sum c_i\partial_i$ is integral on the smooth model, so $f^{(k)}(0)=(\partial_c^kJ_a)(x)\in\mathbb Z_p$, and $f(t)=\sum_{k\ge1}f^{(k)}(0)\,t^k/k!$ converges on $p\mathbb Z_p$.
- $v_p(t^k/k!)\ge k\,v_p(t)-(k-1)/(p-1)>v_p(t)$ for $k\ge2$, $v_p(t)\ge1$, $p\ge3$. If $\partial_cJ_a$ is a unit, then $v_p(f(t))=v_p(t)$ and $f$ has no zero other than $t=0$.
- $\partial_cJ_a$ modulo $p$ depends only on the reduced tuple and on $c$ modulo $p$. That is why one digit suffices.
- *Common power of $p$.* Two points of $C(N)$ in one disk differ by a point of the formal group with logarithm $\lambda\cdot\log G$, one scalar $\lambda\in\mathbb Q_p$ for all three embeddings. Dividing $\log G$ by a single power of $p$ keeps the direction; normalising each component separately would change it. The code uses the common minimum.
- *Unequal depths.* Then some $c_i\equiv0$. Nothing changes: $\lambda c\in(p\mathbb Z_p)^3$ and $c$ has a unit entry, so $\lambda\in p\mathbb Z_p$, and the expansion above is the same. By trace zero at most one $c_i$ vanishes.
- *Derivative formula.* With $\omega=dX/2Y$ the dual field is $(\dot X,\dot Y)=(2Y,3X^2)$, giving $F'=c_i(-3X^2,3X^2,-12Y)$. At $O$, $z=-X/Y$ and $\omega=dz(1+\dots)$ give $F=(1,-1,0)$, $F'=(0,0,-6c_i)$. Both charts use the same differential as the logarithm routine. I checked $(36-Y)^3+(36+Y)^3+(-6X)^3=0$.

### (d) From equal $J$ to equal points

A Fermat automorphism $\alpha$ (permutation and cube-root phases, defined over $\mathbb Q_p$ since $p\equiv1\bmod3$) is $Q\mapsto[\zeta]Q+\tau_0$ with $\zeta\in\mu_6(\mathbb Z_p)$ and $\tau_0$ a flex. Applied to all three components it multiplies every logarithm by the same $\zeta$. So $\log\alpha(\sigma_iP_2)-\log\sigma_iP_1=(\zeta n_2-n_1)\log\sigma_iH$: one scalar times $c$. If $\alpha$ carries the reduced marked tuple of $P_2$ to that of $P_1$, then $\alpha(P_2)=P_1\oplus\exp(\lambda c)$, $\lambda\in p\mathbb Z_p$, and $J_{a_1}(\alpha P_2)=J_{a_2}(P_2)=u^3/d=J_{a_1}(P_1)$ because $\alpha$ permutes the cubes of the line coefficients. Injectivity gives $\lambda=0$. The report's conjugation argument (or O2) then gives $P_1=\pi(P_2)$ for a rational coordinate permutation $\pi$. The two positive lines with the same $D$ are then equal as unordered triples, which the distinct-line theorem forbids. The step is complete. The orbit comparison in the code tests exactly this relation: one automorphism for all three components in fixed order, mapping arm to arm.

### (e) Regularity and $p\mid v$

Two lines sharing a mark need not be regular a priori. At each decisive prime they are, for every line of the class and field:

- a triple collision is ruled out by the flex digit (flag 0 in all rows, also by my own digits);
- no residue $j$ gives a double collision (empty list in all rows).

Since $p\mid v$ is equivalent to a singular reduction, lines with $p\mid v$ are covered by the same two facts. In rows that are not decisive the code keeps double–double and triple–anything pairs, and drops double–regular by the valuation of $J$.

### Independent recomputation of the paired certificates

My implementation takes three $p$-adic lifts of the witness and works in $E(\mathbb Q_p)$ exactly. It replaces the unit-derivative flag by a finite difference, $v_p\bigl(J_a((j+N)G+\tau)-J_a(jG+\tau)\bigr)=\delta$, where $N$ is the order of $\bar G$ in $C(\mathbb F_p)^3$ and $\delta$ the depth of $[N]G$. It tests equivalence of marked reductions directly over the 18 arm-respecting monomial maps.

| $d$ | $p$ | $e$ | Residues with a mark (up to sign) | Raw | Discarded | Survivors |
|---:|---:|---:|---|---:|---:|---|
| $-182$ | 1483 | 39 | 1, 4, 9, 13, 17 | 84 | 72 | (13, 13) |
| $-182$ | 74257 | 273 | 54 residues | 996 | 972 | (34,78), (41,86), (72,92), (78,88) |
| $-107$ | 2179 | 126 | 1, 5, 37, 41, 43, 47 | 216 | 216 | none |
| $-23$ | 151 | 57 | 1, 7, 8, 10, 13, 23 | 216 | 216 | none |
| 33 | 907 | 309 | 45 residues | 4050 | 4050 | none |
| 96 | 1123 | 33 | 1, 3, 8, 10, 12, 14 | 216 | 216 | none |
| $-157$ | 1483 | 39 | 4, 5, 8, 9, 17, 18 | 216 | 216 | none |
| $-109$ | 67 | 21 | none | 0 | 0 | none |
| 68, direction 2 | 463 | 21 | 1, 2, 5, 6, 8, 9 | 216 | 216 | none |
| 173 | 367 | 111 | 9, 12, 15, 21, 39, 54 | 216 | 216 | none |
| 182 | 367 | 111 | 6, 15, 39, 45, 51, 54 | 216 | 216 | none |

Every entry equals [certificate-pair.txt](../zerorow2/certificate-pair.txt). For $-182$ the projections modulo 39 are $\{(13,13)\}$ and $\{(0,5),(0,10),(2,8),(6,14)\}$, which are disjoint. The survivor at 1483 is the coordinate line $(0:0:1)$ through three flexes, where $J\equiv0$ and the derivative is not a unit. [Code](mypair.gp) · [Rows](mypair_all.txt) · [Which residues share a key](structure.txt)

Structure, for the reader: at $-23$, 151 the residues $\{1,7,8\}$ are the reduction of the known line $(2,3,4)$ and its images under Fermat automorphisms with nontrivial phases, and $\{10,13,23\}$ is a second orbit; the two orbits share no key. The same picture holds at 2179 and 1123, where residue 1 is the known line $(3,11,12)$ respectively $(1,9,10)$. At 907 the 45 residues form five orbits of nine.

### Falsification attempts

**On the certificate fields.** [Code](lemma_test.gp) · [Same-disk output](lemma_test.txt) · [Automorphic output](lemma_test2.txt)

- *Same disk.* For six disks at five decisive primes, $v_p\bigl(J_a((j+mN)G)-J_a(jG)\bigr)=\delta+v_p(m)$ for every $m$ up to 320 at 151 (so including $m=p$ and $2p$) and up to 40 or 60 at the larger primes, and for about 200 random pairs $m,m'$ per disk. No violation on any arm. On the non-unit disk $j=13$ at 1483 the valuation exceeds $\delta$ by 2, 2 and 5, so the test does discriminate.
- *Automorphic pairs.* For residues in one orbit (for example 1 and 7, or 1 and 8 at 151) there is exactly one $\zeta\in\mu_6(\mathbb Z_p)$, of order 3, 6 or 2 as the case may be, with $v_p\bigl(J_a(n_1G)-J_{a'}(n_2G+\tau)\bigr)=\delta+v_p(\zeta n_2-n_1)$ for all 162 coincidences tested per pair, with $n_1$ tuned to $\zeta n_2$ modulo $p,p^2,p^3$. This is the "different residue indices" paragraph, observed digit by digit. For residues in different orbits no coincidence of positive valuation occurs at all.

**On the 400 control grids.** These use neither the zero-mark nor the common-field hypothesis. [Code](controls_test.gp) · [Output](controls_test.txt) · [More primes](controls_diag.txt)

- *Same key.* In all 8101 pair–prime cases with both lines regular ($p\equiv1\bmod3$, $p<200$) the two lines give the same six normalised keys at the shared arm.
- *Double against regular.* In the 7 cases where exactly one line is singular modulo $p$, the singular line always has a coefficient divisible by $p$; a double collision paired with a regular line never occurs.
- *Inequivalence.* No pair has projectively equal unordered triples.
- *Injectivity on single lines.* With the line's own point as witness, 583 split regular line–prime cases at $p=19,31,37,43,61,67$ give 1478 arms with unit derivative. All satisfy $v_p=\delta+v_p(m)$ for every $m\le p+2$. This includes 34 lines whose three embeddings have unequal depths. Of the 271 non-unit arms, 240 come from a coefficient divisible by $p$.

A direct test of the full method on a genuine pair is not possible: the two lines of a control pair lie in different cubic fields in all 400 cases, as the report says.

## 4. Section 3, the genus-two curves: correct, and not used for the exclusions

**What the exclusions use.** Nothing from this section. The nine exclusions come from Sections 1 and 2 and the refereed inputs. Section 3 supports only the separate statement that each of the three known zero marks has exactly one positive completion. It is consistent with Section 2 and independent of it.

**Even-degree set-up.** With $f=(x^3-L)^2-(L^2-D)$ the roots split into two triples exchanged or fixed by every Galois element. The triple is an invariant odd element of $V=\mathbb F_2^6/\langle\mathbf 1\rangle$, so $H^1(J[2])\to H^1(V)$ is injective globally and locally. This is the known criterion (genus even, $f$ a product of two conjugate factors of odd degree $g+1$). The model is monic, so both infinities are rational and the base divisor is rational. $J(\mathbb Q)[2]=0$ follows from irreducibility: a stable class of even size would give a quadratic factor. The valuation claim "even outside $2\operatorname{disc}f$ up to a rational scalar" is the usual one for a non-integral abscissa. All correct.

**Local dimensions.** For even degree and $g=2$, $\dim J(\mathbb Q_p)[2]=g_p-1-\mathbf 1_{\text{odd factor}}$, and the formal group adds 2 at $p=2$. From the local factorisations I get the targets $3,0,1$ (for $-23$ at $2,3,23$), $2,0,1,1$ (for $-107$ at $2,3,11,107$) and $2,0,1$ (for 96 at $2,3,5$), as in [jacobian.txt](../zerorow2/jacobian.txt).

**Independent Selmer bound.** Same frame, different code: local squareclass coordinates are Hilbert symbols against a list of test elements (a non-injective coordinate map could only enlarge the bound), squares at quadratic points are tested in the quadratic field, class groups are certified. Results:

| $d$ | Class group | Before local conditions | After | Class of the known point |
|---:|---|---:|---:|---|
| $-23$ | trivial | 4 | 1 | nontrivial at 5 |
| $-107$ | trivial | 4 | 1 | nontrivial at 5 |
| 96 | $\mathbb Z/2$ | 3 | 1 | nontrivial at 17 |

The sampled local images reach the theoretical dimension at every prime. All three Jacobians have rank one. [Code](g2_selmer.gp) · [Output](g2_selmer.txt)

**Residue disks.** With my own class map (Legendre symbols of the factors $g_i(j)$, and $f'(j)$ at a branch root), the allowed affine residues are $\{3\}$ for $-23$ at 5, $\{2\}$ for $-107$ at 5 and $\{9,12,16\}$ for 96 at 37, all three of the last being branch roots. The comparison modulo the scalar non-residue is right: the rational scalar has even valuation at a good prime.

**Chabauty at 5.** I recomputed the logarithm of $6(P-\infty_+)$ with an exact function over $\mathbb Q$ in $L(6\infty_+)=\langle1,x^j(y+x^3-L)\rangle_{j\le3}$ vanishing to order 4 at $P$, instead of series modulo 25. Its norm is $(x-a)^4$ times a quadratic whose roots reduce to $a$ (both $S$ and $R$ have valuation 1). The digits are $(1,0)$ for $-23$ and $(3,4)$ for $-107$, as reported. The annihilating differential reduces to $x\,dx/y$ and to a multiple of $(x-3)\,dx/y$. Neither vanishes at the allowed residue nor at infinity, so each of the four disks holds at most one rational point (unit linear term, $p$ odd). The truncation claim for the higher power sums is right: $v_5(p_k/k)\ge2$ for $k\ge3$. [Code](g2_basic.gp) · [Output](g2_basic.txt)

**Chabauty at 37 for 96.** The points $(9,\pm999)$ and the local Weierstrass point lie in one disk ($999=27\cdot37$), and all three are zeros of the Chabauty integral because $2(W-\infty_+)$ is 3-torsion. A primitive annihilator not vanishing at $\bar W$ would allow one zero, so it reduces to $(x-9)\,dx/y$, with divisor $2\bar W$. In the local parameter $y$ the primitive has its last coefficient of minimal valuation at degree 3 (3 is a unit, $k-v_{37}(k)>3$ for $k\ge4$), so at most three zeros, all accounted for. The disks at 12 and 16 hold only their Weierstrass point, which is not rational. The infinity disks hold one point each. No logarithm computation is needed here, as the report notes. The argument is complete.

## 5. Section 4, rank two: correct, and not used as exclusions

- *Independence.* $A$, $B$, $A+B$ are not in $2E(N)$ for all three fields, by reductions I found myself. Since $T\subset2E(N)$, a primitive relation would put one of the three in $2E(N)$. With the refereed upper bound, the rank is two.
- *Saturation at 2, 3, 5, 7.* For every class of $(x:y)$ and every torsion shift at 3, I found a prime where the reduction is not in $qE(\mathbb F_p)$. So all 29 combinations per field are settled by reduction alone, without `ellisdivisible`.
- *Residues.* My enumeration at 7 gives 21 of 441 pairs for 181 and 199, all triple, with $i\equiv0\bmod3$ and $j\equiv4i$ respectively $j\equiv i\bmod7$. For 68 direction 4 at 19 it gives 63 of 81, with the same 18 rejected pairs.
- *Triple flex at 7.* $D\in\{0,1,4,5\}$ on all lines over $\mathbb F_7$, $181\equiv6$, $199\equiv3$, both cubics have type $1+2$ at 7, and $C(\mathbb F_7)=C[3]$. The conclusion follows as stated.

The report labels 181 and 199 as OPEN and derives no exclusion from these constraints. The local logarithm ranks in `certificate-logrank.txt` replay identically; I did not recompute them independently, and nothing depends on them. [Code](rank2_check.gp) · [Output](rank2_check.txt)

## 6. Final list and dependencies

**Logic.** Of the twelve classes, four fall to the one-line sieve ($-157,-109,173,182$) and five to the two-line sieve ($-182,-107,-23,33,96$). For 68 only the case of two direction-2 lines sharing a mark is excluded; 181 and 199 have rank two. The open list is $68,181,199$.

**What the nine exclusions depend on.**

- Refereed inputs: the 35-class census (packet theorem and height cap), the forced zero axis and common field for the eleven classes, torsion $\mathbb Z/3$, the certified rank upper bounds, the relative-index and maximal-exponent rules, the discriminant digit for triple collisions, the distinct-line theorem.
- This report: the exact points; finite-field and $p$-adic arithmetic; the injectivity lemma.
- Not Section 3, not Section 4.

**Conditional hypotheses.**

- *GRH:* none. Every class group behind a rank bound is certified with `bnfcertify` at flag 0, in the refereed descents and in `jacobian.gp`; my own Selmer run certifies as well.
- *Parity conjecture, BSD:* not used. Every rank is an explicit point plus a descent bound.
- *Numerical non-vanishing:* not used. The CM and Fourier computations only locate points, which are then verified exactly.
- *Uncertified class groups:* none in any step that carries a claim.

## Reproduction of my checks

From this folder, with `GP` set to the PARI/GP executable. Total time is under one minute on one core.

```sh
Z=../zerorow
python3 -B mkpoints.py
nice -n 19 "$GP" -fq $Z/input.gp points.gp points_check.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp ../zerorow-review/mysieve.gp oneline_check.gp < /dev/null
python3 -B oneline_orders.py
nice -n 19 "$GP" -fq $Z/input.gp points.gp mypair.gp mypair_run.gp run_all.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp mypair.gp structure.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp mypair.gp depths.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp mypair.gp lemma_test.gp lemma_run.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp mypair.gp mypair_run.gp lemma_test.gp lemma_test2.gp < /dev/null
nice -n 19 "$GP" -fq ../lines/inputs.gp mypair.gp controls_test.gp < /dev/null
nice -n 19 "$GP" -fq ../lines/inputs.gp mypair.gp controls_diag.gp < /dev/null
nice -n 19 "$GP" -fq rootfilter.gp < /dev/null
nice -n 19 "$GP" -fq g2_basic.gp < /dev/null
nice -n 19 "$GP" -fq g2_selmer.gp < /dev/null
nice -n 19 "$GP" -fq $Z/input.gp points.gp rank2_check.gp < /dev/null
```
