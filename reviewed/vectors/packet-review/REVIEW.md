# Referee report: "Primitive denominators of cyclic Heron packets" (vectors/packet/REPORT.md)

## Verdict

**The mathematics is correct. Nothing in it is wrong, and I found no gap in any step the report proves itself.** The exclusion of all 116 rank-one classes with $|d|\le200$ holds **conditionally on the manuscript's written single-packet height cap**, $h_2(P)\le1\,221\,748$, hence $H<407\,251$. Given that cap, every certificate is sound. I re-implemented the load-bearing computation independently: a sieve with a different formulation and different primes over all 116 classes. It agrees, with zero survivors.

The one real defect is labelling. The header, the abstract's "largest absolute free index at most 2345", the end of §3, the §5 finite-field exclusion and the §6 table are all labelled PROVEN. Each of them uses the external cap, whose geometric inputs are written arguments, not checked proofs. They should be labelled *conditional on the external cap*.

| Item | Verdict |
|---|---|
| 1. Local theorem (§1), including the counterexample | Correct |
| 2. Uniform bound $\widehat h>0.074$, the index cap, words up to 18, the $d=432$ packet | Correct. The cap 407 251 and the index bound 2345 are conditional on the external statement quoted below. |
| 3. Torsion offsets (§4) | Correct. This section does not carry the final claim. |
| 4. Generators, two-prime sieve, primitive-divisor certificates (§5) | Correct. I spot-checked all 116 classes and re-implemented three ingredients. |
| 5. Final table and logic (§6) | Correct, including the square classes 49 and 169. No cyclic class ($-3d$ square) is among the 116. |
| 6. Strongest proved statement | See the last section. |

## Findings, most severe first

**F1 (scope and labelling; repair is to relabel).** The external cap is the only input that turns the finite computation into a theorem. The manuscript says plainly that its own Lean audit checks only the numerics. The geometric pole theorem, Chow specialization with multiplicities, Zhang's inequality in the spherical normalization, and the assembly of the local height comparisons are "written inputs" (RankOneCutoff.md line 54, SemiMagicCubes.tex line 300).

Despite this, REPORT.md labels the following as PROVEN:
- line 3, the header claim "rank $\ge2$ … at every scale";
- line 5, "Every physical cyclic packet has largest absolute free index at most 2345";
- line 68, the index-cap sentences;
- lines 86 and 122–130, the sieve exclusion and the table.

The header names the cap as an input but does not call the result conditional. Suggested repair:
- label these statements "PROVEN conditional on the external single-packet cap";
- state the unconditional finite statement (item 6 below) separately.

No mathematical change is needed.

**F2 (doubt, not a defect).** The rank-one input comes from PARI `ellrank` (version 2.17.4), run on $E_{16d}$ and on its 3-isogenous curve $E_{-432d}$. The PARI manual says the 2-Selmer rank, the 2-torsion rank and the even rank behind the upper bound $r_2$ are computed unconditionally. This is a software certificate, not a proof written out by hand. I re-ran it for all 116 classes on both curves and got $[1,1]$ every time (`ranks_check.txt`). I consider this standard and acceptable.

**F3 (optional).** In §1, line 23, the depth statement can be sharpened. The congruences hold modulo $p^{3e+s}$, so $P_b+[\zeta]P_a\in E_{3e+s}$, not only $E_{3e}$. My constructed example with $s=1$ at $p=7$ gives depth 4, as predicted. The weaker statement is all the proof needs.

**F4 (optional).** The uniform bound 0.074 is essentially sharp, and the report could say so. The point $(6,18)$ on $y^2=x^3+108$ has $\widehat h=0.07505$ (PARI's `ellheight`/2, the Voutier–Yabuta normalization). It is the $t=2$ point of §3, which corresponds to $W=1/2$, the candidate with the smallest bit length in `universal.txt`. The certified generator for $d=5$ has $\widehat h=0.0768$.

**F5 (optional, not load-bearing).** I did not verify these §2 literature statements, and nothing in the conclusion depends on them:
- Ghadermarzi's "at most three integral multiples of index $>1$";
- the precise forms of the Verzobio theorems;
- Streng pp. 203–204.

The primitive-divisor route uses only §1 together with the exact computations.

**F6 (optional wording).** In §5, line 84, "A point generating the free quotient of a proper index-≥2 subgroup's saturation" would read better as: "if $G=mU+T$ with $m\ge2$, then $\widehat h(U)\le\widehat h(G)/4\le h/4000$." Also, the primitive-divisor route uses the same index cap $N$, so it is independent of the sieve but not of the external cap. The report does not claim more than this. Saying it explicitly would help.

## 1. The local theorem (§1): correct

- **Factorization.** $(y_a+y_b)(y_a+y_c)=y_a^2+e_2=y_a^2-k=x_a^3$, and the same holds for $b$. Correct.
- **Isolated pole.** The two valuation identities follow because $v(y_a+y_c)=v(y_b+y_c)=-3e$. This forces $v(x_a)=v(x_b)=s$ and $v(y_a+y_b)=3e+3s$. The congruence $(x_b/x_a)^3\equiv1\pmod{p^{3e}}$ follows from $x_b^3-x_a^3=(y_b-y_a)(y_b+y_a)$. These steps need no hypothesis on $p$, as the report says.
- **Hensel step.** For $p\ne3$, $X^3-1$ is separable at units. At $p=2$ cubing is bijective on $(\mathbb Z/2^m)^\times$, so the root is 1. At $p=3$ a ratio $u\equiv1\pmod3$ has $v_3(u^2+u+1)=1$, so $v_3(u-1)\ge3e-1$. My example $(x_a,x_b,\sigma)=(1,10,3)$ on $k=24$ attains equality, $v_3(u-1)=2$.
- **Identification with the formal group.** On a model that is smooth over $\mathbb Z_p$, points that are congruent modulo $p^m$ differ by an element of $\ker(E(\mathbb Z_p)\to E(\mathbb Z/p^m))=E_m$. The automorphism $[\zeta](x,y)=(\zeta x,y)$ is defined over $\mathbb Z_p$. The reduction $(0,\bar y)$ causes no loss of depth.
- **Valuation law.** $E_j=\{v(x)\le-2j\}\cup\{O\}$ holds on any integral Weierstrass model, because the formal group exists over $\mathbb Z_p$. The isometry holds for odd $p$ at depth at least 1. At 2 the duplication formula gives $v_2(x(2P))=v_2(x)-2$ whenever $v_2(x)<0$, and multiplication by an odd integer preserves depth. Together these give $v_2(B_n)=v_2(B_r)+v_2(n/r)$, even at depth one.
- **Step 4.**
  - Branch $\zeta=1$: $cp^{2e}\mid a+b$ with $0<|a+b|<2c$.
  - Branch $\zeta\ne1$: $[\bar\beta][\beta]=[N(\beta)]$ preserves $E_{3e}$, so $cp^{2e}\mid N(\beta)<3c^2$. Hasse's bound $c\le(\sqrt p+1)^2<p^2/3$ for $p\ge7$ gives a contradiction.
  - $|a|,|b|<c$ follows from scaleneness: $a=-c$ would repeat the abscissa.
  - There is no hidden primitivity or coprimality hypothesis.
- **Counterexample.** Confirmed. On $d=3$ the point $G=(1,7)$ has order 12 modulo 11. The multiple $4\bar G=(0,2)$ is a flex, so $4(1-\omega)$ annihilates $\bar G$. 11 first divides $B_n$ at $n=12$. The annihilator is exactly $(4(1-\omega))\ne(12)$.

**Numerical tests of my own** (`local.gp`, `local.txt`). Every packet satisfying the packet relation is produced from $(x_a,x_b,\sigma)$ by
- $y_a+y_b=\sigma^3$,
- $y_a-y_b=(x_a^3-x_b^3)/\sigma^3$,
- $k=y_a^2-x_a^3$,
- $x_c=x_ax_b/\sigma^2$,
- $y_c=x_a^3/\sigma^3-y_a$.

These follow directly from the factorization. On packets built this way I tested:
- $p=7$, nontrivial root $\zeta\equiv18$, $s=0$: depth 3 for that root and 0 for the other two roots;
- $p=7$, $s=1$: depth 4;
- inert $p=5$, $\zeta=1$: depth 3;
- $p=2$ and $p=3$: the valuation identities.

I also tested the valuation law for $n\le72$ on four curves at good and bad primes:
- $k=48$ and $k=80$;
- $k=-1792$, which is non-minimal at 2 and has $r_2=12$ at depth one;
- $k=784$.

There were no failures. Re-running `controls.py` reproduces `controls.txt` byte for byte.

## 2. Uniform height floor and the index cap (§3): correct; the cap is conditional

- **Duplication bound.** I checked the local constants of the lower duplication inequality on $v^2+v=w^3$ at every place, including places of number fields:
  - $1/2$ at infinity;
  - $3^{-2}$ at places above 3 (from $4(w^3-2)=(4w^3+1)-9$);
  - 1 elsewhere, since the resultant is supported at 3 and the second form is a unit at 2.

  So $h(w(2P))\ge4h(w(P))-\log18$. Telescoping gives $h_w\le2\widehat h+\tfrac13\log18$, and with $W=w^3=x^3/(4k)$ this becomes $h(W)\le6\widehat h+\log18$. Correct.
- **Enumeration.** $\widehat h\le0.074$ gives $h(W)\le0.444+\log18<\log29$, so $H(W)\le28$. The map $W\mapsto W(W-2)^3/(4W+1)^3$ is the abscissa duplication on the fixed cubic.
- **Torsion values.**
  - $W=0$ and $W=-1$ are the two families of 3-torsion.
  - $W=-1/4$ is 2-torsion.
  - $W=2$ maps to 0, so it is 6-torsion.

  A preperiodic $W$ forces torsion because $W$ has finite fibres. Any preperiodic value missed in five steps would have small height and would break the 667-bit assertion.
- **Arithmetic.** $666\cdot0.692-3=457.9>6\cdot1024\cdot0.074=454.7$. Re-running `universal.py` reproduces `universal.txt`.
- **Normalization.** The external note uses "half-abscissa" $\widehat h=\tfrac12\lim4^{-n}h_w$. Voutier–Yabuta §2 uses $\widehat h=\tfrac12\lim4^{-n}h(x)$ and says this is half of PARI's `ellheight`. The universal bound uses the same convention. All three agree.

**Where 407 251 comes from.**
- RankOneCutoff.md lines 23–35 derive $3H-3\le h_2(P)\le108H/49+324\,135$, which gives $13h_2\le15\,882\,723$ and so $h_2(P)\le1\,221\,748$. I verified the arithmetic: $D_C\le9\cdot7^4=21\,609$, $D_CR\le18H/49$, $15D_C=324\,135$.
- The lower comparison $h_2\ge3H-\tfrac32\log5\ge3H-3$ is CyclicHeight.md eq. (3), summed over the three factors.
- Hence $H\le(1\,221\,748+3)/3<407\,251$.

**The external statement used, stated precisely.** Take a physical packet, meaning the three rectangle marks $(4ab,4V_{ab})$ of one transversal of a primitive positive integer grid. View it on $F$ after normalization by a sixth root of the signed class. Suppose it has rank at most one modulo torsion, so $P_i=[n_i]Q+T_i$ with torsion $T_i$ allowed. Then:
- $h_2(P)\le1\,221\,748$;
- $H=\sum_i\widehat h(P_i)<407\,251$ in the half-abscissa normalization.

The statement covers either sign of $d$ and any sixth-power scale. It concerns a single packet; the two-packet part is used only for the bound on $\log Z$.

**The present use meets these hypotheses.**
- Ambient rank one makes every packet cyclic.
- A scalene transversal of a positive distinct grid is physical, with $x>0$ and points of infinite order.
- Primitivity of the grid is harmless. Scaling the roots by $g$ multiplies $D$ by $g^6$ and the marks by $(g^2,g^3)$, an isomorphism that preserves $H$.

**Index cap.** $\sum n_i^2<407\,251/0.074$ gives $\max|n_i|\le2345$: $2345^2=5\,499\,025\le5\,503\,391<2346^2$. This holds for any rational $Q$ with $P_i\in\mathbb ZQ+E_{\rm tors}$. It is **conditional** on the external statement.

**Words and the $d=432$ packet.**
- The recursions for $U_n,V_n$ are the normalized chord law. The doubling slope is $s=3t/(2(1+t))$.
- The representative $x=t(t+1)$, $y=t(t+1)^2$, $k=t^2(t+1)^3$ has $x^3/k=t$. Every rational point with $t\ne0,-1$ is $\mathbb Q$-isomorphic to it, with $\lambda=(t+1)x_0/y_0$.
- A nontorsion solution cannot hide at a pole of the reduced $f$.
- Global negation covers a negative first index.
- $\binom{18}{3}\cdot4=3264$ words.
- Re-running `small_words.gp` reproduces the output, apart from a stack-size warning. Re-running `exceptional.gp` reproduces it exactly.
- The $t=2$ packet $(24,144),(-12,72),(-8,-80)$ on $k=6912$ has two negative abscissae, so it is not physical. The class 432 is correct.

## 3. Torsion offsets (§4): correct

- **Torsion classification.** Rational 2-torsion occurs iff $k$ is a cube. Rational 3-torsion occurs at $x=0$ when $k$ is a square, or at $x^3=-4k$ when $k\in-432\mathbb Q^{\times6}$. Order 6 occurs only for $k\in\mathbb Q^{\times6}$, which has rank zero.
- **Nonzero offset.** Signed primitivity tested at $c-r$ gives $r\ge2c$. With $r\mid mc$ and $m$ prime, $r=mc$, so $m\bar G$ has order $c$. Torsion injectivity leaves a single pole, and multiplying by $m$ kills the offsets. The case $a+b=0$ makes the two marks opposite. The bounds $|a+b|\le2c$ and $N\le3c^2$ suffice for $p\ge5$ and $p\ge7$ respectively.
- **Zero offset.**
  - The order $s=c/\gcd(c,m)$ gives $sp^{2e}\mid a+b$ or $sp^{2e}\mid N(\beta)$. The condition $p^2>9(\sqrt p+1)^2$ holds iff $\sqrt p>(3+\sqrt{21})/2$, i.e. $p\ge17$; $p=13$ fails.
  - Exactly two poles are impossible: the product of the two pole ordinates has strictly smaller valuation than every other term of the relation.
  - Three poles force $m=3$ and indices $s,2s,3s$. Reduction plus torsion injectivity makes the marks exactly $\pm U,\pm2U,3U$, which §3 excludes.

This section is not needed for the final claim: the §5 sieve treats every translate directly.

## 4. Certificates (§5): correct

**Generators.**
- Voutier–Yabuta Theorem 1.3 holds for *any* nonzero integer $b$, not only sixth-power-free $b$. It gives $-\tfrac16\log|b|-0.299<\tfrac12h-\widehat h<\tfrac16\log|b|+0.51$. For $|b|\le3200$ both sides are below 1.86, so $|\tfrac12h(x)-\widehat h|<2$ holds on the non-minimal models too.
- The milliheight enclosure from the bit length of $x(8G)$ rounds outward correctly (346 and 347 bracket $500\log2$).
- The saturation enumeration bound $2^{\lceil(h+8000)/1384\rceil}\ge e^{h/2000+4}$ is correct. The enumeration finds a smaller generator up to sign and torsion.

My independent checks (`gens.gp`, `gens.txt`, `spot.txt`):
- For all 116 classes, PARI's $\widehat h(G)$ (`ellheight`/2) lies inside the recorded enclosure, and `elltors` matches the recorded torsion.
- For every rational torsion $T$ and every prime $\ell\le\sqrt{\widehat h(G)/0.074}$, $G-T$ is not divisible by $\ell$ (`ellisdivisible`). This is a different route to index 1: the universal floor bounds the index. The largest bound is 11, for $d=170$.
- For $d=5$, the witness $(1,9)=-3(4,12)$.
- I explicitly checked ten-plus classes, among them 5, −112, 13, 32, 49, 169, 170, −180, 3, −18, 8, 112, −60, 183.

**Two-prime sieve.**
- $f=(y-s)/(y+s)$ satisfies $f_1f_2f_3=1\iff e_2=-s^2=-k$, provided $s\ne0$ and $p$ is odd.
- $y\ne\pm s$ iff $x\ne0\pmod p$.
- The affine, nonzero-abscissa and injectivity conditions restrict the *choice of prime*, not the triples. `field()` keeps searching until they hold for the whole list.
- Hence every triple of distinct listed points is enumerated, including equal $|n|$ on different translates, and opposite points.
- $k$ being a quadratic residue implies $p\nmid k$. Primality is proved by trial division.
- A rational solution reduces to a solution modulo both primes, so zero survivors is a proof for $0<|n|\le N_d$.
- $N=\lfloor\sqrt{407\,251\,000/l}\rfloor$ is a valid bound given $H<407\,251$ and $l\le1000\widehat h(G)$.
- Positive control: I called `census.sieve` (read-only) on $G=(24,144)$, $k=6912$, $N=6$. It returns exactly the genuine packets $\pm(1,2,3)$.

**My re-implementation** (`sieve2.py`, `sieve_all.txt`). It uses ordinate lookup $y_h=(-k-y_iy_j)/(y_i+y_j)$ with a multimap, so it needs no injectivity. It uses its own group law and primes near $3\cdot10^9$, and filters with three primes. Results over all 116 classes with the recorded $N_d$:
- 102 triples survive the first prime;
- **0 survive two primes**;
- this includes 32, 49 and 169 with all translates.

The parent's earlier check covered only 3, 5, 8 and −18.

**Primitive-divisor certificates.**
- **Upper bound.** $L_\alpha\le N(\alpha)h_G+3$: the fixed-cubic bound $h(w)\le2\widehat h+\tfrac13\log18$ over number fields, plus $h(4\delta^2)\le\log4+\tfrac13\log200$, gives a constant of 2.06.
- **Lower bound.** $L_j\ge j^2h_G-25$ is exact, since $h(x)=2\log B+\log^+|x|$. The 224-bit interval code rounds outward, and its divisions check that the denominator excludes zero. The maximum is 39 bits.
- **Local bound.** A proper annihilator divides $(n)/q$, and $[q]$ adds $v_{\mathfrak P}(q)\le v_{\mathfrak P}(n)$. At bad $p$, $r_p$ is verified exactly over $\mathbb Q$, and $B_{n/\ell}\mid B_{n/q}$ because $[\alpha]$ preserves $E_j$ at every place.
- **Tree correction.** The edge counts give $s-1$ edges, and $M_e/q$ is integral at both endpoints. Rooting at the deepest vertex gives the vertex–edge inequality. The constants $33+3s$ and $8+28s$ follow, using $\log2882<8$.
- **Exact support test.**
  - Ordinary primitivity is equivalent to a nonunit remainder after stripping $6d$ and $B_{n/\ell}$.
  - The $\ell=3$ test ($x(Q)\equiv0$) and the split test $y([u]Q)+y([v]Q)\equiv0$ cover exactly the two conjugate prime ideals. The real branch is excluded since $\ell\mid u+v\Rightarrow\ell\mid3u^2$.
  - CM-primitivity at $\mathfrak P$ and at $\bar{\mathfrak P}$ coincide for rational $G$ and $n$.
- **Totals.** 78 295 + 981 = 79 276, which is $\sum N_d$.

My independent recomputation (`prim_check.gp`) uses a different method: strip the lcm of all earlier denominators and $6d$. For $n\le48$ its ordinary exception lists match `primitive.csv` in all 116 classes. Re-running `audit.py` reproduces `audit.txt`. That covers the 120 exact residual triples and the exception table, including $d=5$, the list $\{1,2,4\}$ at $d=112$, and $\{1,3\}$ at $d=-60$.

## 5. Final table and logic (§6): correct

- Ambient rank one makes every packet cyclic. At least five transversals are scalene (shapes §1), and the exclusion needs only one: the sieve excludes every triple of distinct points.
- `ranksieve/ranks.csv` has $lo=hi$ for all 151 unconditional survivors. Each of the 116 classes is exactly rank one, and I re-confirmed this with `ellrank` on both $E$ and $F$.
- The square classes 49 and 169 carry $\mathbb Z/3$. The class 32 carries $\mathbb Z/2$. Both are handled through the sieve's translates.
- The cyclic case is $-3d$ a square, as in $d=-147$. None of the 116 classes is of this kind, and any 3-torsion that case puts on the isogenous curve $F$ does not affect the sieve on $E$.
- The remaining list, 16 + 18 rank-two classes and −107 of rank three, equals the zeroaxis rank 2/3 rows.
- The global remarks in §6 are correctly stated as conditional or necessary conditions: $\log|d|<552$ from CyclicHeight.md, which is itself external.

## 6. Strongest statement I consider proved

**Unconditional.** This assumes PARI's documented unconditional 2-descent bounds and the earlier filters that produced the 116 and 151 lists, which I did not review.
- (a) §1 holds. In a scalene packet of pure multiples $aG,bG,cG$ of a rational nontorsion point, with $c$ the largest absolute index, $B_c$ has no prime divisor $p\nmid6d$ that is primitive at $c$. The shifted §4 version holds too.
- (b) $\widehat h(P)>0.074$ for every rational nontorsion point on every $y^2=x^3+k$, $k\in\mathbb Q^\times$. This is within 1.5% of the example $0.07505$.
- (c) No physical scalene packet of the form $\{aP,\pm bP,\pm cP\}$ with $0<a<b<c\le18$ exists on any class.
- (d) On each of the 116 rank-one classes, no three distinct points $n_iG+T_i$ with $0<|n_i|\le N_d$ satisfy the packet relation. So a hypothetical square in such a class would need, in every scalene packet, a mark of canonical height greater than 407 251: $(N_d+1)^2\widehat h(G)>407\,251$.

**Conditional on the external single-packet cap** (RankOneCutoff.md, with eq. (3) of CyclicHeight.md):
- (e) Every physical cyclic packet, on any class, at any scale and ambient rank, has all free indices at most 2345.
- (f) No positive square of nine distinct cubes has a sixth-power-free class $|d|\le200$ with $\operatorname{rank}E_{16d}(\mathbb Q)=1$. Within $|d|\le200$, only the 35 listed classes of rank $\ge2$ remain.

## Files of this review (vectors/packet-review)

| File | What it checks |
|---|---|
| `sieve2.py`, `sieve_all.txt` | Independent sieve over all 116 classes |
| `gens.gp`, `gens.txt`, `spot.gp`, `spot.txt`, `certs.gp` | Generators, heights, torsion |
| `ranks_check.gp`, `ranks_check.txt` | Ranks of $E$ and $F$ |
| `prim_check.gp`, `prim_check.txt` | Primitive-divisor exception lists |
| `local.gp`, `local.txt` | Local statements, valuation law, counterexample |
| `sw_rerun.txt` | Re-run of the small-words enumeration |

Nothing in `vectors/packet` was modified.
