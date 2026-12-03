**Anomalies found** — Rank at least five on all 227 marked Mordell curves, excess 3-torsion in both quadratic class groups, a good split prime witnessing the noncube on every grid, a local cube deficit for the magic sum, and forced collisions in the small-prime census. **Most promising follow-up** — Derive which independent unramified 3-descent classes a ninth cube would add, then use an independent seed population to test the resulting class-group rank bound.

The 1,196 seed grids reduce to 227 distinct primitive grids, each with nine distinct values and exactly eight cubes. They come from 216 distinct ordered $P$-triples. Throughout, $M_{ij}=P_i-Q_j$, $m$ is the missing cube, $S=\sum P_i-\sum Q_j$, and $D$ is the discriminant of $h(T)=\prod(T-Q_j)-\prod(T-P_i)$. The unit-symbol tests condition on the eight known cubes. The finite-field census uses labeled grids throughout. Formal p-values below describe the stated models and assume independence after conditioning, which is an approximation for this seed population. [Population and exact coordinates](grids.json) · [Reproduction of the original experiment](original.txt)

## 1. Small-prime local rates and survivors — RANDOM

For each $p\equiv1\bmod3$ through 97, I enumerated all reductions with eight known cells in the cube set including zero, with the hole moved to $(2,2)$. The five independent cells $M_{00},M_{01},M_{02},M_{10},M_{20}$ determine the other four. I normalized the first nonzero anchor to 1 by a cube scalar. Every admissible grid with $m$ a unit has a nonzero anchor. With $m\ne0$, the exact finite-field probability is the fraction with $m$ cubic within the observed mask of vanishing known cells. Cube scalars act freely on nonzero tuples, so normalization introduces no weighting. The eight-root lift multiplicity is constant within each mask. At $p>3$, unit cube tests lift by Hensel. Requiring vanishing known cells to lift through $p^3$ imposes linear equality constraints whose rank depends only on the mask.

| p | Exact cubic/unit count pooling nonempty masks | Original conditions passed/total | Expected passes using the observed masks |
|---:|---:|---:|---:|
| 7 | 19/26 | 104/110 | 104.000 |
| 13 | 27/52 | 28/28 | 28.000 |
| 19 | 205/306 | 52/73 | 52.750 |
| 31 | 428/766 | 24/54 | 32.830 |
| 37 | 229/552 | 34/44 | 32.128 |
| 43 | 444/1,010 | 23/39 | 27.145 |
| 61 | 1,769/3,736 | 15/26 | 14.838 |
| 67 | 1,777/4,026 | 11/22 | 12.830 |
| 73 | 3,435/7,040 | 6/12 | 5.344 |
| 79 | 1,601/4,526 | 7/10 | 4.110 |
| 97 | 9,471/18,752 | 14/32 | 15.741 |
| **Total** | | **318/450** | **329.716** |

The original statistic counts different kinds of conditions at one prime separately. They test the same residue. Collapsing to one observation per grid and prime gives 203/331 small-prime passes against 215.261 expected, with two-sided Poisson-binomial $p=0.084$. Above 100 there are 138/405 passes, against 135 under probability $1/3$, with $p=0.752$. The expected original small-prime rate is 0.733, compared with 0.707 observed. At 7 and 13 the observed masks determine every unit outcome. At 13, for instance, the pooled exact rate is only 27/52, yet each mask reached by this sample forces the pass.

| Survivor model | Expected | SD | Two-sided p for 34 |
|---|---:|---:|---:|
| 1/3 per distinct grid-prime | 20.267 | 3.298 | 0.000195 |
| Pooled small-prime rate and 1/3 above 100 | 30.988 | 4.192 | 0.474 |
| Exact small-prime rate for each observed mask and 1/3 above 100 | 39.063 | 4.251 | 0.289 |

Modulo 31 the 46 distinct tests yield 18 passes against 26.830 expected with the first mask model, nominal $p=0.00348$ over 11 examined primes. Conditioning also on equality among the three $P_i$ and among the three $Q_j$ lowers the prediction to 23.667 and gives $p=0.0232$, or 0.255 with the 11-prime Bonferroni factor. Keeping one grid per $P$-triple gives 17/44 against 22.417 under the refined model. The gap mask explains part of the deficit. All 34 structural survivors also pass $m\bmod9$, while 25 remain when $m$ must lie in both $\mathbb Q_2^{\times3}$ and $\mathbb Q_3^{\times3}$. The survivor count is consistent with the calibrated rates. [Exact local masks](local_masks.csv) · [Prime rates](small_prime_rates.csv) · [Gap-mask refinement](gap_mask.csv) · [2- and 3-adic survivors](survivors_padic.csv) · [Test output](residues.txt)

## 2. Canonically oriented cubic symbols — RANDOM

For each structural $p$ with $m$ a unit, I moved the hole to the last row and column, keeping the other rows in increasing $P$ order and columns in decreasing $Q$ order. Among ordered pairs of earlier/later unit roots I took the first ratio $u/v$ for which $(u/v)^{(p-1)/3}\ne1$. This picks the reduction of $\omega$ at one of the two Eisenstein primes. I used the smaller residue root of $x^2+x+1$ if every pair has the trivial character. The exponent of $m^{(p-1)/3}$ relative to this phase is the observed symbol. A fixed phase at each $p$ provides a second check.

Above 100 the oriented counts for exponents $0,1,2$ are $138,124,143$, with nominal uniform multinomial Pearson $p=0.487$. The fixed-phase counts are $138,134,133$, with $p=0.949$. Among structural primes occurring on at least four grids, the zero-padded matrix has rank 45 of 46. The single null column is the forced $p=13$ outcome. The 157-column matrix has rank 113, with 33 all-zero columns, and 76 primes occur on just one grid. Every one of the ten prime pairs co-observed on at least eight grids spans $\mathbb F_3^2$ affinely under both conventions. Repeated full signatures are too sparse to calibrate higher-order laws.

A nonzero affine target incompatible with a cube is ruled out for any universal relation on these structural unit symbols, even with grid-dependent coefficients. The 34 survivor grids have the all-zero vector on their own structural support. This leaves reciprocity involving primes outside that support, including primes dividing $m$, untested. [Oriented and fixed symbols](symbols.csv) · [Pair ranks](pair_rank_4.csv) · [Fixed-phase pair ranks](pair_rank_6.csv)

## 3. Prime factors of the ninth value — ANOMALY

PARI factored all 227 values of $m$. The factor products were checked against the input. There are 624 grid-prime witnesses with $3\nmid v_p(m)$. The numbers of grids with respectively one through six witnesses are $29,59,92,36,9,2$. The exponent is one in 584 of 624 occurrences.

| Witness type | Grids out of 227 | Structural survivors out of 34 | Occurrences |
|---|---:|---:|---:|
| Divides $D$ | 46 | 9 | 54 |
| Divides $S$ | 27 | 3 | 27 |
| Divides a $P$- or $Q$-gap | 76 | 15 | 91 |
| Divides a known root or an entirely known semi-magic line product | 97 | 21 | 119 |
| $p\equiv1\bmod3$ | 165 | 24 | 248 |
| $p\equiv2\bmod3$ | 199 | 33 | 365 |
| $p=3$ | 11 | 1 | 11 |
| Outside $D,S$, all gaps, and all known roots | **227** | **34** | **480** |
| Split in $\mathbb Q(\sqrt D)$ and $p\nmid D$ | **227** | **34** | **570** |
| Inert in $\mathbb Q(\sqrt D)$ | 0 | 0 | 0 |
| Ramified in $\mathbb Q(\sqrt D)$ | 21 | 2 | 23 |

Categories overlap. Lines containing $m$ are excluded from the line-product test. All 34 structural survivors have a witness above 97. Of these, 25 also have a witness at or below 97. No listed bad-prime category supplies a witness universally. Every grid has a witness outside their union.

The splitting at good primes is forced. At the hole, let $b,e$ be the two products of its arms, as in the marked-point formulas. Then
$$D=(b-e-Sm)^2-4Sme.$$
If an odd $p\mid m$ and $p\nmid D$, this exhibits $D$ as a nonzero square mod $p$. If $2\mid m$ and $D$ is odd, the same formula gives $D\equiv1\bmod8$. The remaining observation is that every grid has a good witness, and even every witness in the sample is split or ramified. Absence of inert witnesses is compatible with local counterexamples. Over $\mathbb Q_5$, $P=(0,1,2)$, $Q=(-1,-7,-25)$ give eight unit cubes and $m=25$, with $D=16825=25\cdot673$ and 5 inert. The eight units are 5-adic cubes by bijectivity of cubing on units. The sample is too narrow to infer universal good-prime support, and no null probability for that event is established. [Witnesses and categories](m_witnesses.csv) · [All factorizations](arithmetic.raw) · [Marked-point identity](../kill/REPORT.md)

## 4. Quadratic class groups and Mordell ranks — ANOMALY

The 3-rank of a class group is the number of cyclic factors divisible by 3. I compared the grid squarefree part $d_0$ of $D$ with one independently drawn squarefree part of the same sign within 20% of its magnitude, in the same class mod $8\cdot27\cdot7\cdot13\cdot19$. If 7, 13 or 19 divides $d_0$, I also matched mod its square. The original square multiplier can then be attached to both. The mirror fields use the squarefree parts of $-3d_0$. PARI bnfinit yields cyclic factors and ideal classes under its default GRH assumption. The bounded run produced data for 65 grid discriminants and 64 controls. It favors easier discriminants, especially for the mirror fields. The small stratum $|d_0|<10^{25}$ has both fields computed for all 28 pairs.

| Field | Paired records | Grid 3-rank > 0 | Control 3-rank > 0 | Paired presence p | Grid rank higher/lower | Paired sign p |
|---|---:|---:|---:|---:|---:|---:|
| $\mathbb Q(\sqrt D)$ | 53 | 45 | 15 | 2.27e−7 | 43/3 | 4.62e−10 |
| $\mathbb Q(\sqrt{-3D})$ | 38 | 37 | 14 | 1.55e−6 | 33/1 | 4.07e−9 |
| $\mathbb Q(\sqrt D)$, small | 28 | 24 | 9 | 7.29e−4 | 23/2 | 1.94e−5 |
| $\mathbb Q(\sqrt{-3D})$, small | 28 | 27 | 13 | 5.19e−4 | 23/1 | 2.98e−6 |

For a cell mark, $\alpha=(L+\sqrt D)/2$ has norm $u^3$. For a transversal mark on $F=E_{-432D}$, I used $\alpha=Y+12\sqrt{-3D}$, of norm $X^3$. An ideal root is recorded only when every prime-ideal valuation of $(\alpha)$ is a multiple of three. I checked $\mathfrak a^3=(\alpha)$ and calculated $[\mathfrak a]$ in the cyclic basis. In the first field 146 of 315 marked ideals were cubes and 123 of their roots were nonprincipal. The 63 grid spans of these order-three classes have dimensions $0,1,2,3$ with counts $20,18,19,6$. In the mirror field 48 of 78 marked ideals were cubes and 47 of their roots were nonprincipal. The dimensions $0,1,2$ occur $10,11,18$ times among 39 grids. The two paired class comparisons share inputs and are related by Scholz reflection. Their p-values should not be combined or extrapolated to all 227 grids.

**Unconditional rank certificates.** On every grid, local cubic characters at split primes up to 3000 give independent descent images of dimension 3 for the five cell marks on $E=E_{16D}$, and dimension 2 for the two transversal marks on $F$. Each certificate is a set of independent reductions of $Y+\sqrt K$ for $K=16D$ or $-432D$. If that entry vanishes at the chosen prime, the inverse of the conjugate entry gives the same character because the norm is $X^3$. Neither curve has rational 3-torsion for these $D$, since neither $D$ nor $-3D$ is a rational square. The exact sequences for the dual 3-isogenies identify $|E(\mathbb Q)/3E(\mathbb Q)|$ with the product of the two descent image sizes. This proves $\mathrm{rk}\,E(\mathbb Q)\ge3+2=5$ for all 227 grids. Let $A$ be the group generated by the five cell marks. The two dual-isogeny images are sums of these marks. They give two independent classes in the kernel of the map from $A/3A$ to the $E$-descent image. A relation between them in $3A=\widehat\phi\phi A$ would be a relation between the original transversal classes in $F(\mathbb Q)/\phi E(\mathbb Q)$, since $\widehat\phi$ is injective on rational points here. Thus $A/3A$ has dimension at least five and the five cell marks generate rank five. The two transversal sums also give the two independent linear constraints on their $E$-descent images, so 3 and 2 are the exact dimensions on the marked subgroups.

Root numbers were calculated on all 227 grids and another 227 controls matched within 20% of $|D|$ on sign, exact 2- and 3-adic valuations with unit residues mod 8 and 9 respectively, and the residues at 7, 13, 19. Negative signs occur 96 versus 90 times, with discordances 25 versus 19 and paired $p=0.451$. Thirty direct ellrank calls, on the 15 smallest $|D|$ and their controls, hit the one-second cap. No rank upper bounds or full Selmer ranks were obtained. The class-group comparison detects structure already present with eight cubes. A ninth-cell obstruction would require an additional independent constraint. [Invariant factors](class_groups.csv) · [Paired tests](class_audit.txt) · [Ideal-root spans](ideal_spans.csv) · [Descent bounds](descent_bounds.csv) · [Exact certificates](descent_certificates.csv)

## 5. Canonical heights and integer relations — INCONCLUSIVE

For every grid I computed PARI Gram matrices at requested precisions of 45 and 90 digits for the five rational cell points, the two rational transversal points, and the five cell points with the two dual-isogeny images on $E$. All 454 group-law checks for the two sums on $E$ passed at each precision. Applying bilinearity to these exact identities gives the relations for all mixed pairings and the relations $3\hat h(R_\pi)=\hat h(\sum Z)$ and $3\langle R_\pi,R_\sigma\rangle=\langle\widehat\phi R_\pi,\widehat\phi R_\sigma\rangle$. At 90 digits the largest numerical errors in the diagonal and cross-pair checks were $1.20\times10^{-94}$ and $8.99\times10^{-95}$. The five-cell Gram determinants divided by $\log^5|D|$ range from $1.5184\times10^{-5}$ to $4.2079\times10^{-3}$. Independence of the five points is also proved by the descent computation.

The search basis was the 15 upper-triangular entries of the cell Gram matrix, with and without $\log|D|,\log S,\log r_1,\ldots,\log r_8$. Exact prime-exponent elimination found two grids with one multiplicative dependency among the log arguments. On grid 26, $32^7\cdot1458^{10}=648^{15}$. On grid 202, $14508^2\cdot20925\cdot18421^2=20274^2\cdot15717\cdot15210^2$. PARI rediscovered both log-only relations. I removed the dependent logs and reran lindep at 30 and 65 target digits. Across 227 grids, no candidate from either basis survived the precision change up to sign. The minimum normalized residual for the lower-precision candidates reevaluated on the 90-digit basis was $1.19\times10^{-33}$ for the combined basis and $1.63\times10^{-32}$ for heights alone. Fitting again at the higher precision produced smaller residuals and different coefficients. The data support no additional stable small integer relation. There is no calibrated p-value for this lattice search or a coefficient-independent exclusion bound. [Height matrices](heights.raw) · [Integer-relation vectors](height_refit.raw) · [Cross-precision audit](height_audit.csv)

## 6. The magic sum — ANOMALY

No $S$ and no $Sm$ is an integer cube in this population. At the scales involved, even the heuristic of a uniformly sampled integer within 20% of each observed magnitude gives only $6.0\times10^{-6}$ expected cube sums. The exact residue tests are more informative. Modulo 9, the $S$ counts for $0,1,2,8$ are $77,87,4,59$, giving 223/227 cubic residues including zero, versus 221.5 under the eight-cube and gap-mask local census ($p=0.508$). Modulo 37 and 67 there is a deficit after conditioning on those same masks.

| q | S passes / expected | S model p | m passes / expected | m model p |
|---:|---:|---:|---:|---:|
| 37 | 118 / 142.178 | 0.000348 | 150 / 149.262 | 0.806 |
| 67 | 94 / 124.950 | 0.0000308 | 112 / 115.073 | 0.648 |

The $S$ deficits remain after the 12-modulus Bonferroni correction for this refined model (0.00417 and 0.000370), and after retaining one grid per $P$-triple (nominal $p=0.000585$ and $0.0000198$). The mask and gap-mask models are related exploratory tests. Replication with different seed selection is needed. The exact model finds both $S$ and $m$ cubic locally at every tested modulus. For example, among all eight-known-cube base grids the $(S,m)$ pass/pass counts are 946 mod 37 and 5,566 mod 67. The two off-diagonal counts are equal at each modulus before conditioning on an ordered mask. The $S_6$ transformation swapping the two tropes preserves the other eight entries up to permutation and sign, and $-1$ is a cube. The empirical asymmetry can therefore depend on how the positive seed population was selected.

There is an exact norm identity for additive rows and columns. With $\rho$ a root of $h$,
$$
N_{\mathbb Q(\sqrt D)/\mathbb Q}\big(S(T-\rho)\big)=S h(T),\qquad
h(P_i)=\prod_jM_{ij},\quad h(Q_j)=\prod_iM_{ij}.
$$
It holds for every grid. For the six semi-magic lines, which are the transversals, the rational Hilbert-symbol test of $S$ times the line product passes on 343/1,362 lines. Of these, 232/908 are entirely known lines and 111/454 meet the hole. $S$ itself is a norm on 47/227 grids. Every number tested is positive, so the infinite place gives no obstruction. The exact identity and finite-field swap admit both cubic tropes. No universal incompatibility with nine cubes appeared. [Joint local counts](magic_sum_local.csv) · [Refined residue tests](sum_gap_mask.csv) · [Norm failures](transversal_norms.csv) · [Trope swap](../coble/NOTE.md)

## 7. Finite-field census and zeta check — ANOMALY

$X$ in the table is the projective cube-root model, the inverse image of the additive $\mathbb P^4$ under coordinate-wise cubing in $\mathbb P^8$. A projective base grid with $k$ nonzero cube cells has $3^{k-1}$ projective root lifts over the listed fields. I counted the full compact model with zeros, the nine-unit open subset, and the latter with $DS\ne0$ and the two triples of $P,Q$ each pairwise distinct. An independent affine enumeration verifies the compact counts at 7, 13, 19.

| p | Nine-unit base grids | Nine-unit root points | Root points with nine units, distinct P,Q and nonzero DS | Compact base grids | Compact root points |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 45,927 | 0 | 43 | 49,869 |
| 13 | 49 | 321,489 | 0 | 97 | 328,347 |
| 19 | 107 | 702,027 | 0 | 395 | 904,257 |
| 31 | 559 | 3,667,599 | 0 | 1,129 | 4,208,085 |
| 37 | 1,133 | 7,433,613 | 236,196 | 1,457 | 7,644,591 |

The largest intersection of three distinct translates of the unit cube set has size $0,1,1,2,3$ at these primes. Three distinct $P_i$ with three distinct $Q_j$ would give three distinct elements in such an intersection. So every nine-unit grid at 7, 13, 19 and 31 has a $P$- or $Q$-collision. Including zero cells, **every** full grid at 7 and 13 still has a collision. At 19 and 31 there are respectively 12 and 54 compact base grids with both triples distinct, all with at least one zero cell. These are exact local necessary conditions on a rational full grid. Each prime still admits local full grids.

The joint tables use the quadratic and cubic classes of $D$, the cubic class of $S$, and either the distinct cell-value count or the distinct actual root count. An exponent 0 denotes the unit cubic class. Here are several marginals in the nine-unit sample.

| p | D quadratic square/nonsquare/zero | D cubic 0/1/2/zero | S cubic 0/1/2/zero | Root lifts with nine distinct roots |
|---:|---:|---:|---:|---:|
| 7 | 1/6/0 | 0/1/6/0 | 6/1/0/0 | 0 |
| 13 | 31/18/0 | 12/31/6/0 | 36/7/6/0 | 864 |
| 19 | 49/54/4 | 42/13/48/4 | 66/19/18/4 | 2,880 |
| 31 | 175/369/15 | 108/96/340/15 | 366/78/100/15 | 173,664 |
| 37 | 481/648/4 | 540/430/159/4 | 726/202/201/4 | 599,040 |

Actual root counts account for independent choices of the three preimages of each repeated nonzero value, divided by the simultaneous $\mu_3$ action. Distinct roots can have equal cubes. The observed $S$ frequencies and low-prime degeneracy substantially differ from uniform class frequencies of $1/3$ for units. These are exhaustive counts on structured loci, so an iid significance test is inappropriate.

For the compact model, $\#X-q^4-q^3-q^2-q-1$ is approximately $103q^3$ to $110q^3$ for $q=49,121,169,289,361$, and about $122q^3$ at $q=25$. All six extension counts are given in the raw table. When $p\equiv2\bmod3$, the $\mathbb F_p$ count is exactly $p^4+p^3+p^2+p+1$ because cubing is bijective. A pure Tate count with a single weight-zero point would give $1\bmod p$ at split primes too, whereas at 13 the actual compact count is $6\bmod13$. The smooth $(3,3,3,3)$ complete-intersection template has primitive $b_4=26{,}968$ from $81[x^4](1+x)^9/(1+3x)^4-5$. It would bound the absolute residual by $26{,}968q^2$. At $q=289,361$ the residuals divided by $q^2$ are $30{,}603.4,37{,}029.1$, exceeding that template. The compact model is singular precisely where a zero $2\times2$ rectangle occurs. Indeed, Jacobian rank drops when the zero cells support a linear relation in the edge forms $P_i-Q_j$. A cycle in their bipartite graph gives such a relation, and a vanishing six-cycle forces the excluded zero grid. The nine rectangle strata have dimension one. A singular model with additional weight-six contributions, including a split-prime trace on the scale of $100q^3$, is consistent with the data.

The dictionary proves vanishing Albanese on a smooth resolution and counts 621 geometric cusps on a birational complex compactification. These results do not give the Frobenius permutation of boundary points or the contributions of exceptional fibers. The degree-one and degree-two counts constrain the local zeta functions of the counted model. They cannot identify those factors or test the geometric cusp count. [Full counts](finite_totals.csv) · [Joint cell census](finite_cells.csv) · [Joint root census](finite_roots.csv) · [Singular loci](finite_singular.csv) · [Extension fields](finite_extensions.csv) · [Dictionary](../coble/dictionary/REPORT.md)

## Reproduction

Run in this directory with `GP` set to the existing PARI/GP executable. The class log keeps the completed prefix from a wall-clock-bounded run, so its length can vary by machine. The other tables use the full declared inputs. All computations use one GP thread and local low-priority processes.

```sh
GP=gp
nice -n 19 python3 -B data.py
nice -n 19 python3 -B residues.py > residues.txt
nice -n 19 python3 -B pari.py
nice -n 19 "$GP" -fq arithmetic.gp > arithmetic.raw 2> arithmetic.err
nice -n 19 "$GP" -fq heights.gp > heights.raw 2> heights.err
nice -n 19 python3 -B extras.py > extras.txt
nice -n 19 python3 -B diagnostics.py > diagnostics.txt
nice -n 19 python3 -B pari.py classes
nice -n 19 timeout 130 "$GP" -fq classes.gp > classes.raw 2> classes.err
nice -n 19 python3 -B pari.py mirrored
nice -n 19 timeout 80 "$GP" -fq mirrored_ideals.gp > mirrored_ideals.raw 2> mirrored_ideals.err
nice -n 19 python3 -B class_audit.py > class_audit.txt
nice -n 19 python3 -B height_audit.py prepare
nice -n 19 "$GP" -fq height_refit.gp > height_refit.raw 2> height_refit.err
nice -n 19 python3 -B height_audit.py > height_audit.txt
```
