# The last three sextic classes: a modulo-72 profile for all nine cells

**PROVEN.** A positive distinct square with `|d| ≤ 200` must satisfy one of the following four alternatives. Here $Z$ is the largest of the nine positive **cube roots**. Rows may be permuted and the grid transposed. Each displayed entry is the residue of the rational elliptic-curve point attached to a cell, modulo $72E_d(\mathbb Q)$, for $E_d:y^2=x^3+16d$. Each of the three entries represents an entire constant row.

| Status | Class | Three row residues | Necessary size |
|---|---:|---|---:|
| PROVEN | 68, zero axis | $O,R,-R$ | $Z>10^{438}$ |
| PROVEN | 68, no zero axis | $(-2B,-2A,-A-B)$, or its negative | $Z>10^{413}$ |
| PROVEN | 181 | $O,R,-R$ | $Z>10^{2453}$ |
| PROVEN | 199 | $O,R,-R$ | $Z>10^{4850}$ |

**PROVEN.** All six lines for 68 must have direction 4 and cubic field $y^3-6y-10$. In particular the mixed case is excluded. In 199 every physical line point over the cubic field is divisible by 7 modulo rational torsion. Its primitive 7-adic direction depends on whether $R$ is even. The basis, the precise choices for $R$, and the all-depth condition are given below.

**OPEN.** The three classes themselves remain open. The table gives the complete output of the specified finite cell sieve. Realization by nine distinct positive cubes is a further condition. The repeated residue configurations explain why the finite sieve stops here.

## 1. Removing direction 2 from 68

**PROVEN (refereed inputs).** For 68 the cell descent takes values in a plane over `F_3`. All six lines are scalene, the row and column sums are zero, and only directions 2 and 4 survive. The class of cell $(i,j)$ is $c+i\alpha-j\beta$. Each of the three lines in one parity has direction $\langle\alpha-\beta\rangle$, and each of the other three has direction $\langle\alpha+\beta\rangle$. If the two directions differ, the two slopes are independent. The nine cells then exhaust the plane once, including its zero. If the two directions coincide, exactly one slope is zero, since two nonzero dependent slopes agree up to sign and would give a nonscalene parity. Thus the classes in this case fill three constant axes. [Line classes, §2](../lines/REPORT.md) · [Shape theorem](../shapes/REPORT.md) · [Two surviving directions and review](../zerorow-review/REVIEW.md)

**PROVEN (all six in direction 2).** Opposite parities share a mark and have inequivalent positive coefficient triples. At 463 the rank-one paired certificate in direction 2 removes all 216 matching entries. The referee observed that *every* admissible regular arm there passes the local trace-root filter, so this applies to any shared mark. There are no admissible singular disks at 463. This excludes the all-2 assignment without requiring a global zero axis. [Distinct-line theorem, §6](../zerorow/REPORT.md) · [Paired proof and referee observation O1](../zerorow2-review/REVIEW.md) · [Replayed rows for 68 and −23](rankone.txt)

**PROVEN (mixed assignment).** At 373 **no direction-2 line of class 68 can contain a globally zero mark**. The cubic field of direction 2 splits completely. The reduction of its rank-one witness has order 129 modulo diagonal rational torsion, equal to the residue-group exponent. The maximal-exponent lemma therefore enumerates the relative index modulo 129 without a basis-index assumption. Up to sign the regular indices in the sextic class are
$$
 1,4,7,10,11,14,16,19,29,34,37,41 .
$$
There are no double collisions. The logarithm digits of the witness are $(150,363,233)$ up to common scalar. The refereed Vandermonde digit rejects all triple collisions. For each regular index the certificate gives one normalized triple and the three root flags for $t^3-3ut-l$. **All 36 flags vanish.** The other sixth-root normalizations multiply $u,l,t$ by $k^2,k^3,k$, respectively. Torsion and inversion permute the arms. A rational root of this monic integral-at-373 polynomial would reduce to a root. Every cell in a mixed grid belongs to one of the three direction-2 lines, in particular its unique global zero cell. This is the contradiction. [Witness and sieve lemmas, §§1–3](../zerorow/REPORT.md) · [Enumeration and digits](mixed.txt) · [Replay](mixed.gp)

## 2. A cell sieve with all three marks retained

**PROVEN (coordinates).** The following $A,B$ are a full torsion-free basis of $E_d(\mathbb Q)$. The rank-two inputs and the isogeny images are refereed. The finite reductions certify independence and the saturation primes needed in the sieve. Section 4 also certifies the full basis. Cell indices here always refer to this rational curve. Section 5 uses different coordinates on the Fermat curve over a cubic field. [Rational witnesses](../shapes/points.tsv) · [Ranks and images review](../zerorow-review/REVIEW.md) · [Finite saturation witnesses](saturation.txt)

| $d$ | $A$ | $B$ | Cell class of $iA+jB$ |
|---:|---|---|---|
| 68 | $(-8,24)$ | $(16,72)$ | $(i,j)\bmod3$ |
| 181 | $(12,68)$ | $(220/9,3572/27)$ | $i-j\bmod3$ |
| 199 | $(249/4,3955/8)$ | $(2041/225,211589/3375)$ | $i-j\bmod3$ |

**CHECKED / PROVEN.** In 181 and 199 the nontrivial classes of $A,B$ cancel. In 68 the fourth direction is the span of $(1,-1)$. These statements use the input ordering of the rational Kummer representatives $y+\sqrt{16d}$. They are also checked directly by the rational trace cubics in the replay. For 68 every direction-4 line has its three cell classes in one coset $i+j=c\bmod3$, once each. In a square $c$ is common to the entire grid by §1. We can negate all the points to identify $c=2$ with $c=1$. This symmetry is used in the sieve and the sign is restored in the conclusion. [Direction construction](../zerorow/fields.py) · [Exact trace tests](kummer.txt)

**PROVEN (ordinary cells).** Label a line by normalized rational coefficients $a,b,c$ with $D(a,b,c)=d$. Its three marks have coordinates $x_a=4bc, y_a=4(a^3-b^3-c^3)$ and their cyclic permutations. At a good $p>3$, if all three points are integral then $a,b,c$ are integral by $y_a+y_b=-8c^3$. The complete finite list is obtained by choosing $a,b\bmod p$ and solving
$$
 c^3=a^3+b^3 \pm\sqrt{d+4a^3b^3}.
$$
Zero and repeated coefficients and repeated points are allowed in the reduction. Retain the three signed marks together. [Mark identities, §6](../zerorow/REPORT.md) · [Finite implementation](local.cpp)

**PROVEN (poles).** Exactly two poles cannot occur. In $y_a y_b+y_b y_c+y_c y_a=-16d$ the product of those two ordinates would have uniquely minimal valuation. For one pole the two finite points reduce to $S,-[\zeta]S$ for some cube root of unity in the residue field, with $[\zeta]\,(x,y)=(\zeta x,y)$. This includes $x=0$. The local packet theorem proves the stronger depth statement. For three poles keep $(O,O,O)$ unless the fixed cubic field is unramified inert. At such an inert prime every formal point is divisible by three locally and hence has zero local isogeny class. The difference of any two cell classes would then vanish locally, so its trace cubic would have a rational local root. This contradicts inertness of the line field. We invoke this deletion only when its monic defining polynomial is irreducible modulo $p$. These cases cover ordinary and tangent lines at arbitrary denominator depth. No other pole configuration is deleted. [Local packet theorem, §1](../packet/REPORT.md) · [Difference-field identity, §1](../lines/REPORT.md) · [Identification of each cubic direction](../zerorow/REPORT.md)

**PROVEN (finite quotient).** Let $H=\langle\bar A,\bar B\rangle$ in $E_d(\mathbb F_p)$. At modulus $m$ a candidate cell of indices $i,j\bmod m$ has reduction in precisely the coset $i\bar A+j\bar B+mH$ as its integer lifts vary. Admit the ordered triple if the ordinary or pole list contains three corresponding cosets in some order. A global packet passes every projection. Even without the full-basis argument, each prime used has group order supported on $2,3,5,7,11,13$, and the index of the witness subgroup is coprime to all six. For each such $q$, every projective combination of $A,B\bmod q$ has a reduction where multiplication by the residue-group exponent divided by $q$ is nonzero. A $q$-multiple could not do that. [Saturation replay](saturation.gp) · [Field arithmetic](local.cpp)

**CHECKED / PROVEN (exhaustion).** Start at 12 with all ordered triples in the indicated three global classes, lift *every* retained triple to 36 and then to 72, and intersect with the finite quotients at the listed primes for each stage. The following are complete survivor counts. The verifier checks equality of the final *sets* to the formulas in §3. It prints each auxiliary prime and the cardinality after that intersection. It uses no height cutoff. [Prime schedule and verifier](certify.py) · [Full intersection transcript](certificate.txt)

| Class and coset | Mod 12 | Mod 36 | Mod 72 |
|---|---:|---:|---:|
| 68, $c=0$ | 18 | 144 | 576 |
| 68, $c=1$ | 6 | 1 | 1 |
| 181 | 62 | 432 | 1,728 |
| 199 | 54 | 432 | 1,728 |

## 3. From a packet to the whole square

**PROVEN.** Fix the orientation of the three constant class rows, transposing if necessary. For each zero-axis case the complete packet set is $(O,R,-R)$ modulo 72. In 181 and 199, $R=iA+jB$ ranges over exactly $i-j=1\bmod3$. In 68, $R$ ranges over exactly $(i,j)=(1,2)\bmod3$. For $d=68,c=1$, in the order $i=0,1,2\bmod3$, the single ordered packet is $(-2B,-2A,-A-B)$. The ordering uses global descent classes throughout.

**PROVEN.** At a zero axis, a column-$j$ mark of row 1 is the negative of *each* row-2 mark outside column $j$, since each such pair belongs to a transversal. These six incidences form a connected cycle. Thus $R$ is the same in all three columns. In the nonzero coset each residue is already fixed by its row's global class. Conversely each displayed row-constant array passes every projected packet test on all six transversals, with the same signed values at their nine intersections. This proves completeness for the stated sieve, including the mixed-direction exclusion of §1. [Six-line and incidence identities](../zerorow/REPORT.md) · [Exact packet sets](certificate.txt)

**PROVEN (why copies persist).** For any rational $R$ in the indicated difference class, the boundary triple $(O,R,-R)$ passes the unprojected cell reduction rule at *every* good $p>3$. If $R$ is affine after reduction, use the one-pole rule with $\zeta=1$. If it reduces to $O$, its local descent vanishes, so its direction field cannot be inert, and the all-pole rule admits it. Row-constant copies then pass the six tests together at any index modulus. The nonzero coset in 68 has an actual signed packet giving its three residues, as shown below. This accounts for a specific obstruction to excluding these classes with the basic cell sieve alone.

## 4. Heights and the bounded rational search

**PROVEN (height normalization).** Write $k=16d, t=x^3/k$. With the absolute canonical height, $\hat h(P)=\tfrac12 h(x(P))+O_d(1)$, the uniform estimate is
$$
 h(t)/6-0.62\le\hat h(P)\le h(t)/6+0.37.
$$
It follows from duplication $(U:V)\mapsto(U(U-8V)^3:64V(U+V)^3)$, whose gcd on a primitive input divides $2^6 3^6$ and whose unreduced height factor lies between $(7/8)^3$ and $729$ times $\max(|U|,|V|)^4$. Iterating four exact duplications divides the final height error by 256. [Explicit height estimate and elementary proof, §2](../packing/REPORT.md) · [Integer bounds](heights.py)

**CHECKED / PROVEN.** For the three classes respectively let $L=0.22,0.93,2.8$. Every nonzero rational point has height $>L$. Indeed $\hat h\le L$ would give $\exp h(t)\le 2^m$ with $m=8,14,30$, respectively. For $x=a/b^2$ in lowest terms the numerator and denominator of $t=a^3/(kb^6)$ cancel by a factor dividing $k$. Enumerate $b^6\le 2^m, |a|^3\le k2^m$, checking the actual height cutoff on $t$ and whether $a^3+kb^6$ is square. The counts of candidate abscissae are 4, 1, 1. Four duplications rule out $\hat h\le L$ in every case. The height code bounds logarithms with integer bit lengths and rational upper and lower bounds on $\log 2$. [Enumeration](heights.py) · [Lower bounds](heights.txt)

**PROVEN.** Put $a=\hat h(A), b=\hat h(B), h=\langle A,B\rangle$. The same exact intervals give $(a+b)/4<L, a<b<4a, 2|h|<a$. As the rank is two and $A,B$ are independent, every coset of their lattice has a representative of height at most $(a+b)/4$. To see this, independently round its two real coefficients up or down with probabilities giving mean rounding error zero. The expected squared length of the error is at most $(a+b)/4$, the mixed term having expectation zero. The lower bound forces this representative to be $O$. This proves the full-basis assertion. A point outside $O,\pm A$ has height at least $b$: for $|n|=1$, $a m^2+2hmn+bn^2\ge b$; for $|n|\ge2$, completing the square gives $n^2(b-h^2/a)>b$; for $n=0, |m|\ge2$, use $4a>b$. Lower bounds on $b$ are $0.39,2.18,4.31$, respectively. [Height certificate](heights.txt)

**PROVEN (grid bounds).** For raw positive cell roots at most $Z$, the raw line coefficients are at most $Z^2$, $t=4b_0^3c_0^3/D$, and $|D|\le3Z^{12}$. Hence $\hat h\le 2\log Z+0.61$ for every cell. The three points on one physical axis have distinct ordinates: for two cells of cube values $A_0,B_0$ the unscaled trace difference is $2T(B_0-A_0)$, with $T$ the third value on the same axis. In a zero row the three points are $72Q_i$ with three distinct nonzero $Q_i$. At least one $Q_i$ lies outside $\pm A$, giving the three zero-row bounds in the opening table. In the nonzero coset take the row of $S=\pm2B$. Here $x(S)=-32/9<0$, while all physical $x>0$. The three distinct $(P_i-S)/72$ are again nonzero. At least one has height $\ge b>0.39$. The height norm triangle inequality gives $\sqrt{\hat h(P_i)}>72\sqrt{0.39}-1.26$, since $\hat h(S)<1.26^2$. This gives $Z>10^{413}$. [Physical marks and size bounds](../packing/REPORT.md) · [Axis identity](../shapes/REPORT.md) · [Outward-rounded results](heights.txt)

**PROVEN (single signed lines).** For a primitive integral representative with $H=\max(|a_0|,|b_0|,|c_0|)$, $|D|\le 9H^6$ and $\hat h\le\log H+0.74$ on every mark. For 181 and 199 every scalene nonzero-coefficient line in the sextic class has all three global cell classes, hence a nonzero mark in $72E_d(\mathbb Q)$ above the zero class. It follows that $H>10^{2093},10^{6302}$, respectively. For 68 in direction 4 this bound is $H>10^{494}$ in the zero coset. In either nonzero coset the signed primitive line $(-9,-8,1)$, with scale 3, gives the three small representatives up to signs and permutation. Each has height below $1.26^2$. Any different projective line must change a mark, since $a^3=-(y_b+y_c)/8$ reconstructs the coefficient. Its changed mark differs from the small representative by a nonzero $72Q$. Thus every other such signed line has $H>10^{458}$. Here nonzero coefficients ensure the marks are finite with nonzero abscissa, even when signs vary. [Exact signed packet and primitive height bounds](heights.txt)

**CHECKED.** An independent direct search through $H=200$ gives exactly two nonzero-coefficient, scalene primitive projective lines among the three classes. Both have $d=68$. The lines $(2,1,-1)$ of direction 2 and $(-9,-8,1)/3$ of direction 4 share the exact normalized mark $(u,l)=(-1,8)$. Their cell point is $(-4,32)$. The negative product $u$ precludes a positive grid. No same-field pair was found. The preceding height proof excludes any distinct pair of direction-4 lines with both heights at most $10^{458}$. Direct enumeration · [Exact hits](search.txt) · [Reference fields for both signed lines](../zerorow-review/linesearch.txt)

## 5. The six flex disks at 7

**PROVEN (refereed inputs).** For 181 and 199 the cubic field at 7 has splitting type $1+2$. All three conjugates of every physical line point reduce to the same flex. Write its free coordinates as $(i,j)$ in the *cubic-field* pair in the point catalogue. These belong to $\mathbb Z_{(7)}$ and $\mathbb Z_{(3)}$. For both classes $i=0\bmod3$. The respective flex conditions are $j=4i\bmod7$ and $j=i\bmod7$. [Saturation, coordinate conventions and flex proof, §4](../zerorow2/REPORT.md) · [Referee check](../zerorow2-review/REVIEW.md) · [Point coordinates](../zerorow2/points.csv)

**PROVEN (discriminant at every depth).** Take $w^2=-1$ in the unramified quadratic extension of $\mathbb Q_7$. The three elliptic logarithms of a line point have the form
$$
  (r,-r/2+sw,-r/2-sw).
$$
Here $r,s$ are the corresponding linear forms in $i,j$, defined using the ordered embeddings in the certificate. Trace vanishes. The unit common multiplier induced by a change of flex chart has no effect on a sixth-power test. Up to sixth powers the discriminant of the primitive line in the flex disk equals
$$
  \Delta(r,s)=\frac{4s^2}{27}\left(\frac{9r^2}{4}+s^2\right)^2 .
$$
Indeed this is $-1/27$ times the squared Vandermonde of the three logarithms. After a monomial flex change, the primitive line has the chart $X+B+Ct=0$ of the refereed digit argument, with $B\equiv1,\ C\equiv0\bmod7$. The coordinates $t_i$ of its intersection differ from the logarithm parameters by the same locally analytic change with unit linear coefficient. For *each pair*, the difference quotient has the same unit residue as that linear coefficient, even if the two parameters agree to greater depth than the third. For precision, the formal parameter $z=-X_{\mathrm W}/Y_{\mathrm W}$ has an integral invariant differential with unit constant coefficient. Its integrated series has coefficient of degree $n$ in $n^{-1}\mathbb Z_7$. On $7\mathcal O$, the difference quotient of each higher term is divisible by 7 since $n-1-v_7(n)\ge1$ for $n\ge2$. The plane parameter is an integral series in $z$ with unit derivative. The leading coefficient of the cubic in $t$ is $1-C^3\equiv1$. Principal units are sixth powers. The discriminant identity and these pairwise quotients prove the displayed test even when the first two quadratic digits coincide. Physical conjugates are distinct, so $s\ne0$. [Refereed chart and Vandermonde identity, §3](../zerorow/REPORT.md)

**CHECKED / PROVEN.** Both basis logarithms have minimum valuation 1. In coordinates $(r/7,s/7)\bmod7$ their columns are $(3,6),(5,0)$ for 181 and $(4,5),(6,1)$ for 199. Both matrices are invertible. Define $(i_0:j_0)$ by dividing $(i,j)$ by their largest common 7-adic power and reducing projectively. When the normalized $s$-digit is nonzero, the complete sextic test is $\Delta(i_0,j_0)=d\bmod7$, where the corresponding matrix is applied before evaluating $\Delta$. The following lists all surviving projective directions. [All eight directions per field](seven.txt) · [Logarithm calculation](seven.gp)

| $d$ | Three different leading digits | Two equal leading digits |
|---:|---|---|
| 181 | $(2:1),(6:1)$ | $(0:1)$ |
| 199 | $(2:1)$ | $(4:1)$ |

**PROVEN.** In the last column $r\ne0$ and $m=v_7(s/r)>0$. The exact additional conditions are $3\mid m$ and
$$
  7^{-m}s/r\equiv \pm1 \pmod7 \quad(d=181),\qquad
  7^{-m}s/r\equiv \pm2 \pmod7 \quad(d=199).
$$
Indeed $\Delta(r,s)/r^6$ has valuation $2m$ and leading unit $6(7^{-m}s/r)^2\bmod7$. The two columns give the full discriminant predicate *inside a trace-zero triple-flex disk*. For 199 the old reduction condition $j=i\bmod7$ would give $(1:1)$ if the coordinates were primitive at 7. That slope is absent. Thus every physical line satisfies $7\mid i,j$. The exact curve calculation also finds the wrong unit 5 for the small test point $(3,3)$, and the admissible unit 3 for $(21,-14)$. [Thirteen exact line computations independent of the logarithm routine](seven-check.txt)

**PROVEN (link to all nine cells for 199).** In the three-different-digit case let $e=\min(v_7(r),v_7(s))$. The primitive coefficient valuations are $0,0,\ge2e$ after the flex change, up to permutation. In fact the linear coefficient of $1+t^3-(B+Ct)^3$ is $-3B^2 C$, and the elementary symmetric sum of the pairs of roots has valuation at least $2e$. Dividing the primitive coefficients by the scale of valuation $e$ leaves exactly one pole among the three cell points. In the two-equal-digit case, the pair sum of the leading digits $r',-r'/2,-r'/2$ is $-3r'^2/4\ne0\bmod7$. Thus the third primitive coefficient has valuation exactly $2e$, while the scale has valuation $e+m/3$. All three cell points are poles. The flex change only permutes coefficients and multiplies them by units.

**PROVEN.** On $E_{199}(\mathbb F_7)$ the three affine points are $(1,0),(2,0),(4,0)$. The rational basis reduces to $(1,0),(4,0)$, so a rational point reduces to $O$ exactly when it is even. By §3 every one of the six packets therefore has the **same branch**:

- If $R$ is even, all nine cell points are poles at 7. All six primitive Fermat directions are $(4:1)$, with the deeper congruence above.
- If $R$ is odd, precisely the three zero-row points are poles. All six primitive Fermat directions are $(2:1)$. The two finite marks in each line reduce to the same affine 2-torsion point, since $R=-R$ in the residue group. Their nonzero abscissae are proportional to the two unit primitive coefficients times a common factor. Equality forces the ratio of those unit coefficients to reduce to 1. The primitive line therefore reduces to a coordinate permutation of $X+Y=0$, tangent at a rational 3-torsion flex. At the degree-one embedding the reduction of the second Fermat witness is $(0,3)$ on $Y^2=X^3-432$, outside the rational torsion subgroup $\{O,(5,\pm1)\}$. The first witness contribution is killed by $3\mid i$ since the residue group has exponent 3. Thus $3\mid j$ as well. In this branch $21\mid i,j$ for every line. [Degree-one reduction](flex.txt) · [Refereed Fermat torsion and saturated indices](../zerorow2/REPORT.md)

## 6. Controls and replay

**CHECKED.** The 400 eight-cube pairs passed 4,185 shared-mark projections at eleven primes. Across both lines there were 8,293 ordinary and 77 one-pole reductions. For 3,613 ordinary instances at $p\le19$, a separate brute-force enumeration of all unordered finite coefficient triples retained the actual packet. There were no all-pole instances at those good primes in these controls. Two synthetic rational lines at 7 supply that missing check: both have three poles, discriminant valuation 12, unit respectively 6 and 3, and independently computed cubic-field splitting $1+2$. The original control pairs use different cubic fields. The global small-rank restriction has no instance among them. On the known rank-one class $-23$ at 151, the independent paired computation removed all 216 raw matches, as it did in direction 2 of 68 at 463. [Real control checks](controls.txt) · [All-pole checks](control-fields.txt) · [Rank-one comparisons](rankone.txt) · [Refereed control scope](../zerorow2-review/REVIEW.md)

**CHECKED.** The following single-core command replays and compares each certificate, including the prime schedules, full-set equality, saturation and height bounds. Run from this directory. The sole compiler output used by the verifier is built inside a temporary directory here. The proofs use the refereed rank bounds and no GRH, parity conjecture, BSD or numerical rank assumption. [Verifier](verify.py) · [Replay transcript](replay.txt)

~~~sh
nice -n 19 python3 -B verify.py "$GP"
~~~

**OPEN (next step).** For 199, incorporate the first nonzero 7-adic differences between cells in each repeated row into the sieve. Start in the odd-$R$ branch, where the three zero cells are the only poles and all six line indices are multiples of 21. For each of the six packets the depth theorem constrains the sum of its two finite marks to three times the pole depth after the appropriate cube-root action. Comparing these six conditions around the common row cycle tests whether the first nonzero row differences can coexist. This addresses distinctness at the boundary configurations which survive every basic cell-reduction sieve.
