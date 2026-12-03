# Full zero axes in a cube grid

> Earlier project report included for the definitions and inputs it supplies to the later reviewed proofs. See the [result guide](../../README.md) for the later rank and class bounds.

**PROVEN.** Each row and column of a positive distinct rational cube grid has three distinct arm norms $u$. A full zero axis therefore needs three distinct signed conductor divisors. This rules it out when the conductor is $1,p,p^2$, for positive $D=f^2D_0$ with $f\le27D_0$, and under the prime-by-prime tests below. It also gives a sharper rank-one obstruction on the sixth-power-free model. [Preceding shape theorem](../shapes/REPORT.md)

**PROVEN.** In dimension one, a split valuation defect forces a unit zero row and six roots divisible by the defect prime, with $v_p(D)\ge8$. At 3 it forces $v_3(D)\ge16$. The opposite descent at a defect prime is governed by relative root phases at $p\equiv1\pmod3$, and by one exact valuation comparison at 3. If the opposite image is zero and 3 is a defect prime, then $v_3(D)\ge26$, with the sharper minimum 34 when $v_3(D)\equiv4\pmod6$.

**OPEN.** The full zero axis remains unresolved. In the range $|d|\le200$, 151 sextic classes pass the unconditional filters. If the full zero axis is excluded, the certified isogeny images leave just $d=68,117$.

## 1. Three distinct norms and the conductor

**PROVEN.** In a fixed row write its three cells as $A,B,T$ and its shifts to the other two rows as $x,y$. Let $U=ABT$. The arm formula gives
$$
 u_A^3=U\frac{(A+x)(A+y)}{A},\qquad
 u_B^3-u_A^3=U(B-A)\left(1-\frac{xy}{AB}\right).
$$
For different cells, equal norms force $xy=AB$. The identity $A+x=(x/B)(B+y)$ now makes $x/B$ a rational cube, since both cells are nonzero cubes. Thus $x$ is a nonzero rational cube, and $A+x$ is a nonzero cube equal to the sum of two nonzero rational cubes. Fermat at exponent three excludes this, including when a shift is negative. The proof uses only the specific cube cells in the identities and their nonvanishing. Transposition proves the column assertion. Opposite ordinates on one axis would give equal norms, so they are excluded too. [Arm formulas](../packing/REPORT.md#2-explicit-heights-exact-slope-denominators-and-rank-five) · [Fermat and the scalene criterion](../lines/REPORT.md#1-the-line-cubic-and-scalene-criterion)

**PROVEN.** Let $D_0$ be the field discriminant, with $D_0=1$ if split, and $D=f^2D_0\ne0$. For a zero mark, put $n=t^2-u$ as in the trace test. Its cube root generates an integral order of discriminant $D/n^2$, so $|n|\mid f$. The same index argument applies in the split maximal order $\mathbb Z\times\mathbb Z$. The equations for each signed divisor are
$$
 3u=n-D/n^2,\qquad 3t^2=4n-D/n^2,\qquad L=t(n-2u).
$$
On a full zero axis all three $n$'s differ because a signed $n$ determines $u$. Fewer than three signed divisors giving a positive integer $u$ and an integer square $t^2$ therefore preclude the axis. Requiring the actual ordinate gives an exact per-cell test. For $D<0$, each zero requires $4u\ge |D_0|(f/|n|)^2$. [Trace test and integral orders](../shapes/REPORT.md#2-simultaneous-zero-traces)

**PROVEN.** If $D>0$, then $n^3>D$, hence $n>0$. With $k=f/n$, this becomes $k^3<f/D_0$. Three admissible $n$'s require $f>k_3^3D_0\ge27D_0$, where $k_3$ is the third smallest positive divisor of $f$. The inequality is strict. The bound $3u\le f-D_0$ holds at each zero separately.

**PROVEN.** For either sign, use the second square equation. For $a=v_p(n)$, $d_p=v_p(D)$, define
$$
 A_p=a+2\mathbf 1_{p=2},\qquad B_p=d_p-2a.
$$
Require $0\le a\le v_p(f)$ and $B_p\ge0$. If $A_p\ne B_p$, then $\min(A_p,B_p)-\mathbf1_{p=3}$ is nonnegative and even. When they agree, cancellation can raise the valuation. For $p\ge5$, $3a<d_p$ needs $a$ even, and $3a>d_p$ needs $d_p$ even. If $3\nmid f$, each remaining absolute divisor supports at most one sign by $D\equiv n^3\pmod3$. A product of fewer than three admissible exponent counts then excludes an axis.

**PROVEN.** Concretely, $f=1,p,p^2$ excludes a full zero axis. For $p\ge5$ and $f=p^2$, respectively $d_p=4,5$ leave only $a\in\{0,2\}$ or $a=0$. The wild-prime discriminant sieve precludes $f=3,9$, and precludes $f=2$. For $f=4$, $v_2(D)=6,7$ leaves only $a\in\{0,2\}$ or $a=0$. More generally when actual $D$ is sixth-power-free, $v_2(D)=0$, $v_3(D)\le1$, and only primes with $d_p\in\{2,3,4\}$ can contribute a nontrivial choice of $a$. At most one such prime suffices for exclusion. [Wild-prime discriminant sieve](../ranksieve/REPORT.md#2-local-image-and-lifting)

## 2. Simultaneous equations and fixed-discriminant reconstruction

**PROVEN.** Take the zero row to be row 0, translate $P_0=0$, and write $A_j=a_j^3=-Q_j$, $x=P_1$, $y=P_2$. Let $U=\prod_j A_j$, $r_j=\prod_{k\ne j}a_k$, $\Sigma=\sum_{j<k} A_j A_k$, $G=xy-\Sigma$, and $s^2=D$. Then
$$
 h(T)=ST^2-GT+U,\qquad D=G^2-4SU,\qquad
 \xi_j^3=r_j^3+\kappa,\qquad \kappa=(G+s)/2 .
$$
Thus $\xi_j^3-\xi_k^3=r_j^3-r_k^3$ and $\kappa\bar\kappa=SU$. Factoring each difference over $K(\omega)$ gives the product of $\xi_j-\omega^h\xi_k$ for $h=0,1,2$. Its rational value is $A_l(A_k-A_j)$, where $l$ is the third index. These are simultaneous cubic-difference representations of two prescribed rational quantities.

**PROVEN.** The third cell root $a_l$ divides both $u_{0j}$ and $u_{0k}$. Subtracting the two conductor equations $D=n_j^3-3u_{0j}n_j^2$ gives $a_l\mid n_j^3-n_k^3$. For $p\mid a_l$, $p\nmid D$ and $p\equiv2\pmod3$, both $n$'s are units and the quadratic factor of this difference is a unit. Thus $p^{v_p(a_l)}\mid n_j-n_k$ at such primes.

**PROVEN.** There is an explicit off-axis cube root. Put $\rho=\kappa/S$, $w_j=\prod_i c_{ij}$, $v_{ij}=w_j/c_{ij}$, $\eta_j=\xi_j/v_{0j}$, and $\gamma_i=(P_i-\rho)/(P_0-\rho)$. The offset and product identities give
$$
 z_{ij}=\gamma_i(\eta_j v_{ij})^3,\qquad
 \gamma_1\gamma_2=(\eta_0\eta_1\eta_2)^{-3},\qquad
 z_{1j}z_{2j}=\left(\frac{\eta_j^2 a_j^2 c_{1j}c_{2j}}{\eta_0\eta_1\eta_2}\right)^3 .
$$
In each of rows 1 and 2, the quotient $z_{ij}/z_{ik}$ has cube root $\eta_j v_{ij}/(\eta_k v_{ik})$. These identities follow from the three trace roots and the cube grid identities. The nontrivial opposite classes in these rows follow from scaleneness. [Offset quotient](../kill/REPORT.md#1-the-nine-points) · [Shapes](../shapes/REPORT.md#1-opposite-parities-cannot-both-be-isosceles)

**PROVEN.** The matrix of values $(r_j^3,\xi_j^3,\bar\xi_j^3)$ in rows is an additive cube grid over $K$, or a rational grid in the split case if the two components are used as separate rows. Its shifts are $\kappa,\bar\kappa$, its transversal sum is $xy$, and its discriminant is $U^2(x-y)^2$. Indeed its base row has product $U^2$ and sum of pair products $U\sum_j A_j$. The new $G$ equals $U(x+y)$, and a second application at the marked row returns the original grid scaled by $U$, up to swapping the other two rows. The first transformation can change the sign chamber or base field. The composition provides no strictly decreasing invariant on an orbit.

**PROVEN.** The following finite test at a fixed integer $D\ne0$ is necessary and sufficient for a full zero row. Enumerate the signed divisors with their positive norms and ordinates $\pm t(n-2u)$. Choose three marks with pairwise distinct norms and strictly ordered ordinates. For the first two, require $T\mid (L_A-L_B)/2$ and $T$ a positive cube. Solve $B-A=(L_A-L_B)/(2T)$ in positive cubes by factoring the difference of cubes. With the base row determined, compute
$$
 G=L_A-2BT,\qquad S=(G^2-D)/(4ABT),\qquad
 xy=G+AB+AT+BT,\qquad x+y=S-A-B-T .
$$
Require integral shifts from this sum and product, verify all nine cells are distinct positive cubes, and check all three marked ordinates against the selected traces. Necessity follows from the row formulas. Sufficiency uses these formulas and $D=L^2-4u^3$, so the verified trace data certify the zero row. Applying it at unbounded $D=dv^6$ would require a separate bound on $v$. [Earlier pair reconstruction](../shapes/REPORT.md#2-simultaneous-zero-traces)

## 3. Defects and the opposite descent

**PROVEN.** Use a primitive integral root grid. Suppose it has a full zero row and some prime $p$ detects the nonzero line by a split valuation. Put $e=v_p(s)$. In one branch the outside rows have valuations $e$ and $3v_p(u)-e>e$ in the same order in every column, since their two nonzero opposite residues distinguish the branches. Necessarily $3\nmid e$. If $h=v_p(x-y)$, the column trace difference gives $e=h+3v_p(a_j)$. Thus the zero row root valuation is constant $r$. Since $3\nmid h$, the two other roots in column $j$ have a common valuation $b_j$ with $3b_j<h$. Set $B=b_0+b_1+b_2$. The zero row arm norms have valuations $2r+2b_j$, the two other rows $B+r$. Comparing zero and defective marks gives
$$
 3(2r+2\max b_j)<2e<3(B+r).
$$
It implies $B>r+2\max b_j$ and hence $b_j>0$ for all $j$. Primitivity gives $r=0$. In particular $p$ divides all six outside roots and none of the zero row roots, and
$$
 3\max b_j<e<\tfrac32 B,\qquad v_p(D)=2e\ge8. \tag{1}
$$
These conditions refine the tangency requirement $D\equiv(b_{ij}-e_{ij})^2\pmod{M_{ij}}$, where $b_{ij},e_{ij}$ are the products of the two cell values in the row and column arms. An individual defect below the bound excludes a full zero axis. When $D>0$ is square, a defect is necessary. For an imaginary $K\ne\mathbb Q(\omega)$ with trivial 3-class group the same necessity follows from the cube-unit and ideal tests. The Eisenstein case uses the prior phase exclusion. In these cases actual sixth-power-free $D$ excludes a full zero axis. A real nonsplit field can also have a nontrivial unit class. [Split valuation proof](../shapes/REPORT.md#3-valuations-and-residue-tests) · [Tangency](../uniform/REPORT.md#1-defect-primes-are-tangency-primes) · Units and ideals

**PROVEN.** On a transversal whose zero-row cell is in column $j$, label the opposite root products $a,b,c$ so $a$ uses the two nonzero rows. Then $v_p(a)=B-b_j$ and $v_p(b)=v_p(c)=b_j$. The discriminant identity and (1) imply $v_p(b^3-c^3)=e$: the term $4a^3b^3$ has valuation $>2e$ and $v_p(a^3)>e$. Write $H=a^2+b^2+c^2+ab+bc+ca$, $N=(a+b+c)H-abc$. The opposite mark is $R=(12H,-36N)$ and has trace test $3w^3-3Hw+N=0$. [Opposite isogeny](../kill/REPORT.md#3-integral-preimages-of-all-six-transversal-sums) · [Trace test](../ranksieve/REPORT.md#two-descent-images)

**PROVEN.** For $p\ge5$, $p\equiv1\pmod3$, the opposite mark has a valuation defect exactly when $b/c\not\equiv1\pmod p$ after removing their common valuation. If the phases agree, $v_p(H)=2b_j$. If they differ, $v_p(b^2+bc+c^2)=e-b_j>2e/3$, while $v_p(a(b+c))\ge B>2e/3$ and $v_p(a^2)>2e/3$. Thus $3v_p(H)>2e$ exactly on the latter branch, and $-3D$ is locally square. For all six $R$'s to have no valuation defect, the three zero-row root residues must agree and $p^{-b_j}c_{1j}\equiv p^{-b_j}c_{2j}\pmod p$ for every $j$. Indeed the zero-row residues have equal cubes and the normalized within-column ratios are cube roots of unity. Both permutations of the other two columns test reciprocal ratios of the zero-row residues multiplied by the same normalized within-column ratio. Both products equal 1 exactly when both ratios are 1. If $a_F=0$, these phase equalities are necessary at every such defect prime.

**PROVEN.** At $p=3$, set $q=e-3b_j$ for one column. The normalized $b,c$ have equal residues modulo 3, and $v_3(b^3-c^3)=e$ gives $q\ge2$ by lifting the exponent. Then $e\ge3\max b_j+2$, and (1) rules out $\max b_j=1$. This gives $e\ge8$, with all $b_j=2$ at equality. The opposite trace equation has a root in $\mathbb Q_3$ exactly when $q\ge4$.

**PROVEN.** For this last criterion, remove $3^{b_j}$ from $a,b,c$ and use the same letters for the normalized products, so $b,c$ are units, $v_3(b-c)=q-1$, and $v_3(a)=B-2b_j>2q/3$. In normalized variables let $s_0=b+c$, $H_0=b^2+bc+c^2$. Then $H=H_0+a s_0+a^2$, $N=s_0 H_0+2a H_0+2a^2s_0+a^3$. Here $v_3(H_0)=v_3(N)=1$ and $v_3(a)\ge2$, so any root of $F(w)=w^3-Hw+N/3$ must be a unit congruent to $b\pmod3$. On that residue class $F(w)\equiv F(b)\pmod9$, since $3\mid H$ and $w^3\equiv b^3\pmod9$. The $a$-terms leave $F(b)$ unchanged mod 9 and $3F(b)|_{a=0}=s_0(b-c)^2$. Thus $q=2$ precludes the root. Since $3\nmid e$, the other case is $q\ge4$. Then $v_3(a)\ge3$, $F'(-s_0)\equiv9b^2\pmod{27}$, and
$$
 3F(-s_0)=s_0(b-c)^2+a(3s_0^2+2H_0)+5a^2s_0+a^3
$$
is divisible by $3^5$. Moving $-s_0$ by $9t$ for one $t\bmod3$ makes $F$ divisible by $3^5$ with derivative still of valuation 2, so Hensel applies. This is a local solubility statement.

**PROVEN.** If $a_F=0$ and 3 is a defect prime, write $e=3k+r$ with $r=1,2$. The trace criterion and (1) require all $b_j\le k-1$, so $9(k-1)>2e$. This gives $k\ge4$ for $r=1$ and $k\ge5$ for $r=2$, the minima $v_3(D)=26,34$ respectively. In particular $v_3(v)\ge4$ in $D=dv^6$. If $e=8$ in a putative grid then all six opposite marks have nonzero local class, and the rank is at least two when $D$ is nonsquare, since $-3D$ then has odd 3-adic valuation.

## 4. Rank one and integral multiples

**PROVEN.** Write $E=E_{16D}$, $F=E_{-432D}$, with $\phi:E\to F$ and dual $\widehat\phi$. Put $a_E=\dim E(\mathbb Q)/\widehat\phi F(\mathbb Q)$ and $a_F=\dim F(\mathbb Q)/\phi E(\mathbb Q)$. If $a_F=0$ then a zero mark belongs to $[3]E(\mathbb Q)$ by $\widehat\phi\phi=[3]$. This applies to rank one when $D,-3D$ are nonsquares, since $a_E\ge1$ and $a_E+a_F=1$. Rational torsion or a nonzero opposite quotient changes the rank-one index argument in the square or cyclic cases.

**LITERATURE.** Ghadermarzi's integral-multiple theorem on $y^2=x^3+B_E$ for nonzero sixth-power-free integer $B_E$ requires any integral multiple of absolute index greater than five to be prime to $2\cdot3\cdot5\cdot7$. The formal group at infinity shows that a nontorsion rational point with a nonintegral abscissa cannot have an integral nonzero multiple on an integral short model. The sixth-power-free hypothesis in the first assertion is essential for its application here. [Ghadermarzi, Theorem 1.3 and Lemma 5.1](https://arxiv.org/abs/2204.10950v3) · [Published paper](https://doi.org/10.4064/aa220822-3-8)

**PROVEN.** Suppose the rank is one, $E(\mathbb Q)$ is torsion-free and $a_F=0$. Write $B_E=16d/q_E^6$ with $q_E>0$ removing the sixth powers of $16d$. On $E_{B_E}$ a full zero row gives three distinct positive abscissae $4u_{0j}/(q_Ev)^2$, with three distinct absolute indices all divisible by 3. At most one may be integral. Indeed, if any is integral the generator is integral, and among the divisible indices only absolute index 3 can be integral by the theorem. Thus if $(q_Ev)^2\mid4u_{0j}$ for at least two cells on a putative full zero row, rank one is impossible under these hypotheses. This holds, for example, if $v$ is square-free and every prime dividing it is a valuation defect prime. Then (1) gives $p^2\mid u_{0j}$ for every $p\mid v$, and $q_E\mid2$ so the displayed divisibility follows at 2 as well.

**PROVEN.** An independent height criterion under the same rank-one hypotheses is obtained from the maximum absolute index, which is at least 9. For generator $G_E$ and maximum grid root $Z_*$, a full zero axis forces $81\widehat h(G_E)\le 2\log Z_*+1.064$ by the marked-height bound. Voutier–Yabuta's lower bound $\widehat h(G_E)>\log|B_E|/36-1.3$ gives an explicit exclusion if $81(\log|B_E|/36-1.3)\ge 2\log Z_*+1.064$. It uses the canonical-height convention of the cited bounds. [Voutier–Yabuta, Theorem 1.2](https://arxiv.org/abs/1305.6560v4) · [Height normalization and upper bound](../packing/REPORT.md#2-explicit-heights-exact-slope-denominators-and-rank-five)

**OPEN.** These arguments do not give a rank-one exclusion on arbitrary moving scales. A primitive divisor for the normalized EDS may lie in $v$, and after translating by torsion the mark need not have the same denominator as the corresponding free multiple. The height bound loses control of the ratio of $\log Z_*$ to the normalized generator height. Counting raw integral multiples on $E_{16D}$ with a theorem for sixth-power-free models would miss these issues. [Primitive-divisor scope and denominator profile](../packing/REPORT.md#1-rank-one-on-the-class-models)

## 5. Rank floors and sextic classes

**PROVEN.** The full-image formula is $r=a_E+a_F-\epsilon$, where $\epsilon=\mathbf1_{D\text{ square}}+\mathbf1_{-3D\text{ square}}$ and $a_E\ge\dim V$. The wild-prime and trace sieves allow only residues $0,1,5,6\pmod9$. At 1, $a_F\ge1$. At 5 and 6 there are no zero cells modulo 9, so $\dim V\ge2$. At 6, $a_F\ge1$ as well. If $-3D$ is a square, the opposite rational 3-torsion has nontrivial image even at residue 0. Indeed $D=-3s^2$ gives the torsion image $[72s]$ in the split algebra. This class is trivial only if $D\in-27\mathbb Q^{\times6}$, already excluded by Fermat. The following table uses positive rank throughout. The last two columns assume the exclusion of a full zero axis for the grid under consideration, for example by §1 or by a small valuation defect. [Index and wild-prime tests](../ranksieve/REPORT.md#two-descent-images) · [Shape and residue tests](../shapes/REPORT.md#3-valuations-and-residue-tests) · [Fermat exclusions](../kill/REPORT.md#4-at-least-four-distinct-nontorsion-points-on-e_-432d)

| Status | $D\bmod9$ | $D>0$, unconditional | $D<0$, unconditional | $D>0$, no zero axis | $D<0$, no zero axis |
| --- | ---: | --- | --- | --- | --- |
| PROVEN | 0 | 1 | 1 | 2 if nonsquare, 1 if square | 2 |
| PROVEN | 1 | 2 if nonsquare, 1 if square | 2 | 3 if nonsquare, 2 if square | 3 |
| PROVEN | 5 | 2 | 2 | 2 | 2 |
| PROVEN | 6 | 3 | 3 if $-3D$ nonsquare, 2 otherwise | 3 | 3 if $-3D$ nonsquare, 2 otherwise |

**PROVEN.** At $v=1$, the stronger integral-point argument gives rank at least two for every allowed sign and residue, even in square and cyclic cases. This bound is independent of the zero-axis test. The additional rank-one inequalities in §4 and the opposite descent in §3 apply with their stated hypotheses. [Rank on the class models](../packing/REPORT.md#1-rank-one-on-the-class-models)

**CHECKED.** The lists below filter the 394 sixth-power-free signed representatives using the certified ranks and both full rational isogeny images. The unconditional list uses the inherited exclusions and allows arbitrary $v$. The new criteria narrow the allowed scale or shape for these classes. The rank-only filter with a floor of two and an exception for rational 3-torsion retains all 35 entries of rank at least two and the rank-one squares 49 and 169. With $\dim V\ge2$, the exact $a_E$ gives the stronger filter $a_E\ge2$, leaving the second list of two entries. In particular a rank-two curve with $a_E=a_F=1$ still needs a full zero axis in this problem. Surviving classes are candidates under the filters. [Rank bounds](../ranksieve/ranks.csv) · [Image certificates](../shapes/sextic.csv) · [Recomputed filters and scale conditions](sextic.csv)

| Status | Rank | Sign | Unconditional survivors |
| --- | ---: | --- | --- |
| CHECKED | 1 | - | -180, -153, -150, -126, -112, -100, -99, -92, -72, -60, -45, -28, -18 |
| CHECKED | 1 | + | 3, 5, 7, 8, 12, 13, 14, 17, 18, 21, 22, 23, 26, 30, 31, 32, 34, 35, 39, 40, 41, 43, 44, 45, 48, 49, 53, 57, 58, 59, 61, 62, 66, 67, 70, 71, 72, 76, 77, 85, 86, 88, 89, 93, 94, 95, 97, 98, 99, 102, 103, 104, 106, 107, 111, 112, 113, 115, 120, 122, 124, 125, 126, 129, 130, 131, 132, 133, 134, 138, 139, 140, 143, 147, 149, 150, 151, 152, 153, 156, 157, 158, 160, 161, 164, 165, 166, 167, 169, 170, 174, 176, 178, 179, 183, 184, 185, 187, 188, 189, 193, 194, 197 |
| CHECKED | 2 | - | -199, -188, -182, -157, -156, -139, -118, -109, -104, -87, -83, -59, -38, -31, -29, -23 |
| CHECKED | 2 | + | 29, 33, 60, 68, 74, 82, 83, 96, 105, 109, 117, 137, 148, 172, 173, 181, 182, 199 |
| CHECKED | 3 | - | -107 |

**CHECKED.** Conditional on exclusion of the full zero axis, the survivors are **68 and 117**. Both have rank two with $a_E=2,a_F=0$. The first requires $2\mid v$ and the second $3\mid v$. The unconditional rank-one survivors all require $v>1$, and the square classes 49 and 169 additionally require $7\mid v$ and $13\mid v$, respectively. [Scale conditions](sextic.csv)

## 6. Controls and remaining obstruction

**CHECKED.** All 400 eight-cube controls have separate arm norms within each of their axes. All 2,000 available rational cell marks have irreducible trace cubics, and their 800 rational transversals are scalene. The row, column, cross and tangency identities were exercised independently of whether a missing cell prevents a given mark from being rational. The residue checks modulo 9, 7 and 13 apply to 265, 332 and 355 controls respectively. On 98 inputs at least one rational mark has a valuation defect below $v_p(D)=8$. The 400 conductor computations have zero candidate norms, even before a mark is specified. The quick real conductor inequality $f\le27D_0$ holds on 274 of the 275 positive-discriminant inputs in this loader. These are control counts. [Python controls](controls.txt) · [Conductor checks](conductor.txt)

**CHECKED.** The full real cubic and Eisenstein grids each have distinct norms within every axis, nine irreducible cell cubics and six irreducible line cubics over their respective base fields. The offset and transformed-discriminant identities hold there. The rational Fermat and rank-floor arguments use $\mathbb Q$. The repeated positive rational controls with $D=-98415$ and $D=1951982367166955520$ have all nine zero classes and only two norms in each displayed row. Every row and column was used to test the explicit outside-product root in §2. The synthetic split and nonsplit individual zero traces also satisfy the conductor parity tests. The local repeated-column controls exercise the tame phase criterion at 7 and both branches of the 3-adic trace criterion. Repetition of the cubed row values is compatible with the local valuation tests. [Number-field factors](fields.txt) · [Repeated and local controls](controls.txt)

**PROVEN.** When $a_F=0$, a full zero row gives one additional global divisibility from §3. Every tame defect prime has equal normalized root residues in the two outside cells of each column. At $p\equiv1\pmod3$ this uses the six opposite marks. At $p\equiv2\pmod3$ it follows from uniqueness of the root of a cube residue. At 3 use lifting the exponent. Thus for every defect prime
$$
 v_p(c_{1j}-c_{2j})=e-2b_j-\mathbf1_{p=3}.
$$
In particular, if $v_{\rm def}$ is the factor of $v$ supported on the defect primes, then $v_{\rm def}\operatorname{rad}(v_{\rm def})$ divides all three root differences. This follows from $b_j\le v_p(v)$ at tame primes and $b_j\le v_3(v)-1$ at 3. Their absolute values are distinct since a fixed positive cubed gap and fixed positive root difference determine the lower root uniquely. Thus the maximum root is at least $1+3v_{\rm def}\operatorname{rad}(v_{\rm def})$.

**OPEN.** The remaining case requires three simultaneous conductor divisors, the cube-difference and shift equations of §2, and the valuation and phase profiles of §3 wherever a defect exists. A nontrivial unit or ideal class can also carry the line without finite defects. The most direct next step is to bound the part of $v$ away from the defect primes by combining the three signed-divisor equations with the shared-arm and root-difference divisibilities. Such a bound would make the fixed-$D$ reconstruction effective across a sextic class. The present arguments do not give that bound.

**CHECKED.** Reproduction from this directory, with the supplied PARI executable assigned to GP.

~~~sh
nice -n 19 python3 -B check.py > controls.txt
nice -n 19 python3 -B check.py --sextic > sextic.csv
nice -n 19 python3 -B check.py --gp-input > disc-input.gp
nice -n 19 "$GP" -fq conductor.gp < /dev/null > conductor.txt
nice -n 19 "$GP" -fq fields.gp < /dev/null > fields.txt
~~~
