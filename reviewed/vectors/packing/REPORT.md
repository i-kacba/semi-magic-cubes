# Rank from the Heron Mordell–Weil lattice

> Earlier project report included for the definitions and inputs it supplies to the later reviewed proofs. See the [result guide](../../README.md) for the later rank and class bounds.

**PROVEN.** Every positive rational nine-cube square has common Heron rank at least one. For a positive integral square of nine distinct cubes, write $D=dv^6\ne0$ with signed sixth-power-free $d$ and integer $v>0$. If **$v=1$**, the rank is **at least two**, for either sign of $D$ and including the rational-torsion cases. There is also an explicit height criterion for rank at least two at arbitrary scale. If $Z$ is the largest root, then the three inequalities
$$
 \log Z\ge1000,qquad |D|\ge Z^{12-1/100},qquad
 \max_{ij}\gcd((4u_{ij})^3,16|D|)\le Z^{1/100}
 \tag{1}
$$
force **rank at least five**, already in the subgroup of the nine $Z_{ij}$. Both curves have the same rational rank by the degree-three isogeny. Here the rank of the six $R_\pi$ alone is at most five, by the exact alternating relation. [Marked point identities, §§1–4](../kill/REPORT.md)

**OPEN.** A universal rank-two floor at arbitrary $v$, beyond the earlier $D\equiv6\pmod9, -3D$ nonsquare branch and the additional criteria below. There is no known full rational grid to establish sharpness. The power and gcd hypotheses in (1) are sufficient conditions on a supplied physical grid.

**PROVEN. Notation.** Use the additive table $M_{ij}=P_i-Q_j=c_{ij}^3$ obtained by reindexing the semi-magic square. The Heron discriminant $D$ is the discriminant of $\prod_j(T-Q_j)-\prod_i(T-P_i)$. The cell mark is $Z_{ij}=(4u_{ij},4L_{ij})$ on $E:y^2=x^3+16D$, with $u_{ij}$ the product of the four roots in its row and column arms. The transversal mark is $R_\pi=(12H_\pi,-36N_\pi)$ on $F:y^2=x^3-432D$. For the three opposite pair products of roots on the complement of the transversal, let $s_1,s_2,s_3$ be their elementary symmetric functions. Then $H_\pi=s_1^2-s_2$, $N_\pi=s_1^3-s_1s_2-s_3$ and $D=4H_\pi^3-3N_\pi^2$. Both sets of coordinates are divided by $(v^2,v^3)$ to obtain the models with $D$ replaced by $d$. [Marked point identities, §§1–3](../kill/REPORT.md)

## 1. Rank one on the class models

**PROVEN. Five distinct abscissae.** Sort the additive cube-value table along both axes and write $M_{ij}=m+r_i+s_j$ with $m>0, r_0=s_0=0, 0<r_1<r_2, 0<s_1<s_2$. The rank of a marked subgroup is independent of these permutations. In a fixed row, let $x,y$ be the shifts to the other two rows and write $A=M_{ij}$ for the variable cell. The cube $u_{ij}^3$ equals the product of all three cells in the fixed row times
$$
 f(A)=\frac{(A+x)(A+y)}{A}.
$$
Thus $f(B)-f(A)=(B-A)(1-xy/(AB))$. In the middle row the shifts have opposite signs. In the largest row both are negative with absolute values smaller than every $A$, by positivity. Abscissae therefore strictly increase in each middle and largest row and column. Transversal comparison between cells at $i<k, j<\ell$ is also strict. In the abscissae, cancel the common $c_{i\ell}c_{kj}$. The two remaining pair products $c_{is}c_{tj}$ and $c_{ks}c_{t\ell}$ are ordered by positivity, with third row $t$ and third column $s$.

If there were only four values, the chains $u_{00}<u_{11}<u_{12}<u_{22}$ and $u_{00}<u_{11}<u_{21}<u_{22}$ would use all four. Since $u_{01},u_{10}<u_{11}$, we would have $u_{00}=u_{01}=u_{10}$ and $u_{12}=u_{21}$. Put $b=r_1/m, c=s_1/m, e=r_2/m, f=s_2/m$. The two same-axis equalities give $be=1+c, cf=1+b$. The cross equality gives $(1+b)(1+f)=(1+e)(1+c)$, by cancellation of the common root pair and then cubing. Substitution gives $b(1+b)=c(1+c)$, hence $b=c$, which repeats two cells. The five-abscissa conclusion holds over any ordered field.

**LITERATURE.** On a quasi-minimal Mordell model $y^2=x^3+B$, meaning $B$ an integer free of sixth powers, a nontorsion integral point has at most three integral multiples of absolute index greater than one, counted up to sign. A torsion-free rank-one curve thus has at most four integral abscissae. Ghadermarzi also gives at most one integral index at least 29, and at most one in $11,\ldots,28$. If an integral index exceeds five it is prime to $2\cdot3\cdot5\cdot7$, and the only curve admitting an integral $[5]P$ for nontorsion $P$ is $E_{108}$. On any integral model, the denominator of $x(P)$ cannot lose a prime on taking a nonzero multiple. This is the formal group property at infinity. [Ghadermarzi, Theorems 1.1–1.3, Lemmas 3.13 and 5.1, and §6.1](https://arxiv.org/abs/2204.10950v3) · [Published paper](https://doi.org/10.4064/aa220822-3-8)

**PROVEN. $v=1$, nonsquare $D$.** A grid with $v=1$ is primitive, since a common root prime would contribute its twelfth power to $D$. The exact local tables at 64 and 729, reproduced by the attached script, give $v_2(D)=0$ and $v_3(D)\le1$ when $v=1$. Thus $16D$ and $-432D$ are sixth-power-free. Rational torsion on the first curve is trivial in this branch. Rational 2-torsion requires $-16D$ to be a cube, excluded by its 2-adic valuation four. Rational 3-torsion requires $D$ square or $D\in-27\mathbb Q^{\times6}$, the latter class excluded by the Fermat cubic. The five integral abscissae give the result. More generally the same proof works whenever the short sixth-power-free model of $E_{16d}$ is torsion-free and all nine reduced abscissae are integral. [Finite residue calculation and torsion, §§1–2](../ranksieve/REPORT.md) · Residue recheck

**PROVEN. $v=1$, square $D=m^2>0$.** Here $m$ is positive, odd, prime to 3 and cube-free. The mod 9 table gives $m^2\equiv1\pmod9$. The same proof works at arbitrary $v$ if $d=m^2, 2\cdot3\nmid m, m^2\equiv1\pmod9$ and all $H_\pi/v^2,N_\pi/v^3$ are integers. In the proof below use $H,N$ for these scaled values.

1. The curve $F:y^2=x^3-432m^2$ is torsion-free. The 2-adic valuation four excludes a cube coefficient and rational 2-torsion. Rational 3-torsion would force $D$ a sixth power in this positive branch, which is already excluded. The short model is quasi-minimal. One can exhibit four distinct integral marks by the strict ordering along a chain of three swaps. [Ordering and torsion, §4](../kill/REPORT.md)
2. No $2R$ is integral on this short model. The exact doubling test is $N\mid6H^2$. Since $4H^3-3N^2=m^2\equiv1\pmod9$, first $H\equiv1\pmod3$, then $3\nmid N$. Also $N$ is odd. If $p\ge5$ divides $N$ and the doubling test holds, then $p\mid H,m$. Since $v_p(m)\in\{1,2\}$, unequal valuations of $N,m$ would give $3v_p(H)=2\min(v_p(N),v_p(m))\in\{2,4\}$, a contradiction. Thus $v_p(N)=v_p(m)$. The test would give $N\mid m$, whereas $H^3>m^2$ gives $N>m$.
3. In rank one, the four distinct marked abscissae would exhaust all integral absolute indices. The generator has integral abscissa because at least one of its multiples does. Therefore index 1 must be marked. Index 2 is excluded by step 2 and index 4 by divisibility of the denominator at index 2. At 2, the model $x=4x',y=8y'+4$ has equation $y'^2+y'=x'^3+(-27m^2-1)/4$ with three points modulo 2. Each mark has $x'=3H$, $y'=(-9N-1)/2$ integral and reduces to a finite point. Thus no marked index is divisible by 3. Index 5 is excluded by Ghadermarzi's Lemma 3.13. His Theorem 1.1 and the two large-index bounds then leave at most three indices, counting index 1. This is a contradiction. [Large and small indices, Theorems 1.1–1.3 and Lemmas 3.13, 5.1](https://arxiv.org/abs/2204.10950v3) · [Good model at 2, BES Lemma 26](https://arxiv.org/abs/1610.05759)

**LITERATURE / PROVEN. Denominator scope.** The denominator roots of the $Z$ abscissae on $E_{16d}$ are $b_{ij}=v/\sqrt{\gcd(v^2,4u_{ij})}$. The lcm identity $v/\operatorname{lcm}(b_{ij})=\gcd(v,2G)$ identifies their aggregate loss, while the individual denominators still depend on their respective root products. At primes dividing all root products to the required order, even a large local scale can disappear completely. On the sixth-power-free short model one may need to remove an additional factor at 2. For a torsion-free rank-one group, an EDS primitive prime at the largest marked index would contradict actual equality of its denominator with any smaller marked index. Equal denominators alone cannot prove equality of indices: Ghadermarzi's $E_{108}$ example already has four equal denominators at distinct absolute indices on the quasi-minimal model. With torsion $P_i=[n_i]G+T_i$, the untwisted EDS is for $[n_i]G$. Killing the torsion need not preserve the original denominators. Theorems at $j=1728$ concern a different division-polynomial family. Everest–Ingram–Stevens Theorem 1.2 concerns the **plane Fermat** denominator on $u^3+v^3=m$ for cube-free $m$, including when a relevant companion is Fermat, and does not bound the short Weierstrass denominator there. Verzobio's effective primitive-divisor bound depends on the curve and model. I found no applicable uniform theorem covering these rational marks at moving scale. Scale and local examples · [Ghadermarzi, Lemma 3.13](https://arxiv.org/abs/2204.10950v3) · [Everest–Ingram–Stevens, Theorem 1.2](https://doi.org/10.1112/S1461157000000024) · [Verzobio, Theorem 1.2 and Remarks 1.3–1.4](https://doi.org/10.2140/pjm.2023.325.331) · [Verzobio at $j=1728$](https://doi.org/10.4064/aa191016-30-7)

**PROVEN. A separate height criterion at arbitrary $v$.** Let $B_F$ be the signed sixth-power-free representative of $-432d$. Set
$$
 j=\begin{cases}4&D<0,\\3&D>0,\end{cases}
 \qquad \ell_F=\frac{\log|B_F|}{36}-1.3.
$$
If $j^2\ell_F\ge 2\log Z+2.51$, the rank is at least two. The lower bound $\hat h(G)>\ell_F$ follows in all four Tamagawa cases from Voutier–Yabuta. The upper bound for every $R$ follows from §2 below, $H\le6Z^4$ and $|D|\le3Z^{12}$. To see the required absolute index, choose four distinct $R$ abscissae. For negative $D$, their real logarithms lie in $(0,1/10)$, and a rational torsion target has smallest positive logarithm at least $1/3$. A sum or difference of any two of these marks is never torsion. For positive $D$ use the interval $(0,1/3)$ and possible torsion of order two. For a fixed signed free index there is at most one translate in this arc. Two signs for index $n$ can be represented only when $nt(G)\bmod(1/2)\in(1/6,1/3)$. The residues for indices 1 and 2 cannot both meet that condition, since doubling this interval modulo $1/2$ misses it. Thus indices of absolute value 1 or 2 account for at most three marks. [Voutier–Yabuta, Theorem 1.2](https://arxiv.org/abs/1305.6560v4) · [Real logarithm bounds and rational torsion, §1](../ranksieve/REPORT.md)

**PROVEN. Common formal depth gives another criterion at positive scale.** Work on the sixth-power-free short model and let $M$ be the gcd of the reduced denominator roots of the chosen marks. At each prime of $M$ take the formal subgroup at depth $v_p(M)$, and intersect these subgroups inside the rational group. All chosen marks belong to the intersection. Its image in the free Mordell–Weil lattice has minimum nonzero squared length at least $L_M=\log M-.62$ by (3), since any vector in the image has a lift with denominator root divisible by $M$. The distinction between a mark and its free class causes no loss in this argument.

On torsion-free $E$ choose five $Z$ marks of distinct abscissae and set $U_E=2\log Z+1.064$. The raw upper bounds in §2 give $\hat h(Z)\le U_E$. If $25L_M>U_E$, rank one is impossible: in the intersection subgroup one of the five absolute indices is at least five. If $9L_M>4U_E$, the rank is at least three. In fact $0$ and the ten signed vectors are distinct modulo three in the intersection lattice, since a nonzero difference in three times that lattice has squared length at least $9L_M$, while each difference has squared length at most $4U_E$. Thus the quotient modulo three has at least eleven elements. On $F$ use any four marks with distinct abscissae to define $M$. The preceding real-logarithm argument applies to the free generator of the intersection, so $j^2 L_M>2\log Z+2.51$ forces rank two even with rational torsion. This version applies, for example, if the normalized marks retain a large common denominator, independently of whether that denominator has primitive primes at the indices in question.

## 2. Explicit heights, exact slope denominators and rank five

**PROVEN.** Use the absolute canonical height with $\hat h([n]P)=n^2\hat h(P)$ and $\hat h(P)=\frac12 h(x(P))+O_E(1)$. On $y^2=x^3+K$, $K\ne0$, put $t=x^3/K$ and $t(O)=\infty$. Duplication on $t=A/B$ is the degree-four map with homogeneous forms
$$
 A(A-8B)^3,\qquad64B(A+B)^3 .
$$
At a coprime integral input the gcd of these forms divides $2^6 3^6$. A common prime other than 2 or 3 would divide both $A,B$ or divide 9. At 2, an even $A$ forces the second form's valuation to be 6, and an odd $A$ gives odd first form. At 3 the only exceptional case has $3\mid A+B$ and $A,B$ units there. The lesser of the valuations of $A+B$ and $A-8B$ is at most 2, since their difference is $9B$.

For $M=\max(|A|,|B|)$, the unreduced maximum is between $(7/8)^3M^4$ and $729M^4$. For the lower bound when $|A|\ge |B|$, put $s=B/A$. The first form suffices for $s\le0$, $s\ge1/4$, or $0\le s\le1/64$. The second suffices in between. When $|B|\ge|A|$, use the second if $|1+A/B|\ge1/4$, and the first otherwise. Summing the resulting geometric height errors gives
$$
 \frac16 h(t(P))-.62\ \le\ \hat h(P)\ \le\ \frac16 h(t(P))+.37. \tag{2}
$$
After $q$ exact duplications the errors in $4^{-q}h(t(2^qP))/6$ shrink by $4^{-q}$. Indeed $h(x^3/K)=3h(x)+O_K(1)$, so the defining limit gives (2) also for torsion and infinity. This is the fixed-curve argument for $j=0$ with a uniform explicit error. [Related fixed-twist method and gap principle, Helfgott–Venkatesh §3.1 and Proposition 3.4](https://arxiv.org/abs/math/0405180)

**PROVEN.** For $x(P)=A/b^2$ in lowest terms let $g_P=\gcd(A^3,|K|)$ and $w_P=\max(1,|x(P)|/|K|^{1/3})$. The main term in (2) is exactly
$$
 \log b+\frac16\log\frac{|K|}{g_P}+\frac12\log w_P .
 \tag{3}
$$
In particular, raw integrality supplies $b=1$, and still leaves the entire gcd correction. The formula is invariant under scaling the point and curve together. For distinct integral abscissae $X_1,X_2$, let $e=|X_1-X_2|$. The reduced denominator roots of $x(P\pm Q)$ are exactly
$$
 b_+=\frac e{\gcd(e,Y_2-Y_1)},\qquad
 b_-=\frac e{\gcd(e,Y_2+Y_1)}. \tag{4}
$$
The product $b_+b_-$ divides $e$, by $(Y_2-Y_1)(Y_2+Y_1)=(X_2-X_1)(X_2^2+X_1X_2+X_1^2)$. At $p>3$ with $p\nmid K$, its valuation equals $v_p(e)$. If the common reduced ordinate is nonzero, at most one factor can be divisible by $p$, and that one absorbs the whole valuation. If it vanishes, the common reduced abscissa is a unit, so $X_2^2+X_1X_2+X_1^2$ is a unit and the two ordinate differences split exactly the valuation. For the $R$ marks insert $X=12H,Y=-36N$ into (4). In particular raw integrality of a difference means $H_1-H_2\mid3(N_1+N_2)$.

**PROVEN.** On the class model, if $b_i,b_j$ are both divisible by $p$, both sums and differences belong to the formal group at depth at least $min(v_p(b_i),v_p(b_j))$ for this integral equation. This follows from the addition series for the parameter $-x/y$ in its completion at $O$. Primes in only one denominator supply no such common-depth statement. Even for a common denominator the depth statement controls only this part of (3). A 60-degree packing argument needs a comparison of both complete heights with the two lengths. Helfgott–Venkatesh's Proposition 3.4 assumes local height comparability and a common archimedean part for its lower bound on differences. For a bound on both signs one needs to verify the hypotheses for both signed pairs, or directly bound their heights.

**PROVEN. Transversal improvement.** Two cells in different rows and columns lie in a transversal with positive pair products $a,b,c\le Z^2$. Label their abscissae $4bc,4ac$ as in the marked point formulas. One obtains
$$
 x(Z_a+Z_b)=\frac{4[(a^2+ab+b^2)^2-c^3(a+b)]}{c^2},\qquad
 x(Z_a-Z_b)=\frac{4[c^4-(a+b)c(a-b)^2]}{(a-b)^2}.
 \tag{5}
$$
For $a=b$ the first formula gives the tangent and $Z_a-Z_b=O$. For $a\ne b$, the corresponding denominator roots reduce to
$$
 \frac{c}{\gcd(c,2(a^2+ab+b^2))},\qquad
 \frac{|a-b|}{\gcd(a-b,2c^2)} .
$$
For same-row pairs the shared arm $c_{it}$ divides $X_2-X_1$ and $c_{it}^3$ divides $Y_2-Y_1$. In fact with the fixed row entries $A,B,T$ and two other row shifts $x,y$, its $L$'s are $BT+xy-A(B+T)$ and $AT+xy-B(A+T)$. This gives $L_1-L_2=2T(B-A)$ and $L_1+L_2=2(xy-AB)$. For same-column pairs use the transpose. Therefore $b_+\le Z^3$ on a shared axis at unequal abscissae, while $b_-\le4Z^4$. Both denominator roots in (5) are at most $Z^2$.

**PROVEN. Rank-five proof.** Write $L=\log Z$. The Heron polynomial in the three cubes $a^3,b^3,c^3\in[0,Z^6]$ has absolute value at most $3Z^{12}$. Its maximum follows from separate convexity and its minimum from $ab+bc+ca\le(a+b+c)^2/3$ applied to the three cubes. Also $0<X_Z\le4Z^4$, $|Y_Z|\le8Z^6$, $|16D|^{1/3}<4Z^4$. In (2) the height main term for an abscissa $A/b^2$ is bounded above by $\tfrac12\log \max(|A|,b^2|16D|^{1/3})$, with unreduced $A,b$ allowed for this upper bound. In (5) these quantities are at most $36Z^8$. The ordinary chord bound for a same-axis pair with distinct abscissae uses $|X_2-X_1|\le4Z^4$, $|Y_2\mp Y_1|\le16Z^6$, and numerator $(Y_2\mp Y_1)^2-(X_1+X_2)(X_2-X_1)^2$ of absolute value at most $256Z^{12}$. Consequently
$$
 \hat h(Z_a\pm Z_b)\le4L+2.17\quad(\text{different rows and columns}),\qquad
 \hat h(Z_i\pm Z_j)\le6L+3.15\quad(\text{same axis, different abscissae}).
$$
Here $\frac12\log36+.37<2.17$ and $\frac12\log256+.37<3.15$. Under (1), every $\hat h(Z_i)\ge (2-1/300)L+\log(16)/6-.62\ge1.996L$. The parallelogram identity yields absolute correlations less than $0.01$ across different rows and columns, and less than $0.51$ on same-axis pairs of unequal abscissae. In particular vectors in the first type never coincide up to sign or torsion under (1).

In a sorted grid, same-axis abscissa collisions are possible only in the smallest row or the smallest column, by the formula for $f$ in §1. For a fixed smallest line the equality requires $xy=AB$, so at most one pair collides. If both pairs collide, drop one member of each away from the corner of the smallest row and smallest column. The dropped cells then lie in different rows and columns. With zero, one or two deletions there are $n=9,8,7$ unit vectors left and at most $s=18,14,10$ same-axis pairs, respectively. For the normalized positive semidefinite Gram matrix $C$,
$$
 \operatorname{rank} C\ \ge\ \frac{(\operatorname{tr} C)^2}{\operatorname{tr}(C^2)}
 \ >\ \frac{n^2}{\,n+2s(0.51)^2+(n(n-1)-2s)(0.01)^2\,}\ >\ 4 .
$$
The first inequality is Cauchy–Schwarz on the nonnegative eigenvalues. This proof uses only a lower bound for the marked heights and the two chord upper bounds. It also supplies numerical criteria at smaller sizes by inserting the actual minimum height and actual bounds for each pair.

## 3. Leading-order matrices and limits of the packing prediction

**PROVEN.** For any pair with finite sum and difference, up to bounded absolute error its Gram entry on a rational Mordell curve is
$$
 \langle P,Q\rangle
  =\frac14\left(\log\frac{b_+}{b_-}
        +\frac16\log\frac{g_-}{g_+}
        +\frac12\log\frac{w_+}{w_-}\right)+O(1). \tag{6}
$$
The error has magnitude at most $.99/4$ by (2). All input denominators and gcds in this formula are computed from the actual pair. For a raw $Z$ or $R$, use (3) with $b=1$ for the diagonal. Formula (6) plus (4) and (5) gives the leading matrix in terms of actual valuation and archimedean growth. It applies without taking a real logarithm of the elliptic point.

**PROVEN.** Here is one regime in which the predicted zeros and the other leading entries can be diagnosed precisely. Consider a sequence with $Z\to\infty$, $|D|=Z^{12+o(1)}$, all the $g_P$'s for the individual marks and their pair sums and differences of size $Z^{o(1)}$, and every pair in consideration having $|X_i-X_j|=Z^{4+o(1)}$ and denominator defect $e/(b_+b_-)=Z^{o(1)}$. On the displayed equations all the archimedean $w$'s are $Z^{o(1)}$ by the chord bounds. In units $2\log Z$ each diagonal tends to 1. If $\beta_+=\log b_+/\log Z$, then each off-diagonal equals $(\beta_+-2)/4+o(1)$, since $\log(b_+b_-)/\log Z=4+o(1)$. In particular:

- Different rows and columns of $Z$ give zero in the limit by the two upper bounds in (5).
- Shared axes of $Z$ give entries in $[-1/2,1/4]+o(1)$. The split of the gap's prime powers between the two signs determines the entry. The geometry gives the shared-arm factor, and leaves this split as arithmetic data.
- For $R$, the proposed opposite-parity entry $1/2$ requires $b_-=Z^{o(1)}$ and the proposed same-parity entry $1/4$ requires $b_-=Z^{1+o(1)}$. These are additional denominator asymptotics. A raw integral difference satisfies the first requirement, with the other stated assumptions still needed.

**PROVEN.** The proposed constant-axis $Z$ matrix would be $G=(1-r-s)I+r(I_3\otimes J_3)+s(J_3\otimes I_3)$. Its eigenvalues are $1-r-s,1+2r-s,1-r+2s,1+2r+2s$ with multiplicities $4,2,2,1$. If $r+s=1/4$ and the above individual bounds hold, then $r,s\in[0,1/4]$ and the matrix forces rank **nine** for sufficiently small perturbations. The predicted $R$ matrix follows algebraically from $G$ and $\langle\widehat\phi R,\widehat\phi R'\rangle=3\langle R,R'\rangle$. Two distinct transversals of the same parity share zero cells, and the two parity classes share one cell per pair. The resulting rank-five matrix has eigenvalues $3,3/4,3/4,3/4,3/4,0$. In this ideal matrix the six $R$'s and nine opposite-parity differences have norm 1 and absolute correlations at most $1/2$, so their signs form the proposed 30-vector code. The determinant and angle statements here concern that matrix.

**PROVEN / OPEN.** An unconditional physical leading matrix with diagonal tending to 1 in units $\tfrac16\log|16D|$ is false if arbitrary scaling is allowed. Under common dilation by $t$, $D\mapsto t^{12}D$ and the elliptic curves and points are identified by an isomorphism preserving all canonical heights. The same objection applies to any fixed nondegenerate control. For primitive rational grids, the asserted constant-axis form and $r+s=1/4$ remain open. No example is known to test it directly. Formula (6) shows exactly which gaps, gcds and ratios would require control. Even on the balanced branch (1), the polynomial estimates prove rank five via a trace inequality without proving the conjectural matrix, or proving that the proposed 30 vectors obey the angle bound.

## 4. Local filters for short relations

**PROVEN.** At $p\nmid6D$ dividing $c_{ab}$, let the two other entries of its additive row be $u,v$ modulo $p$, and the two other entries of its column be $x,y$, all here in **cube values**. The four arm marks have $X=0$. Their raw $L$'s are $xy-uv$ on the row and $uv-xy$ on the column. This follows by placing $P_a=Q_b=0$ in the formula for $L$. As $D=(xy-uv)^2\pmod p\ne0$, they reduce to a fixed nonzero order-three point and its negative. An exact relation supported on these four marks requires the sum of its row coefficients minus the sum of its column coefficients to vanish modulo three. If both the reduction of the target and the other marked reductions are known, the same subgroup calculation includes their contributions. A root prime dividing $D$ can give singular reduction, so the order-three argument at good primes does not transfer to it.

**PROVEN.** A row gap divisible by $p>3$ with $p\equiv2\pmod3, p\nmid D$ yields equal reductions of matching $Z$ cells in those rows. The cube map on the residue field is injective and both the arms and ordinate formulas then agree. At $p\equiv1\pmod3$, the cube of the abscissa and the ordinate agree. The abscissae can differ by a cube-root-of-unity factor. The corresponding statements hold for column gaps. For each of 7 and 9 there is some vanishing gap modulo that modulus. Otherwise each row would consist of all three cube residues $\{-1,0,1\}$ and the nonzero shift between any two rows would stabilize that set. There is no nontrivial translation stabilizer for either modulus. At these places good reduction and matching phases must be checked separately. **OPEN.** These filters exclude particular relations once reductions are specified. They have not yielded a uniformly bounded list of possible coefficient vectors in rank one at arbitrary $v$.

## 5. Parameter density

**LITERATURE.** For $E_k:y^2=x^3+k$ and its indicated 3-isogeny $\phi$, Bhargava–Elkies–Shnidman Theorems 1–2 average the size of the $\phi$-Selmer group over $k$ ordered by $|k|$, with an Euler product of local Selmer ratios for acceptable congruence families. On a fixed ratio stratum $c(\phi_k)=3^m$ the averages of the two isogeny Selmer sizes are $1+3^m$ and $1+3^{-m}$. Away from rational 3-torsion on either curve the two sizes have exactly the ratio $3^m$, so their joint use requires no independence. Proposition 42 gives $r(E)\le\dim\operatorname{Sel}_3(E)\le\dim\operatorname{Sel}_\phi(E)+\dim\operatorname{Sel}_{\hat\phi}(F)$. The paper's rank-one abundance in Theorem 8 requires the stated $\operatorname{Sha}[3^\infty]$ finiteness. Its rank-one **Selmer** upper filter for Mordell–Weil rank is unconditional. [BES, Theorems 1–2, 5, 7–8 and Proposition 42](https://arxiv.org/abs/1610.05759)

**PROVEN.** In an acceptable subfamily of the $m$-stratum with 3-torsion of density zero, let $q_m$ be the dimension of the isogeny Selmer group whose average size is $1+3^{-|m|}$. Off the torsion locus it is the smaller dimension. If rank is at least $r>|m|$, then $q_m\ge\lceil(r-|m|)/2\rceil$. Since the mean of $3^{q_m}-1$ is $3^{-|m|}$, the upper proportion with rank at least $r$ is at most
$$
 B_m(r)=\frac{3^{-|m|}}{3^{\lceil(r-|m|)/2\rceil}-1}
$$
when $r>|m|$, and we use 1 otherwise. Rational 3-torsion is supported on $k$ or $-3k$ square, a density-zero set. Zero density also holds in the $|d|$ ordering, since the maps comparing the cutoffs multiply by bounded constants.

**PROVEN / CHECKED.** For sixth-free $d$ ordered by $|d|$, reduce $k=16d$ to its signed sixth-free representative. At 2 its digit changes from $i$ to $i+4\pmod6$, so split each congruence family by $i$ before using BES. Then $|k|/|d|$ is constant on each piece. The local exponent distributions at $\infty,2,3,5$ are
$$
\begin{array}{c|l}
 \infty &(-1:1/2, 0:1/2)\\
 2 &(-1:5/126, 0:58/63, 1:5/126)\\
 3 &(-1:27/728, 0:441/728, 1:259/728, 2:1/728)\\
 5 &(-1:65/3906, 0:1-65/1953, 1:65/3906).
\end{array}
$$
These are the signed sixth-free valuation weights and BES Proposition 28. The independence here concerns **local coefficient residues** by the Chinese remainder theorem and the sixth-free sieve. For $p\ge11$ a nontrivial exponent requires $p\equiv2\pmod3$ and valuation 2 or 4, with total mass bounded by $p^{-2}+p^{-4}$. Summing this bound over $11+6\mathbb Z_{\ge0}$ by integral comparison gives less than $1/40$. Requiring all these exponents zero, and then splitting the retained family by sign, valuation at 2 and the three finite retained exponents, gives acceptable subfamilies with fixed ratio and fixed ordering conversion. Their local distribution is the convolution $w_m$ of the four laws above. Infinite-tail conditioning follows by finite truncation and the summable square-divisibility bound. Allowing all cases from the discarded tail yields the upper density $1/40+(39/40)\sum_m w_m B_m(r)$. The exact fractions give the bounds below. [BES Proposition 28 and Theorem 5(iv)](https://arxiv.org/abs/1610.05759) · Rational arithmetic

| Required rank | Upper density among signed sixth-free $d$ |
| ---: | ---: |
| 1 | <77.801% |
| 2 | <37.287% |
| 3 | <16.529% |
| 4 | <10.321% |
| 5 | <6.297% |

**PROVEN.** The first line applies to all admissible classes. The second applies to classes carrying at least one grid with $v=1$, or a grid satisfying one of the rank-two criteria, the third applies when the common-depth criterion yields rank three, and the fifth applies to classes with at least one grid satisfying (1). These counts measure parameters, with one count per class. They provide no bound on the number of grids in the permitted classes. The exponent estimates are intentionally based on fixed-ratio first moments.

**LITERATURE.** Alpöge–Bhargava–Shnidman Theorems 1.4–1.6 concern a fixed square-class coefficient times a varying square, including the Fermat twists, and prove a 2-Selmer average of 3 in their acceptable subfamilies and an average rank upper bound of $4/3$. Koymans–Smith Theorem 1.5 gives a distribution of the modified 3-Selmer rank in such cubic-twist families by root number. The same paper's Corollaries 1.6–1.8 distinguish the unconditional rank-zero bound from a conditional 3-converse. Fixed square-class subfamilies have density zero in the full signed sixth-free ordering. BES Remark 10 describes a rank-zero and average-rank improvement using Ruth's 2-Selmer result; its proof remarks on extending the acceptable-family scope. The numbers above use only the directly stated BES isogeny averages. [Alpöge–Bhargava–Shnidman, Theorems 1.4–1.6](https://arxiv.org/abs/2210.10730) · [Koymans–Smith, Theorem 1.5 and Corollaries 1.6–1.8](https://arxiv.org/abs/2405.09311) · [BES Remark 10 and §8.1](https://arxiv.org/abs/1610.05759)

## 6. Controls and prospects for upper bounds

**CHECKED.** The rational controls use exact group-law fractions, exactly two integer Lattès duplications per height, and the bounded tail in (2). Correctly rounded decimal logarithms with outward endpoint allowances suffice for the displayed intervals and trace inequalities. One-thread PARI/GP agrees within those intervals on all 400 controls. Values are in units $(1/6)\log|K|$ of the absolute canonical height, equivalent to $(1/3)\log|K|$ in PARI's rational normalization.

| Entry | Count | Certified envelope | PARI extrema |
| --- | ---: | ---: | ---: |
| $Z$ diagonal | 2000 | [0.307, 1.013] | [0.308341, 1.011116] |
| $Z$ same axis | 1600 | [−0.458, 0.239] | [−0.455952, 0.237268] |
| $Z$ different axes | 2400 | [−0.060, 0.252] | [−0.058306, 0.250100] |
| $R$ diagonal | 800 | [0.334, 0.997] | [0.336377, 0.995272] |
| $R$ opposite parity | 400 | [0.069, 0.365] | [0.070519, 0.363130] |

The interval trace bound certifies rank exactly five for the five rational $Z$'s and exactly two for the two rational $R$'s, separately, on every control. The $R$ differences are integral 205 times and sums never integral. Among 2,400 transversal $Z$ pairs, 8 sums and 32 differences are integral. Among 1,600 same-axis pairs, 285 sums and 29 differences are integral. These counts concern the 400 eight-cube controls. Exact inputs and certificates · Output

**CHECKED / PROVEN.** The number-field GP run tabulates the $9\times9$ and $6\times6$ matrices on the real cubic control, normalized by field degree three. Its rational submatrices are checked against the exact rational height intervals. The remaining numerical entries are exploratory, and rank certification uses the independent residue-place computation. The six $R$'s span rank exactly five, and the nine $Z$'s rank nine. The rounded $R$ matrix kills the parity vector to rounding accuracy. Opposite-parity entries range approximately from $0.146$ to $0.361$ and same-parity entries from $-0.145$ to $0.105$. The numerical 15 unsigned candidates for the proposed code have 22 pair correlations of absolute value above $1/2$, with maximum about $0.658$. Several $Z$ cross terms vanish exactly by Galois invariance. A nonrational $Z$ whose abscissa contains the missing root once has trace $P+[\omega]P+[\omega^2]P=0$ in the splitting field, and invariance of the pairing makes it orthogonal to rational points. These zeros need not persist on a rational full grid. Matrices · [Exact cubic certificates](../ranksieve/controls.txt) · [Proof of the combined descent rank](../wildcard/REPORT.md#4-nine-independent-cell-points-on-the-cubic-control)

**LITERATURE / OPEN.** An actual rank upper bound below the applicable lower bound eliminates a particular twist. To obtain finiteness from a uniform rank floor would require a finite list of twists reaching it, plus finiteness per twist. Current Selmer averages give proportions. Helfgott–Venkatesh Theorem 3.8 bounds the number of $S$-integral points below a height cutoff with factors depending on $|S|$, the cutoff and rank. These factors give no bound here below the required nine or six marks when the discriminant and denominator supports move. Sharp results at small rank, such as Ghadermarzi's four-abscissa bound in the torsion-free case, can meet the marked count on the quasi-minimal model, as in §1. A comparably sharp bound for the moving denominator profiles, or an arithmetic bound forcing (1) for every relevant grid, remains open. [Helfgott–Venkatesh, Theorem 3.8](https://arxiv.org/abs/math/0405180) · [Ghadermarzi, §6](https://arxiv.org/abs/2204.10950v3)

**CHECKED. Reproduction.** From this folder, run `nice -n 19 python3 -B controls.py /path/to/gp`, `nice -n 19 python3 -B density.py` and `nice -n 19 python3 -B residues.py`. Omitting the GP path runs the certified rational part only. Every write was confined to this folder.
