# Squares of rank at most two: exact gap lemmas, the leading-order model, and what survives

**Verdict.** No explicit height cap \(C(d)\) is proved here, and the classes 68, 181, 199 stay open. What is proved is a set of exact statements that turn "rank \(\le2\)" into rigid arithmetic, and what is computed is the complete leading-order picture they produce.

- **PROVEN (§2).** A *gap principle* for a Mordell–Weil lattice of rank two: two independent rational points cannot both lie deep in the formal group at primes where a third point of the lattice is shallow. The excess depth is at most \(\log\) of their lattice determinant, hence \(O(\log\) height\()\).
- **PROVEN (§2).** Consequences for a square whose nine cell points span rank \(\le2\). At good primes every place is, up to a mass of size \(O(\log\) height\()\), of one of four *pure* types. For each pure type other than "all nine equally deep", either its total mass is at most an explicit logarithm (about 5 to 16 height units at the heights in question), or an **exact** linear relation over \(\mathbb Z[\omega]\) holds between two explicit pair sums of cell points.
- **PROVEN (§6).** For 68, 181, 199 the modulo-72 structure quantises those relations: each is either one of a short list of relations with *unit* coefficients (several of which are impossible), or the mass is at most a fixed fraction of the largest height, with a factor \(\mathfrak m^{-2}\), \(9\le\mathfrak m\le72\).
- **CHECKED (§4, §5).** The leading-order model built from these facts has **no solution of rank one or two** in the world of row/column-supported primes: 0 feasible in 270 global searches plus local descents, the closest candidate missing by a definite margin. With line-level conditions alone rank-two solutions do exist, so the nine-cell conditions are essential. For the full set of place types the structured candidates are all infeasible; a global search there was not completed.
- **OPEN.** A certificate that the model is infeasible on its whole 16-dimensional configuration space (this is the only missing step for a cap), the same local statements at 2, 3, \(p\mid d\) and the real place, and the realisability of the exact-relation shapes.

A single line is different: its rank-two leading-order shapes form an open set, and the conic \(c(a+b)=a^2+ab+b^2\) carries infinitely many rational lines with \(P_a+P_b=P_c\) (in varying classes \(d\)). Any cap must use the whole square.

Status labels: PROVEN, CHECKED (computation, no proof), MODEL (exact algebra inside the leading-order model, i.e. with the bounded error terms of the Gram formula dropped), CONDITIONAL, OPEN.

## 0. Inputs

All local facts are taken from the refereed Gram report and its review. [Gram report](../gramproof/REPORT.md) · [Review, "Safe inequalities"](../gramproof-review/REVIEW.md)

- **Marks and lines.** A primitive line \((a_0,b_0,c_0)\) with \(D=ds^6\) has marks \(P_a,P_b,P_c\in E_d(\mathbb Q)\), \(E_d:y^2=x^3+16d\). The depth of a point at \(p\ge5\), \(p\nmid d\), is \(j\) when \(v_p(x)=-2j<0\), and \(0\) otherwise; \(E_j(\mathbb Q_p)\) is the depth-\(\ge j\) subgroup.
- **L1.** At every place the three depths are \(\{k,k,k+x\}\).
- **L2 (corrected).** If \(x>0\) at \(c\), then \(p\mid c_0\), \(v_p(s)=k+x\), and for the root \(\zeta\in\mu_3(\mathbb Z_p)\) with \(b_0\equiv\zeta a_0\): \(\operatorname{depth}(P_a+[\zeta]P_b)=v_p(s)+v_p(c_0)\ge k+3x\), with equality when \(k>0\). The mark \(P_c\) has depth exactly \(k+x\). Type 1 means \(\zeta=1\), type \(\omega\) means \(\zeta\ne1\) (then \(p\equiv1\bmod3\)).
- **L3.** Where all three depths are \(\ge k\), every \(\mathbb Z[\omega]\)-combination of the marks lies in \(E_k\).
- **Gram formula.** \(\hat h(P_i)=K+X_i+\Xi\), \(\Xi\in[-0.5216,0.3662]\); \(2\langle P_a,P_b\rangle=2X_c^1-X_c^\omega+R\) with \(R\in[-4.504,2.825]\); \(K+X_a+X_b+X_c\in[\log H-\tfrac16\log8,\ \log H+\tfrac16\log5]\). Sums run over all places.
- **Heights and depths.** For every \(Q\ne O\) in \(E_d(\mathbb Q)\), \(d>0\): \(\hat h(Q)\ge\sum_{p\ge5}\operatorname{depth}_p(Q)\log p-0.354\). For \(Q\in E_d(\mathbb Q(\omega))\) the constant is \(0.484\), with \(\tfrac12\sum_{\mathfrak p\mid p}\operatorname{depth}_{\mathfrak p}\) in place of the depth. These are the review's floor constants; the Gram report itself proves \(0.5216\) and \(0.8087\), and every statement below holds with those values as well.
- **Nine cells.** The six transversals of a square are six lines; their marks are the nine cell points \(P_{ij}\). At each place the set \(C\) of cells above the minimum depth is empty, a subset of one row or column, a transversal, or a *corner configuration* (a cell with the \(2\times2\) block in the other rows and columns). My own enumeration agrees: 50 admissible level sets. [layers.py](layers.py) · [layers.txt](layers.txt)

Throughout, \(\Lambda=E_d(\mathbb Q)\) is assumed torsion-free of rank two (true for 68, 181, 199), \(\operatorname{Reg}\) is the determinant of the height pairing on a basis (normalised so that \(\langle P,P\rangle=\hat h(P)\)), \(K=\mathbb Q(\omega)\), and \(\Lambda_K=\Lambda\oplus[\omega]\Lambda\subset E_d(K)\), a free \(\mathbb Z[\omega]\)-module of rank two. The sum is direct because \(Q_1+[\omega]Q_2=O\) with rational \(Q_i\) gives \([\omega-\bar\omega]Q_2=O\) after conjugation, so \(Q_2\) is torsion. The Hermitian height \(H\) on \(\Lambda_K\) restricts to \(\hat h\), and \(H(Q_1+[\omega]Q_2)=\hat h(Q_1)+\hat h(Q_2)-\langle Q_1,Q_2\rangle\).

## 1. The strongest statements, in one place

**Theorem 1 (gap principle, PROVEN).** Let \(T\) be a finite set of odd primes, and for \(p\in T\) let \(J_p>i_p\ge1\) be integers. Suppose \(S,S'\in\Lambda\) are linearly independent, both lie in \(E_{J_p}(\mathbb Q_p)\) for every \(p\in T\), and for every \(p\in T\) some point of \(\Lambda\) has depth exactly \(i_p\) at \(p\). Then
\[
\sum_{p\in T}(J_p-i_p)\log p\ \le\ \log\lvert\det\nolimits_\Lambda(S,S')\rvert\ \le\ \tfrac12\log\frac{\hat h(S)\hat h(S')}{\operatorname{Reg}} .
\]
The same holds for \(\mathbb Z[\omega]\)-independent \(S,S'\in\Lambda_K\), read at one chosen prime \(\mathfrak p_p\mid p\) for each \(p\equiv1\bmod3\), with right-hand side \(\log N(\det_{\mathbb Z[\omega]}(S,S'))\le\log\big(H(S)H(S')/\operatorname{Reg}\big)\).

**Theorem 2 (dichotomy, PROVEN).** Let the nine cell points of a square lie in \(\Lambda\). Let \(c\) be a cell, \(\{a,b,c\}\) and \(\{a',b',c\}\) its two lines, and let \(T^{zz'}\) be the set of primes \(p\ge5\), \(p\nmid d\), at which \(c\) is the only pole on both lines and the deep roots are \(\omega^z\) and \(\omega^{z'}\) at \(\mathfrak p_p\). Put \(m^{zz'}=\sum_{T^{zz'}}x_p\log p\), \(S_z=P_a+[\omega^z]P_b\), \(S'_{z'}=P_{a'}+[\omega^{z'}]P_{b'}\). Then either \(S_z\) and \(S'_{z'}\) are proportional over \(\mathbb Z[\omega]\), or
\[
m^{00}\le\tfrac14\log\frac{\hat h(S_0)\hat h(S'_0)}{\operatorname{Reg}},\qquad
m^{zz'}\le\tfrac12\log\frac{H(S_z)H(S'_{z'})}{\operatorname{Reg}}\quad((z,z')\ne(0,0)).
\]
The same alternative holds for the three pair sums attached to a transversal place and for the four attached to a corner place (§2.4).

**Theorem 3 (mixed places, PROVEN).** If the three marks of a line satisfy \(n_aP_a+n_bP_b+n_cP_c=O\) with \(n\in\mathbb Z^3\setminus0\), then at every \(p\ge5\), \(p\nmid d\), with \(k_p\ge1\) and excess \(x_p\ge1\) at \(c\): \(p^{x_p}\mid n_a-n_b\) (type 1, \(n_a\ne n_b\)), \(p^{2x_p}\mid n_c\) (type 1, \(n_a=n_b\)), \(p^{x_p}\mid n_a^2+n_an_b+n_b^2\) (type \(\omega\)). A primitive relation has \(\lvert n_i\rvert\le\sqrt{\hat h(P_j)\hat h(P_k)/\operatorname{Reg}}\).

**Corollary 4 (pure places, PROVEN).** For a square of rank \(\le2\), at the primes \(p\ge5\), \(p\nmid d\), all depth above the following four patterns is mixed in the sense of Theorem 3, hence of total mass \(O(\log\) height\()\) per line and cell:

| Type | Depth function on the nine cells | Lines with one pole |
|---|---|---|
| all | constant \(k>0\) | none |
| axis | zero outside one row or column, arbitrary on it | both lines of every pole |
| transversal | constant \(x\) on one transversal, zero elsewhere | the three lines of the other parity |
| corner | constant \(x\) on a corner configuration, zero elsewhere | the four lines missing the corner |

**Theorem 5 (floors, PROVEN).** With \(X_c^1,X_c^\omega\) restricted to primes \(p\ge5\), \(p\nmid d\), and \(K^{\rm fg}\) as in the Gram report, for every line and every \(m\in\mathbb Z\), \(\alpha\in\mathbb Z[\omega]\):
\[
\hat h(P_a+P_b+mP_c)\ \ge\ K^{\rm fg}+(3\text{ if }m=0\text{ else }1)\,X_c^{1}-0.354,
\]
\[
H(P_a+[\omega]P_b+[\alpha]P_c)\ \ge\ K^{\rm fg}+\tfrac12(3\text{ if }\alpha=0\text{ else }1)\,X_c^{\omega,+}-0.484,
\]
where \(X_c^{\omega,+}\) counts the type-\(\omega\) primes whose root is \(\omega\) at the chosen prime. For \(m\ne0\) the point on the left is not \(O\) as soon as one type-1 excess prime of \(c\) does not divide \(m\). Together with the Gram formula the case \(m=0\) is the budget inequality \(X_c\le K+X_a+X_b+O(1)\), equivalently \(\hat h(P_c)\le\hat h(P_a)+\hat h(P_b)+O(1)\). The analogous floors for two lines through a cell, for transversal places and for corner places are in §2.5.

**Theorem 6 (three classes, PROVEN, §6).** In the zero-axis case of 68, 181, 199 write the row residues as \((O,R,-R)\) modulo \(72\Lambda\), \(R=iA+jB\), and \(\mathfrak m=72/\gcd(72,i,j)\in\{9,18,36,72\}\). In Theorem 2, if \(S_z\) and \(S'_{z'}\) are proportional, then either they differ by a **unit** of \(\mathbb Z[\omega]\), which happens only in the cases of the table in §6, or
\[
\sqrt{H(S_z)}+\sqrt{H(S'_{z'})}\ \ge\ \mathfrak m_*\sqrt{\kappa\,m^{zz'}-0.484},
\]
with \(\kappa=3\) for \((z,z')=(0,0)\) and \(\tfrac32\) otherwise, \(\mathfrak m_*=\mathfrak m\) for cells of the rows \(\pm R\) and \(\mathfrak m_*=\mathfrak m/\sqrt3\) for zero-row cells with \((z,z')\ne(0,0)\). No bound of this kind is available for the pattern \((0,0)\) at a zero-row cell.

**CHECKED (§4).** Leading-order model, rank \(\le2\), axis and "all" places: no solution. Smallest residual found \(0.136\) on the scale where the nine heights sum to 9 (the row-constant shape \((e,e+f,e-f)\)).

## 2. Proofs

### 2.1 Theorem 1
Put \(N_p=\Lambda\cap E_{J_p}(\mathbb Q_p)\) and \(L_p=\Lambda\cap E_{i_p}(\mathbb Q_p)\). For odd \(p\) the formal logarithm identifies \(E_j(\mathbb Q_p)\) with \(p^j\mathbb Z_p\) for \(j\ge1\), so \(L_p/N_p\) embeds in the cyclic group \(\mathbb Z/p^{J_p-i_p}\). A point of exact depth \(i_p\) has order exactly \(p^{J_p-i_p}\) there, because multiplication by \(n\) raises the depth by \(v_p(n)\). Hence \(p^{J_p-i_p}\) divides \([\Lambda:N_p]\). With \(N=\bigcap_pN_p\), the index \([\Lambda:N]\) is a multiple of every \([\Lambda:N_p]\), so of \(\prod_pp^{J_p-i_p}\). Since \(\mathbb ZS+\mathbb ZS'\subset N\), \([\Lambda:N]\le\lvert\det_\Lambda(S,S')\rvert\). Hadamard gives \(\det^2\operatorname{Reg}=\hat h(S)\hat h(S')-\langle S,S'\rangle^2\le\hat h(S)\hat h(S')\).

Over \(\mathbb Z[\omega]\): for \(p\equiv1\bmod3\) the chosen prime gives a homomorphism \(\rho_p:\Lambda_K\to E_d(\mathbb Q_p)\) under which \([\omega]\) acts on the formal logarithm by a root \(\zeta_p\in\mathbb Z_p\). The argument is unchanged with \(N_p=\rho_p^{-1}(E_{J_p})\). The index of \(\mathbb Z[\omega]S+\mathbb Z[\omega]S'\) in \(\Lambda_K\) is \(N(\det)=\lvert\det\rvert^2\), and \(\lvert\det\rvert^2\operatorname{Reg}\le H(S)H(S')\) by Hadamard for the Hermitian form, whose Gram determinant on a rational basis is the same \(\operatorname{Reg}\). For inert \(p\) one uses \(E_j(K_p)\); the image of a rational point of exact depth \(i_p\) still has order \(p^{J_p-i_p}\).

### 2.2 Theorem 2
At \(p\in T^{zz'}\) both lines through \(c\) have \(k=0\) and excess \(x_p\) at \(c\). By L2, \(\rho_p(S_z)\) and \(\rho_p(S'_{z'})\) lie in \(E_{3x_p}\), and \(P_c\) has depth exactly \(x_p\). Apply Theorem 1 with \(J_p=3x_p\), \(i_p=x_p\).

Every prime of the kind considered belongs to exactly one of five classes after the choice of \(\mathfrak p_p\): \((0,0)\), \((0,1)\), \((1,0)\), \((1,1)\), \((1,2)\). So the whole single-pole mass of a cell without any proportionality is at most \(\tfrac14\mathcal L+4\cdot\tfrac12\mathcal L\), \(\mathcal L=\log(16h_{\max}^2/\operatorname{Reg})\), using \(H(S)\le(\sqrt{h_a}+\sqrt{h_b})^2\le4h_{\max}\).

### 2.3 Theorem 3
Let \(\ell\) be the formal logarithm on \(E_1(\mathbb Q_p)\). The marks lie in \(E_k\), \(v(\ell_a)=k\), \(v(\ell_c)=k+x\), and \(\varepsilon=\ell_a+\zeta\ell_b\) has \(v(\varepsilon)=k+3x\). The relation gives \((n_a-\zeta^{-1}n_b)\ell_a=-\zeta^{-1}n_b\varepsilon-n_c\ell_c\), whose right side has valuation \(\ge k+x\). So \(v_p(n_a-\zeta^{-1}n_b)\ge x\). For \(\zeta=1\) and \(n_a=n_b\) the identity \(n_a\varepsilon=-n_c\ell_c\) gives \(v_p(n_c)=v_p(n_a)+2x\). For \(\zeta\ne1\) the norm \(n_a^2+n_an_b+n_b^2\) is divisible by \(p^x\) and is nonzero. If the three marks span rank two, the primitive relation is the vector of \(2\times2\) minors divided by their gcd, and \(\lvert\det_\Lambda(P_j,P_k)\rvert\le\sqrt{\hat h(P_j)\hat h(P_k)/\operatorname{Reg}}\).

At a prime with \(k=0\) (pure excess, type 1) the same computation gives a weaker fact: the order of \(\bar P_a\) in \(E_d(\mathbb F_p)\) divides \(n_a-n_b\), or \(n_a=n_b\) and \(p^{2x}\mid n_c\).

### 2.4 Corollary 4, and the dichotomy at transversal and corner places
Let \(f\) be the depth function at a prime \(p\ge5\), \(p\nmid d\), with minimum \(\mu\) and \(C=\{f>\mu\}\).

- If \(\mu>0\) and \(C\ne\emptyset\): every line that meets \(C\) in one cell has depths \((\mu,\mu,f)\), which is mixed. In a corner configuration the two lines through the corner have common depth \(>\mu\ge1\), so their excess is mixed too.
- If \(\mu=0\) and \(C\) is a transversal \(T_0\) with depths \((k,k,k+x)\), \(x>0\): the line \(T_0\) itself is mixed. If \(C\) is a corner configuration, the same applies to the two lines through the corner, so the five depths agree up to mixed excess.

Summing Theorem 3 over the primes, the total non-pure mass seen by a line at a cell is at most \(\log\max(\lvert n_a-n_b\rvert,\lvert n_c\rvert^{1/2})+\log(n_a^2+n_an_b+n_b^2)\) for the relation \(n\) of that line.

*Transversal place.* The cells \(c_1,c_2,c_3\) of \(T_0\) have depth exactly \(x\); on the line of opposite parity through \(c_i\) the other two cells \(a_i,b_i\) are integral, so \(S_i=P_{a_i}+[\zeta_i]P_{b_i}\in E_{3x}\). Theorem 1 applies to any two of \(S_1,S_2,S_3\).

*Corner place* with corner \(c_0\): the four lines missing \(c_0\) each contain one block cell (a pole of depth \(x\)) and two cells of the row and column of \(c_0\). With \(r_1,r_2\) the row neighbours and \(s_1,s_2\) the column neighbours of \(c_0\), the four deep sums are \(P_{r_1}+[\zeta_1]P_{s_1}\), \(P_{r_1}+[\zeta_2]P_{s_2}\), \(P_{s_1}+[\zeta_3]P_{r_2}\), \(P_{s_2}+[\zeta_4]P_{r_2}\). Theorem 1 applies to any two.

In \(p\)-adic terms the four types are: no root divisible and \(p^{6k}\mid D\) (all); the four roots of the complementary block of a cell divisible (single pole at that cell); the three roots of a transversal divisible (transversal); one root divisible by \(p^{2x}\) (corner at that cell). This follows from \(e_{ij}=(\nu-\tfrac12\sum_{\text{arms}}v_p(\text{root}))^+\), whose linear part is invertible, so each pure depth pattern determines the valuations of the nine roots. For the single pole I also checked by hand that the pattern is met by \(p\)-adic grids and that every combination of roots on its two lines occurs (the two roots are \(\zeta_1\zeta_2\) and \(\zeta_2/\zeta_1\) for independent cube roots of unity \(\zeta_1,\zeta_2\)). Whether transversal and corner places occur on actual squares is not needed and was not examined.

### 2.5 Theorem 5 and the nine-cell floors
At a type-1 excess prime of \(c\) the point \(P_a+P_b\) has depth \(\ge k+3x\) and \(mP_c\) has depth exactly \(k+x+v_p(m)\). So \(P_a+P_b+mP_c\) has depth \(\ge k+x\), it is not \(O\) when \(m\ne0\) and \(p\nmid m\), and the height inequality of §0 applies. The \(\omega\) version is the same over \(K\); the conjugate prime contributes depth \(\ge k\) only. The script below confirms the depths \(1,3,1,1\) of \(P_c\), \(P_a+P_b\), \(P_a+P_b-P_c\), \(P_a+P_b-2P_c\) on constructed lines. [floorcheck.gp](floorcheck.gp) · [floorcheck.txt](floorcheck.txt)

For the square, each pure place gives a module of combinations with guaranteed depth. Write \(e_c\) for the cell \(c\) as a basis vector of \(\mathbb Z[\omega]^9\).

- *Axis place, single pole \(c\), roots \((\omega^z,\omega^{z'})\).* Depth \(\ge3x\) on \(\mathbb Z[\omega](e_a+\omega^ze_b)+\mathbb Z[\omega](e_{a'}+\omega^{z'}e_{b'})\); depth \(\ge x\), and exactly \(x+v(\beta)\), after adding \(\beta e_c\).
- *Transversal place.* Depth \(\ge3x\) on the span of the three sums of §2.4; depth \(\ge x\) after adding multiples of the three poles.
- *Corner place.* Depth \(\ge3x\) on the span of the four sums. For roots all equal to 1 this span contains \(e_{r_1}-e_{r_2}\) and \(e_{s_1}-e_{s_2}\): **the two row neighbours of the corner differ by a point of depth \(3x\)**, and so do the two column neighbours.
- *All.* Depth \(\ge k\) for every combination.

A place with several poles on one axis satisfies the single-pole statements for each of its poles, and the modules of two poles on one axis intersect in zero. So replacing it by single-pole places can only weaken the floors.

**Two exact exclusions that follow.**

1. *All-equal shape.* If on a line \(P_a+P_b-2P_c\) has height below \(X_c^1-0.354\), there is a contradiction. In the all-equal shape (§4.1) the left side is \(o(\)height\()\) and \(X_c^1\) is the whole height.
2. *Row-constant shapes.* Let \(c\) be a cell of row \(i\), and let \(\delta,\delta'\) be the differences of the two block cells in each of the other two rows. For the patterns \((z,z)\), \(S_z-S'_z=\delta+[\omega^z]\delta'\) lies in \(E_{3x}\) and is not \(O\), because \(\delta\ne O\). Hence \(\kappa\,m^{zz}\le H(\delta+[\omega^z]\delta')+0.484\), \(\kappa=3\) for \(z=0\) and \(\tfrac32\) otherwise. If the points are constant along rows to leading order, the masses \(m^{zz}\) vanish to leading order.

## 3. The leading-order model

**Variables.** Nine vectors \(v_c\in\mathbb R^r\) (the cell points in \(\Lambda\otimes\mathbb R\)) and a mass \(\ge0\) for each *atom*: a pure type of §1 together with the roots of unity on its one-pole lines, up to complex conjugation. There are 45 single-pole atoms, 84 transversal atoms, 369 corner atoms and the atom "all". [atoms.py](atoms.py)

**Gram equations (27).** \(\lvert v_c\rvert^2=\) total mass of the atoms with a pole at \(c\). For two cells \(a,b\) on a line with third cell \(c\): \(2\langle v_a,v_b\rangle=\sum\) over the atoms with a single pole at \(c\) on that line of \(2m\) (root 1) or \(-m\) (root \(\ne1\)). The 18 pairings of cells on a common axis are unconstrained.

**Floors.** For \(n\in\mathbb Z[\omega]^9\): \(H(n\cdot v)\ge\sum_{\text{atoms}}m\cdot\tfrac12(\delta(n)+\delta(\bar n))\), where \(\delta\in\{0,1,3\}\) is the guaranteed depth of §2.5. The inequality may be waived only if \(n\cdot v=0\) and \(n\cdot P=O\) is possible. It is not possible when the atom has exactly one pole in the support of \(n\), nor when a rational component of \(n\) is a single cell, a difference of two cells of one axis, or a sum of two cells of one line. The computations use 10,035 vectors \(n\): all supports of size \(\le3\) with unit coefficients, line vectors with third coefficient up to norm 16, and the block vectors \(S_z-uS'_{z'}+\beta e_c\).

**What the model is.** By Corollary 4 and the Gram formula, a square of rank \(\le2\) satisfies all of this up to an additive error of the form \(c_1+c_2\log h_{\max}\) in each equation and inequality, at the good primes. Mixed places are dropped; places with several poles on an axis are relaxed to single poles. The places 2, 3, \(p\mid d\) and \(\infty\) satisfy the Gram equations (Gram report) but the gap principle and the exact depths were not proved for them here.

**MODEL (cone of heights and common depths).** As far as \((\hat h(P_c))_c\) and the six \(K_\pi\) are concerned, the atoms reduce to 25 generators: 9 single cells (no \(K\)), 6 transversals (\(K\) on itself), 9 corner configurations (\(K\) on the two lines through the corner) and "all" (\(K\) everywhere). Given heights and \(K_\pi\), the 18 pairings are constrained only by \(-(h_c-K_\pi)\le2\langle v_a,v_b\rangle\le2(h_c-K_\pi)\). Everything else comes from the floors.

## 4. Classification at leading order

### 4.1 Rank one (MODEL)
On a line with \(v_i=n_ig\): \(n_an_b\in[-(n_c^2-K)/2,\ n_c^2-K]\) and cyclically. If the three \(n_i\) have one sign, ordering \(n_a\ge n_b\ge n_c>0\) gives \(n_an_b\le n_c^2-K\), so \(n_a=n_b=n_c\), \(K=0\) and all excess is of type 1. If one sign differs, multiplying two of the lower bounds gives \(n_c=0\) and then \(n_an_b=0\). So a line is all-equal or has two bounded marks. The budget inequality excludes the second. For the square, connectivity of the lines gives: **all nine points equal, \(K=0\), every cell a pure type-1 single pole on both lines**. This shape violates the floor for \(P_a+P_b-2P_c\) by the full height. The numerical search agrees: 0 feasible in 40 runs. The parent reports that the single-packet rank-one case is treated separately in `../rankone/`; nothing more is claimed here.

### 4.2 One line of rank two (MODEL and CHECKED)
**MODEL.** If all excess on a line is of type 1 and \(K>0\), the Gram matrix is \(K\cdot1+N\) with \(N\) circulant, eigenvalues \(K+\sum X\) and \(K\pm\rho\), \(\rho^2=\sum X_i^2-\sum X_iX_j\). Rank two forces \(K=\rho\), and \(v_i=(f,\sqrt{2K}u_i)\) with \(f^2=(K+\sum X)/3\), \(\sum u_i=0\), \(\sum u_i^2=1\). The differences \(v_i-v_j\) have squared length \(2K(u_i-u_j)^2\), and the floor \(\ge K\) (or exact equality of two marks) leaves only \(u\propto(1,0,-1)\). The floor for \(P_a+P_c-2P_b\) then forces \(X_b=0\). The only scalene shape is the **T-shape** \(2P_b=P_a+P_c\) exactly, with \(K=X_a=X_c\), \(X_b=0\), heights \((2,1,2)K\) and \(P_a-P_b\perp P_b\). With \(K=0\) and type 1 only, the line is all-equal.

**CHECKED.** With both types allowed the shapes of one line form an open set: of 100,000 random samples (three vectors in the plane, \(K=0\) in half of them) 1,339 pass the Gram box, the budget and the line floors for coefficients up to 6; 1,214 of these have \(K=0\). So no finite list exists at line level. [line_shapes.py](line_shapes.py) · [line_shapes.txt](line_shapes.txt)

**PROVEN.** \((a^2+ab+b^2+ac+bc+c^2)(a^2+ab+b^2-c(a+b))=N_c-abc^2\), so \(P_a+P_b=\pm P_c\) on these two conics. The first has no real point. On the second, \(c=(a^2+ab+b^2)/(a+b)\), every rational line has \(P_a+P_b=P_c\) and \(D=a^3b^3(a^2+ab+b^2)^2(4a^2+7ab+4b^2)\) in the parameters. These are infinitely many positive scalene rational lines of rank \(\le2\); their classes vary, and their heights are about \(\tfrac5{12}\log H\) and \(\tfrac12\log H\) because \(\lvert d\rvert\) grows. [conic.gp](conic.gp) · [conic.txt](conic.txt)

### 4.3 The square in rank two (CHECKED)
All runs normalise the nine heights to sum 9; "penalty" is the sum of squared violations.

| World | Floors used | Result |
|---|---|---|
| single-pole atoms and "all" | all 10,035 | 0 feasible in 150 + 60 + 60 global searches; smallest penalties 1.10 (final rule set), 1.23 (before the "never zero" rule) |
| same | line vectors only (1,629) | feasible shapes exist: 3 in 40, then 2 + 2 in 300 structured starts; all approximately constant along rows |
| same | line and block vectors | 0 feasible in 40; smallest penalty 2.62 |
| same, rank 3 | all | feasible (3 in 100); the model does not bound rank three |

So the line conditions alone leave a family of rank-two shapes, nearly constant along rows, and the conditions coupling the two lines through a cell remove it. [solver.py](solver.py) · [ablate.py](ablate.py) · [lineonly.py](lineonly.py) · [run_r2_single_all.txt](run_r2_single_all.txt) · [pen_r2_single_all.txt](pen_r2_single_all.txt) · [abl_line.txt](abl_line.txt) · [abl_lineblock.txt](abl_lineblock.txt) · [lineonly_single.txt](lineonly_single.txt) · [lineonly_single_all.txt](lineonly_single_all.txt) · [run_r3_single_all.txt](run_r3_single_all.txt)

For a fixed configuration the masses enter convexly, so each candidate has a certified-in-floating-point minimum.

| Candidate (nine vectors) | axis + all | all 499 atoms |
|---|---:|---:|
| all equal | 20.2 | 16.6 |
| rows \(w_1,w_2,w_3\) at \(120^\circ\) ("Mercedes") | 3.71 | 3.19 |
| rows \(e,\ e+f,\ e-f\) with \(e\perp f\), \(\lvert e\rvert=\lvert f\rvert\) ("T-row") | 0.177 | 0.172 |
| T-shapes with heights \([[1,4,4],[4,2,2],[4,2,2]]\) | 2.03 | 2.08 |
| random row-constant (3 tested) | 8.2 to 19.5 | 8.2 to 19.5 |
| random (3 tested) | 6.1 to 19.7 | 6.1 to 19.7 |

A local joint descent from T-row in the axis world stops at penalty 0.136 at a row-constant configuration; perturbed starts end between 1.5 and 4.6. [convex.py](convex.py) · [convex_single_all.txt](convex_single_all.txt) · [convex_full.txt](convex_full.txt) · [polish.py](polish.py) · [polish_Trow.txt](polish_Trow.txt)

**Not completed.** A global search with all 499 atoms: the joint least-squares iteration does not converge at that size (final penalties 25 to 300 on a 130-atom sub-model, so those runs say nothing). A variable-projection descent with all atoms was started from T-row and from Mercedes only; it stays at the candidates, with values 0.21 and 3.19. The statement "no rank-two shape" is therefore CHECKED for the axis world, and for structured candidates only in the full world. [varpro_Trow_full.txt](varpro_Trow_full.txt) · [varpro_Mercedes_full.txt](varpro_Mercedes_full.txt) · [pen_r2_single_trans_all.txt](pen_r2_single_trans_all.txt)

## 5. The resistant shapes, at the next order

**All equal (rank one).** Excluded by floor 1 of §2.5 once the height exceeds the error terms.

**Mercedes: \(P_{ij}\approx W_i\), \(W_1+W_2+W_3\approx0\), equal heights \(h\) (MODEL).** Every line has pairings \(-h/2\), so all excess is of type \(\omega\). Patterns with equal roots have negligible mass by floor 2 of §2.5. For opposite roots, the combination \(S_1+\omega S'_2\) of the block of a zero-row cell has \(H=h\) in the model, and the floor gives \(\tfrac32m\le h\). So the masses at a cell add up to at most \(\tfrac23h<h\): the shape misses by \(h/3\).

**T-row: \(P_{1j}\approx E\), \(P_{2j}\approx E+F\), \(P_{3j}\approx E-F\) (MODEL).** This is the shape that matches the residues \((O,R,-R)\) modulo 72, with exact relations \(2P_{1j}=P_{2j'}+P_{3j''}\) on all six lines. Its Gram equations are solved exactly by three corner atoms of mass \(\lvert E\rvert^2\), centred at the three cells of row 1, with all roots 1: primes dividing exactly one root of row 1, to an even power. No "all" atom is needed. The corner floor of §2.5 then gives \(\hat h(P_{12}-P_{13})\ge3\lvert E\rvert^2-0.354\), which contradicts constancy along row 1. With single-pole atoms instead, the "all" atom is needed for the six \(K_\pi\) and its floor \(\hat h(P_{11}-P_{12})\ge K^{\rm fg}-0.354\) gives the same contradiction. The computed minimum 0.17 is this conflict.

What the exclusion of T-row does *not* give is the exclusion of its non-constant relatives, where the three points of row 1 are far apart; the model says there are none nearby, without proof.

## 6. The classes 68, 181, 199

**PROVEN (inputs).** Only the zero-axis case is treated; the remaining case of 68, with residues \(\pm(-2B,-2A,-A-B)\), needs the same computation with those residues and was not done. In the zero-axis case the nine points are \(P_{0j}\in72\Lambda\), \(P_{1j}\in R+72\Lambda\), \(P_{2j}\in-R+72\Lambda\) after ordering the rows, with \(3\nmid\gcd(i,j)\) for \(R=iA+jB\). [Last three classes](../lastthree/REPORT.md)

**Proof of Theorem 6.** Let \(S_z=\beta'W\), \(S'_{z'}=\beta W\) with \(\beta,\beta'\in\mathbb Z[\omega]\) coprime, \(W\in\Lambda_K\). Then \(W\) is a \(\mathbb Z[\omega]\)-combination of \(S_z,S'_{z'}\), so it lies in \(E_{3x_p}\) at every prime of \(T^{zz'}\), and \(H(W)\ge\kappa m^{zz'}-0.484\).

- *Cell in the row of \(R\)* (the row of \(-R\) is symmetric). Take \(a,a'\) in the zero row and \(b,b'\) in the third row. Then \(S_z\equiv-\omega^zR\), \(S'_{z'}\equiv-\omega^{z'}R\) modulo \(72\Lambda_K\), and \(\beta S_z=\beta'S'_{z'}\) gives \(\mathfrak m\mid\beta\omega^z-\beta'\omega^{z'}\). If this is zero, \(\beta,\beta'\) are units and \(S_z=\omega^{z-z'}S'_{z'}\). Otherwise \(\lvert\beta\rvert+\lvert\beta'\rvert\ge\mathfrak m\), and \(\sqrt{H(S_z)}+\sqrt{H(S'_{z'})}=(\lvert\beta\rvert+\lvert\beta'\rvert)\sqrt{H(W)}\).
- *Zero-row cell.* Take \(a,a'\) in the row of \(R\), \(b,b'\) in the row of \(-R\). Then \(S_z\equiv(1-\omega^z)R\). For \(z=z'=0\) both are \(\equiv0\) and nothing follows. If exactly one of \(z,z'\) is zero, \(\mathfrak m\) divides \((1-\omega^{z'})\beta'\) (or the same with \(\beta\)), so \(N(\beta')\ge\mathfrak m^2/3\). If both are nonzero, \(1-\omega^z=(1-\omega)\varepsilon_z\) with units \(\varepsilon_1=1\), \(\varepsilon_2=-\omega^2\), and \(\mathfrak m\mid(1-\omega)(\beta\varepsilon_z-\beta'\varepsilon_{z'})\): either \(S_z=(\varepsilon_z/\varepsilon_{z'})S'_{z'}\) or \(\lvert\beta\rvert+\lvert\beta'\rvert\ge\mathfrak m/\sqrt3\).

Separating the rational and \(\omega\) components of the unit relations gives the complete list.

| Cell | Pattern | Unit relation | Possible? |
|---|---|---|---|
| row \(\pm R\) | \((0,0)\) | \(P_a+P_b=P_{a'}+P_{b'}\) (additivity between the zero row and the opposite row) | not excluded |
| row \(\pm R\) | \((z,z)\), \(z\ne0\) | \(P_a=P_{a'}\) | no: distinct cells of a row |
| row \(\pm R\) | one of \(z,z'\) zero | \(P_a=O\) or \(P_{a'}=O\) | no |
| row \(\pm R\) | \((1,2)\), \((2,1)\) | \(P_a=-P_{a'}\) and \(P_{b'}-P_b=P_{a'}\) | only if two zero-row cells have equal abscissa |
| zero row | \((0,0)\) | no restriction from the residues | open |
| zero row | \((z,z)\), \(z\ne0\) | \(P_a=P_{a'}\) | no |
| zero row | \((1,2)\), \((2,1)\) | \(P_a=-P_{b'}\) and \(P_{a'}=-P_b\) | **no**: equal abscissae in two different columns |

The last line uses that abscissae strictly increase along every middle and largest row and column of the sorted additive grid, so at most the smallest column can repeat an abscissa. [Ordering of abscissae](../packing/REPORT.md)

**Consequences (PROVEN).**

1. At a zero-row cell every pattern other than \((0,0)\) has \(\kappa m\le3(\sqrt{H(S)}+\sqrt{H(S')})^2/\mathfrak m^2+0.484\le48h_{\max}/\mathfrak m^2+0.484\). For \(\mathfrak m=72\) this is \(m\le0.0062\,h_{\max}+0.33\); for \(\mathfrak m=9\) only \(m\le0.40\,h_{\max}+0.33\).
2. At a cell of the rows \(\pm R\), every pattern with a non-unit relation has \(\kappa m\le16h_{\max}/\mathfrak m^2+0.484\).
3. Without any proportionality the single-pole mass at a cell is at most \(2.25\,\mathcal L\), and the transversal and corner masses through it at most \(2\cdot2.25\,\mathcal L\) and \(5\cdot2.25\,\mathcal L\), with \(\mathcal L=\log(16h_{\max}^2/\operatorname{Reg})\).

**CHECKED (numbers).** [consts.gp](consts.gp) · [consts.txt](consts.txt)

| \(d\) | \(\operatorname{Reg}\) | refereed lower bound \(72^2b\) for a zero-row cell | \(\mathcal L\) at that height | \(\tfrac14\mathcal L\) (pattern \((0,0)\)) | \(\tfrac12\mathcal L\) (other patterns) |
|---:|---:|---:|---:|---:|---:|
| 68 | 0.08764 | 2,021.8 | 20.43 | 5.11 | 10.22 |
| 181 | 1.86894 | 11,301.1 | 20.81 | 5.20 | 10.41 |
| 199 | 10.51391 | 22,343.0 | 20.45 | 5.11 | 10.22 |

Even at height \(10^6\), \(\mathcal L\le32.9\). So in these classes essentially the whole height of every cell must be carried by "all" places or by places with an exact proportionality. In the rows \(\pm R\) and with \(\mathfrak m=72\), that means the additivity relation or the relation with \(P_a=-P_{a'}\).

**What would finish (CONDITIONAL on two things).** (i) The same gap statements at 2, 3, 17, 181, 199 and the real place. (ii) A proof that the model of §3 has no rank-two solution, with its margin. Then every cell height would be at most (error terms)/(margin), far below the lower bounds in the table, and the three classes would be excluded outright. I could not supply (ii).

## 7. What blocks, and what generalises

**The block.** The model's configuration space is nine vectors in the plane up to rotation and scale, 16 dimensions, and infeasibility is a non-convex statement. For fixed vectors the mass problem is convex (a linear programme), so a proof would be a family of dual certificates covering that space. Three routes were tried.

- *Line-by-line analysis.* Closed: one line has an open set of shapes (§4.2).
- *Global numerical search.* Gives CHECKED only.
- *Exact relations from Theorem 2.* Each cell needs a proportionality for every pattern that carries mass, which is at least three real equations per cell, 27 or more on 16 unknowns. A case-by-case elimination over the choices of patterns is finite but was not carried out.

**Uniformity in \(d\).** Theorems 1 to 5 and Corollary 4 hold for every torsion-free rank-two class with the same absolute constants; \(d\) enters only through \(\operatorname{Reg}\) inside a logarithm and through the primes \(p\mid6d\), where the local statements are not yet proved. With rational torsion of order 2 or 3 the lattice statements hold on \(\Lambda/\text{torsion}\) after multiplying the points by the torsion order, at the cost of the factor in the depths at 2 or 3. Theorem 6 needs a modulus \(M\) with a boundary-only sieve result; the bounds scale like \(M^{-2}\).

**Rank three.** Theorem 1 becomes: three independent points deep at \(T\) have determinant divisible by \(\prod p^{J_p-i_p}\). A cell has only two pair sums per axis place, so the dichotomy of Theorem 2 is lost for single poles and survives only for transversal places (three sums) and corner places (four sums). The model has rank-three solutions already in the axis world (§4.3). No cap for rank three should be expected from this method without new input.

**Literature (two searches, not exhaustive).** I found no statement of Theorem 1 or of the dichotomy. The nearest results are: Silverman's conjecture and function-field theorem on common divisors of two elliptic divisibility sequences, whose number-field form is tied to Vojta's conjecture and concerns the gcd itself, not the excess depth bounded here; Stange's elliptic nets, which describe rank-two denominators; and, for height bounds, Checcoli–Veneziano–Viada (torsion-anomalous points of relative codimension one in CM powers, effective) and Veneziano–Viada (explicit bounds for points of rank \(\le N-1\) on *curves* in \(E^N\)). None covers rank-two points on a surface or a fourfold. Theorem 1 is an elementary index argument and I do not claim it is new. [Silverman](https://arxiv.org/abs/math/0402016) · [Stange](https://arxiv.org/abs/0710.1316) · [Checcoli–Veneziano–Viada](https://arxiv.org/abs/1204.1435) · [Veneziano–Viada](https://arxiv.org/abs/2006.02538) · [Viada, survey](https://arxiv.org/abs/1609.04607)

**A remark on the brief.** The local shape list there omitted the corner configuration; it is the configuration that realises the T-row shape. The six "budget identities" are, in this language, the floors for \(P_a+P_b\).

## 8. Files

Run from this folder; `GP` is the PARI binary named in the brief. Python needs only numpy.

| File | Content |
|---|---|
| [layers.py](layers.py), [layers.txt](layers.txt) | the 50 admissible level sets |
| [atoms.py](atoms.py) | atoms, Gram contributions, guaranteed depths, test vectors |
| [solver.py](solver.py) | joint search over vectors and masses |
| [convex.py](convex.py), [varpro.py](varpro.py), [polish.py](polish.py) | fixed-configuration convex problem, descent, local polish |
| [ablate.py](ablate.py), [ablate_util.py](ablate_util.py), [lineonly.py](lineonly.py), [penalties.py](penalties.py), [fixedV.py](fixedV.py) | ablations, penalty distributions, early fixed-configuration test |
| [line_shapes.py](line_shapes.py) | sampling of single-line shapes |
| [conic.gp](conic.gp), [floorcheck.gp](floorcheck.gp), [consts.gp](consts.gp) | conic family, local depth check, constants |
| `*.txt` | outputs quoted above |
| `*.pkl` | solutions found by the searches (numpy arrays: vectors, then square roots of masses) |
| [model.py](model.py), [search.py](search.py) | first, line-level version of the model; superseded |

~~~sh
python3 layers.py
nice -n 19 python3 solver.py 2 single,all 150 11
nice -n 19 python3 ablate.py 2 single,all line 40 3
nice -n 19 python3 convex.py single,all 4000
nice -n 19 python3 convex.py single,trans,x,all 4000
nice -n 19 "$GP" -fq consts.gp < /dev/null
~~~
