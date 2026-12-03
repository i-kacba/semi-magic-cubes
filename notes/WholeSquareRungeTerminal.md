# The sixth-line minimum and its terminal cube gaps

Let \(Z=g_{22}\) for a sorted primitive grid of nine distinct positive integral roots with additive cubes. For a selected row let \(d\) be its root content and \(B\) its outer cube gap after dividing all its roots by \(d\). Write \(\Delta=Bd^3\) for the common raw outer gap and \(N=\Delta/H\), where \(H\) is the gcd of the two raw cube gaps measured from the first column. Use the same definitions after transposition for a selected column. On the other two parallel rows, divide the roots by \(d\) and compute the reduced fractions \(m/n=(y-x)/(z-x)\) and \(e/c=(y-x)(z-x)(z-y)\). Their determinants are \(D=m_1n_2-m_2n_1\) and \(V=e_1c_2-e_2c_1>0\). Put \(R_d(v)=d^3/\gcd(d^3,v)\) and
\[
  S=B^9 R_d(D)^3 R_d(V).
\]
For \(j=0,1,2\), let \(c_j\) be the gcd of the six roots outside column \(j\), and put \(W=c_0c_1c_2\). The same \(W,H,N\) serve for all three row choices. [Original two-point bound](WholeSquareRungeJoint.md)

**For every one of the six choices**,
\[
 \boxed{W^9 Z^{10}<81 N S^2,\qquad W^{81}Z^{90}<9^{18}S^{19}.}
\]
In particular \(Z<9^{1/5}(\min_\ell S_\ell)^{19/90}\). If \(Y_\ell=S_\ell/W_\ell^4\), the second inequality reads \(W_\ell^5 Z^{90}<9^{18}Y_\ell^{19}\). An effective global upper bound would follow from explicit \(K,\epsilon>0\) with \(\min_\ell S_\ell\le K Z^{90/19-\epsilon}\). It would give \(Z<(9^{18}K^{19})^{1/(19\epsilon)}\). In particular the quartic input \(S\le C Z^4\) on one row would give \(W^{81}Z^{14}<9^{18}C^{19}\). For bounded \(N\) the first inequality permits any exponent strictly below five for \(S\). With \(R_d(D)=R_d(V)=1\) it gives \(Z^{10}<81 B^{19}\le81X^{57}\), where \(X\) is the largest primitive root of the chosen line. [Full-grid theorem](../lean/WholeSquareRungeTerminal.lean)

## What the two axes contribute

A prime of \(c_j\) divides both retained roots of every row. Each omitted root is a unit at this prime because a zero there propagates by the rectangle identities to all nine cells. The gcd of the two root differences within any row is therefore coprime to \(c_j\). With omission \(j=0,1,2\), respectively, \(c_j\) divides \(n-m,n,m\) for both shifted rows. It consequently divides their determinant \(D\). It also divides the raw product of the three root differences on each row. Since \(c_j\) is coprime to \(d\), it divides the numerator of each reduced product and hence \(V\). The three \(c_j\) are pairwise coprime, giving \(W\mid D,V\) and \(\gcd(W,d)=1\). This is an absolute divisor in the original integer coordinates. The determinant budget therefore gives
\[
 W^4\Delta^2<9S.
\]
More generally, any divisor of \(D\) or \(V\) coprime to \(d\) gives its respective third or first power of credit. [Strip divisibility and grid bound](../lean/WholeSquareRungeCreditGrid.lean) · [General divisor inequality](../lean/WholeSquareRungeCredit.lean)

The terminal row has roots \(x,x+a,x+b=Z\) with \(0<a<b\), regardless of the seed row. Put \(f_s=3x^2+3sx+s^2\), so the two cube gaps are \(a f_a,b f_b\). For \(F=ab(b-a)(a^2-ab+b^2)\), subtraction and a second elimination give the exact identity
\[
 F=3b(b-a)(af_a)+(3x+2a-b)\bigl(b(af_a)-a(bf_b)\bigr).
\]
Hence \(H\mid F\) and \(0<F\le b^5\). Also \(W\mid ab(b-a)\) because each retained pair contributes its terminal root difference. A prime of \(W\) cannot divide \(H\), since that would make the terminal row's three cubes congruent despite its omitted root being a unit. Thus \(WH\le b^5\). Finally \(\Delta=b(Z^2+Zx+x^2)>bZ^2\), giving
\[
 W Z^{10}<N\Delta^4.
\]
Combining this with the fourth-power credit proves the first boxed inequality. Since \(d^3\mid H\), one has \(N\le B\), and both residuals are positive integers. Therefore \(N^9\le S\), which gives the second boxed inequality. This argument uses original gaps at every prime and the largest integral roots on both axes. [Elimination and bounds](../lean/WholeSquareRungeTerminal.lean)

For a row and a column their coprime contents divide the common intersection root as a product, hence \(d_r d_c\le Z\). Their two raw outer gaps each exceed \(Z^2\). It follows that \(B_r^9 B_c^9>Z^9\). At least one entire orientation has every uncredited score exceeding \(Z^{9/2}\). [Intersection divisibility](../lean/WholeSquareRungeJointGrid.lean) · [Transverse floor](../lean/WholeSquareRungeCredit.lean)

## How much absolute divisibility can buy

If \(F_i\) is the product of the three *raw* root differences on complete row \(i\), let \(k_i=\gcd(d^3,F_i)\). Direct reduction gives
\[
 R_d(V)=\frac{k_1 k_2}{\gcd(k_1 k_2,F_1-F_2)}.
\]
Indeed \(V/d^3=(F_1-F_2)/(k_1k_2)\). The reduced slope determinant is the signed raw area of the two difference vectors divided by their two individual difference gcds. The alternating sum of the three raw areas equals the same mixed minor on both axes. The reduction to primitive coordinates retains the row-dependent gcd weights in this identity. [Mixed-minor identity](../lean/WholeSquareCoupledSecants.lean)

Even using **every** available factor of both determinants leaves a quantitative floor. Dividing \(S\) by \((|D|/\gcd(d^3,D))^3(V/\gcd(d^3,V))\) leaves precisely \(B^9d^{12}/(|D|^3 V)\). The two-point bound \(|D|^3V<9B^7(w_1w_2)^3\) forces
\[
 \frac{B^9d^{12}}{|D|^3 V}>\frac{\Delta^2}{9}
 \left(\frac{d}{\gcd(w_1,w_2)}\right)^3
\]
on a primitive grid, since \(d=\mathrm{lcm}(w_1,w_2)\). The weaker floor \(\Delta^2/9\) holds already for two rational shifted triples with \(w_i\le d\). On the existing Pell eight-root family both outer gaps are at least \(Z^3/512\) and the maximum is a marked cube. Both complete shifted pairs consequently have a fully credited score exceeding \(Z^6/(9\cdot512^2)\) for every admissible scale. The Lean implication takes the two gap inequalities explicitly. The existing Pell construction supplies them on the same family. [Fully credited floor](../lean/WholeSquareRungeCredit.lean) · [Two eight-root axes](../lean/WholeSquareRungeCreditEight.lean) · [Pell construction](../lean/WholeSquareRungeUpperEight.lean)

## Eight cubes with all six primitive line heights large

Fix the rectangle \((1,10;9,12)\). Choose rational pairs \(k^3-h^3=999,\ m^3-l^3=728\), with \(1<h<9,\ 1<l<10\), and fill in the additive array of values. The marked root pattern in sorted order is
\[
 \begin{pmatrix}1&l&10\\ h&*&k\\9&m&12\end{pmatrix},
 \qquad *^3=h^3+l^3-1 .
\]
Here the asterisk denotes the missing real root. The corner \(12\) is the maximum. All four outer lines are complete. Pick small compact real intervals for \(h,l\) whose interiors avoid the finitely many equality loci between cells. Require the two pairs additionally to reduce modulo 73 to the pairs given by the integer certificate with common scale 798. Its missing value is a noncube modulo 73, which enforces exactly eight cubes throughout these congruence classes. [Congruence certificate](../lean/WitnessSearch.lean) · [Eight-root grid bound with a central hole](../lean/WholeSquareRungeCreditEight.lean)

Let \(u,v\) be the respective common reduced denominators of the two new pairs. An integral difference of cubes forces equal reduced denominators within each pair. The two independent elliptic curves allow a sequence with \(u,v\to\infty\) and \(\log u/\log v\to1\), subject to both real intervals and both congruences. Here are the details of this external height argument.

* A positive rational pair is a point of infinite order on the corresponding Fermat cubic. Its real elliptic curve is connected. Multiples of an infinite-order point give an irrational rotation of its real circle. Take each of the two certified points as the generator and take indices \(1+em\) with \(e\) divisible by the order of its reduction modulo 73. Both curves have good reduction there. Returns on each progression to any fixed real open interval have bounded gaps by compactness of the circle. [Positive-pair proof](single_gap_limits.md)
* The tangent to the rational flex \(O=[1:1:0]\) cuts out \(3O\). Thus the plane hyperplane height of \(nP\) is \(3n^2\hat h(P)+O(1)\). On the chosen compact affine intervals this is \(\log u+O(1)\) or \(\log v+O(1)\), by primitive homogeneous coordinates. For a large common target \(T\), take a return index on each progression within bounded distance of \(\sqrt{T/(3\hat h(P))}\). The two log denominators are then \(T+O(\sqrt T)\). [Silverman, *The Arithmetic of Elliptic Curves*, Chapter VIII](https://doi.org/10.1007/978-0-387-09494-6)

Clear denominators by \(L=\mathrm{lcm}(u,v)\). The eight roots are primitive since one is \(L\) and each prime power of \(L\) is attained in a reduced denominator. The two outer gaps are exactly \(999L^3,728L^3\) and \(Z=12L\). For any full line, its content divides an old root \(cL\), \(c\in\{1,9,10,12\}\), and a new root whose reduced denominator is \(u\) or \(v\). Consequently its content is at most \(cL/u\) or \(cL/v\). For example \(e\mid cL,(L/u)t\) and \(\gcd(u,t)=1\) imply \(e\mid cL/u\) by Bézout. For an incomplete line the two known roots have common scale \(L/u\) or \(L/v\). The gcd of their primitive numerators has cube dividing 999 or 728 respectively, by their cube-gap equation and coprimality with their denominator. These bounds apply also to the largest integer \(d\) whose cube divides all three entries of the additive value line. That definition recovers the exact root content whenever all three entries are cubes.

All six line contents therefore satisfy \(d\ll L/\min(u,v)\), so all six normalized marked heights tend to infinity. Every \(B_\ell=\Delta_\ell/d_\ell^3\) satisfies \(B_\ell\gg \min(u,v)^3\). Since \(L\le uv\), for each \(\epsilon>0\) all six satisfy \(B_\ell^9\gg_\epsilon Z^{27/2-\epsilon}\). Four lines would require the missing central root to define their two-point determinants. Their \(B_\ell^9\) alone already exceeds the proposed subcritical size. The row and column through the center each have two complete complementary lines, so all four of their determinants are defined.

For the row comparison the two slopes are \((l-1)/9,(m-9)/3\). For the column comparison they are \((h-1)/8,(k-10)/2\). Their denominators are bounded below by \(v,v\) and \(u,u\), respectively, by reduction of the input coordinates. The two slopes differ strictly in each orientation by slope separation. Their real distance is bounded below on the compact intervals. Thus \(|D|\gg v^2\) in the row comparison and \(|D|\gg u^2\) in the column comparison. In either orientation the two raw products of differences, before clearing, differ by a positive amount bounded away from zero by monotonicity on the same intervals. At any admissible central-line scale their normalized difference is this amount times \((L/d)^3\). The determinant \(V\) is at least that difference since its two fraction denominators are positive integers. Thus all four defined absolute determinants tend to infinity. Even using their entire values leaves a score \(\gg Z^6\) in both orientations. [Slope and product separation](../lean/WholeSquareRungeJoint.lean)

The same interior family also escapes the earlier two gap-ratio bounds. The single strip formed by the two original columns has exact content \(L/u\). Each other column pair contains one old column and the new column, so it contains a root with denominator \(u\) and one with denominator \(v\) before clearing. Its content is coprime to \(L\) and divides a fixed old numerator, hence is bounded. The row case gives \(L/v\) for the original pair. Consequently \(W_cW_r\ll L^2/(uv)\le L\), up to a fixed constant. The same complete terminal lines give the three usual cube divisibilities into the reduced shape coordinates, and the full raw gap gcd is one for this fixed rectangle. The two gap-ratio scores are therefore at least their corresponding raw outer gaps, both of order \(Z^3\). Their quadratic cutoff ratios tend to infinity. Their cubed scores are also of order at least \(Z^9\), whereas their strip weights times \(Z^6\) are \(O(Z^8)\). All of these failures occur on the same sequence. [Earlier strip and ratio formulas](WholeSquareRunge.md) · [Fixed-rectangle gap gcd](WholeSquareEightGapContent.md)

This eight-cube construction satisfies all nine additive **value** identities and every cube-root identity on its eight marked positions. It leaves the global cube requirement at the central cell open in the full problem and violates it on this control family. The kernel checks the full-grid credit, terminal elimination, power estimates and the arithmetic implications for the eight-root charts. The elliptic height and real-return construction is a written proof. [Pinned declarations and source hashes](../evidence/WholeSquareRungeTerminal_kernel.log)
