# Common-sum primes and the Fermat group

The two degree-three cycles of a common-sum square need not have the same elliptic group sum modulo a prime dividing the common sum. More strongly, primitive exact local models with \(S=11^e\) leave all three mixed moments \(11\)-units at arbitrary depth. They can avoid every nonzero integer combination of subcritical coefficient height simultaneously.

## Projective reduction and what the chord law gives

At \(p\mid S\), a nonzero reduced triple gives a projective point of \(a^3+b^3+c^3=0\). The three partials show smoothness for \(p\ne3\). At \(p=3\) the equation is \((a+b+c)^3=0\), so there is no smooth elliptic group on that reduction. At \(p=2\) it is smooth, but the short Mordell chart below is unavailable. At both \(2\) and \(3\) cubing is the identity on the residue field, so the matched coordinate blocks become ordinary translates and every mixed moment vanishes modulo \(p\). This argument gives no arbitrary-depth assertion at those primes. When the sum is even, a nonzero binary triple has exactly two ones. The two partitions have the same number of nonzero triples because they have the same total number of ones. They also have the same number of ones in each named coordinate. These counts determine the numbers of each of the three projective points, even when some zero triples are omitted. The group sums at two therefore coincide by equality of the point multisets.

Global primitivity only requires a unit somewhere. It does not ensure a nonzero representative in each line. If \(v_p(S)<3\), an all-zero reduced line is impossible. At higher depth a primitive reduction can have a zero row and column, as in the signed root table with first row and column zero and complementary block \(\bigl(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\bigr)\). If a line is divided by \(p^r\) to make its reduction nonzero, its normalized cube sum is \(S/p^{3r}\). Its point lies on the Fermat curve precisely when \(3r<v_p(S)\). Even when this holds on every line, different normalizations can destroy equality of the shared coordinates in the chosen representatives.

Take the group origin \([1:-1:0]\) on the smooth Fermat curve. For any pairing of the two cycles \(P_i,Q_j\), their chord third points are \(-P_i-Q_{\sigma(i)}\). If inputs coincide the chord is the tangent and the same formula holds with multiplicity. Their sum is
\[
-\sum_i P_i-\sum_i Q_i
\]
for every \(\sigma\). Thus the equality between the three residual group sums, obtained by matching on each coordinate in turn, holds for arbitrary degree-three cycles. To obtain further information one needs an additional constraint on the residual points. The reductions of an eight-cube configuration at a prime where its missing value is a local cube give the same chord identity. [Smoothness algebra, scaling and residual sums](../lean/WholeSquareMatchedFermat.lean)

## Six distinct points disproving equality of the two group sums

In the matched coordinates from the projection theorem, take over \(\mathbb F_{11}\)
\[
x=(1,7,5),\qquad y=(7,9,3),\qquad z=(5,3,6).
\]
Their cubes are \(U=(1,2,4)\), \(U+1\), and \(U+3\), so all six matched triples sum to zero. The three moments \((A_{xy},A_{yz},A_{zx})\) are \((1,5,8)\). All nine residues are units. In characteristic different from \(2,3\) use the invertible projective change
\[
[X:Y:W]=[-12c:36(a-b):a+b]
\]
to \(Y^2W=X^3-432W^3\). It sends the chosen Fermat origin to the Weierstrass origin. All six points in the example lie in its affine chart and are distinct:
\[
P=((6,2),(5,10),(8,5)),\qquad Q=((2,4),(9,0),(2,7)).
\]
On the actual Weierstrass group, \((6,2)+(5,10)=(9,0)\), and \((2,7)=-(2,4)\). The signed difference of the two cycle sums is therefore \((8,5)\ne O\). The total of the two cycles is also the same nonzero point, since $(9,0)$ has order two. The failure occurs with individually nonzero representatives and without projective collisions. [Residues and group law](../lean/WholeSquareMatchedFermat.lean)

## Exact local grids with an arbitrarily deep sum

For \(S=11^e,\ e\ge2\), use the exact integer cube values in the three blocks \(U,U+12,U+S-19\), with \(U=(1,2,4)\). They are all positive and distinct, and the six sums are exactly \(S\). The value \(1\) gives a genuine rational root and primitive support. All nine values have integral \(11\)-adic cube roots with the displayed unit residues, by Hensel. Consequently the three mixed moments are all \(11\)-units, regardless of \(e\). Earlier common-sum controls make a private prime arbitrarily deep in one root while keeping that prime away from \(S\). Here the deep prime occurs in \(S\) itself, while every root is a unit. [Exact local lift](../lean/WholeSquareMatchedFermat.lean) · [Earlier local controls](WholeSquareTransversalSum.md)

These are local integral roots of positive integer values. They can also satisfy any prescribed finite collection of other local root tests on the same integer values. Choose \(e\) divisible by three, \(U_0=1\), and make \(U_1,U_2,B\) congruent to \(1,1,-2\) at sufficiently high precision at each additional prime \(q\), where \(B\) is the second-block offset. Put \(C=S-1-U_1-U_2-B\). At those primes the three blocks reduce to cubes of \(1,-1,11^{e/3}\) in the required precision, and are all units. Modulo \(27\) suffices at \(3\); ordinary Hensel applies at the other primes. Apply CRT with the prescribed digits of \(U_1,U_2,B\) at \(11\). With combined modulus \(T\), choose representatives for \(U_1,U_2,B\) in \([T,2T),[2T,3T),[4T,5T)\), respectively. If \(S\) is sufficiently large relative to \(T\), all three blocks \(U,U+B,U+C\) are positive and pairwise disjoint. Their real values give positive distinct cube roots, while simultaneous rationality of the roots remains the global requirement.

## Exact coefficient scale for a combined moment

For \(11\)-adic digits, keep \(U_0=1\), keep \(B\equiv12\) fixed to the relevant precision, and set \(C=S-1-U_1-U_2-B\). On the residue ball at the example, write \(A=(A_{xy},A_{yz},A_{zx})\). Its first-digit changes with respect to \(U_1,U_2\) are
\[
D_1=(6,10,6),\qquad D_2=(0,1,10)\pmod {11}.
\]
The three vectors \(A,D_1,D_2\) have determinant \(7\) modulo \(11\). These digits can be computed without a smoothness assumption beyond the root units. When a cube value changes by \(11^d t\) in its first differing digit, its root changes by \(11^d t/(3r^2)\) in that digit, with \(r\) the fixed residue of the root. This follows by factoring the difference of the two cubes. The area formula is bilinear, so first digits of \(A\) follow by varying each argument separately.

Fix precision \(11^K\) and an integer coefficient vector \(c\ne0\) of maximum norm at most \(L\). Let \(j\) be the largest exponent such that \(11^j\) divides all three coefficients. If \(j<K\), the primitive coefficient vector \(c'=c/11^j\) either has \(c'\cdot A\ne0\) modulo \(11\), or has unit derivative in at least one of the two variable digits. In the latter case, after fixing the other parameter, at most one class of the variable parameter modulo \(11^{K-j}\) satisfies \(c'\cdot A=0\) to that precision. Two distinct classes would give a first differing digit with nonzero derivative. Among all lifts of the two parameters modulo \(11^K\) in the given residue ball, the bad fraction is therefore at most \(11^{j+1-K}\).

There are at most \(27(L/11^j)^3\) nonzero coefficient vectors divisible by \(11^j\) in that box, for \(11^j\le L\), and none otherwise. Thus the union of the bad fractions is bounded by
\[
27\cdot11^{1-K}L^3\sum_{j\ge0}11^{-2j}<300 L^3/11^K.
\]
If \(300L^3<11^K\), some choice of parameters avoids **all** those combinations. The condition ensures \(L<11^K\), so the omitted case \(j\ge K\) cannot occur. This counting argument is external to Lean. The first-digit identities and the nonzero determinant are kernel-checked. [Digit certificates](../lean/WholeSquareMatchedFermat.lean)

Take \(K\le e-2\), with a larger fixed margin if using CRT for additional primes. In particular with \(K=e-O(1)\), the local obstructions persist for any coefficient bound \(o(S^{1/3})\). For actual integer squares each \(|A_{uv}|<Z^2\le S^{2/3}\); hence a nonzero combination with \(\|c\|_\infty\le C_c S^\beta\) and a divisor \(m\ge c_0 S^\gamma\) would give \(c_0 S^\gamma<3C_c S^{\beta+2/3}\). A strict saving requires \(\beta+2/3<\gamma\). For \(m\mid S\), \(\gamma\le1\), and this saving implies \(3\beta<\gamma\). Choosing \(K=\lfloor\gamma e+\log_{11}(c_0)\rfloor-O(1)\) then allows the digit avoidance at large \(e\) and prevents any such divisor of the combined moment in the local models. The coefficient exponent one third is also the scale of the elementary pigeonhole argument on three coefficients modulo $m$. That argument can yield a combination that is zero as an integer, and even with nonvanishing it gives no strict power saving at $m$ comparable to $S$. The arithmetic gap is a global estimate using simultaneous rationality beyond these finite local tests, or a divisor source outside the support of \(S\). The Fermat chord identity supplies neither estimate.
