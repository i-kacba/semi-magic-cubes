# Fourth-power classes of the nine rectangle gap products

In a positive sorted primitive additive grid of cube roots, omit row \(i\) and column \(j\). Denote the kept rows by \(r<s\) and the kept columns by \(c<d\). Write \(V_i\) for the actual cube-value gap of the two rows and \(H_j\) for that of the two columns. All nine charts use the same three gaps on each axis. If \(A=g_{rc}g_{sd}\), \(B=g_{rd}g_{sc}\), and \(M_{ij}=\gcd(A,B)\), the identity is
\[
B^3-A^3=H_jV_i,\qquad
D_{ij}=(B/M_{ij})^3-(A/M_{ij})^3=H_jV_i/M_{ij}^3>0.
\]
The two products \(A,B\) have a common factor \(d_rd_se_ce_d\), where \(d_r,d_s\) and \(e_c,e_d\) are the physical line contents. Consequently \(M_{ij}\) is that factor times the gcd of the two opposite products in the cell residuals \(c_{uv}=g_{uv}/(d_u e_v)\). This correction is distinct from the gcd of the four individual corner roots. [Arithmetic and residual formula](../lean/WholeSquareRectangleGapClasses.lean) · [Omitted-cell charts](../lean/WholeSquareNineCornerCharts.lean)

## What the six-gap product determines

Fix a prime and take all exponents in \(\mathbb Z/4\). Use \(h_j,v_i,m_{ij},d_{ij}\) for the exponents of \(H_j,V_i,M_{ij},D_{ij}\), respectively. Put \(\Delta=(\prod H_j)(\prod V_i)\), with exponent \(\delta\). Then
\[
d_{ij}-m_{ij}=v_i+h_j,\qquad
\prod_i D_{i,\sigma(i)}\,\bigl(\prod_i M_{i,\sigma(i)}\bigr)^3=\Delta
\]
for every matching \(\sigma\). The corrected exponent table satisfies every additive rectangle identity and all six corrected transversal sums equal \(\delta\). An additive table has a reference entry and four independent row and column differences. In \(\mathbb Z/4\), multiplication by three is invertible, so \(\delta\) fixes its reference level once the differences are supplied:
\[
d_{ij}=m_{ij}+3\left(\delta+\sum_k(v_i-v_k)+\sum_\ell(h_j-h_\ell)\right).
\]
Thus a uniform bound on the fourth-power cofactor of \(\Delta\), plus finite prime support for the two chosen correction-and-contrast terms, suffices. For example, if all these residues vanish outside a fixed finite prime set \(S\), each chosen cofactor is at most \(\prod_{p\in S}p^3\). A numerical bound on \(\Delta\) itself also suffices directly, since \(D_{ij}\le H_jV_i\le\Delta\). The issue with \(\Delta=CW^4\) is the freedom in \(W\).

Given a first chart \((i,j)\), the exact transfer to \((k,\ell)\) uses just the mixed contrast
\[
d_{k\ell}-d_{ij}=m_{k\ell}-m_{ij}+(v_k-v_i)+(h_\ell-h_j).
\]
For a disjoint pair, this says that, with bounded first cofactor and bounded \(M\) correction classes, boundedness of the second is equivalent to boundedness of the fourth-power class of \(V_kH_\ell/(V_iH_j)\). The global product fixes the sum of the two remaining classes on a transversal through the first chart. Their opposite exponents can cancel at arbitrarily large primes in the local controls below. [Exact transfer lemmas](../lean/WholeSquareRectangleGapClasses.lean)

A marked row of content \(d_r\) gives \(H_j=d_r^3\widehat H_j\), with \(\widehat H_j\) the gap on its primitive roots. A bound \(V\) on this row's polar coordinate bounds the primitive height by \(X=3V^2\). At every prime exceeding \(X^3\), all the \(h_j\) have the same value \(3v_p(d_r)\) modulo four. Thus one polar bound controls the horizontal contrasts. The vertical contrasts and the \(M\) corrections still enter the formula. [Primitive line gaps](../lean/WholeSquareRectangleGapClasses.lean) · [Polar height and exact menu](../lean/WholeSquarePolarCompletion.lean)

## Full local tables with exact integer fourth-power products

Write the prescribed cube values as \(x_{ij}=R_i+C_j\). In both constructions the nine integers are distinct and the axes are strictly increasing. At every prime in the indicated range, each value is congruent to a nonzero cube with unit derivative. Hensel lifts all nine roots to units, and every additive equation holds in the local field, including the equation through the omitted centre. Both opposite products are therefore units in all nine charts. Their common local normalization may be taken to be \(M_{ij}=1\).

- Let \(L=7\cdot3458^3\), and define \(t=q(4+6Lq+4L^2q^2+L^3q^3)\), so \(1+Lt=(1+Lq)^4\). Take \(R=(0,7t,26t)\) and \(C=(1,8,8+7Lt)\). The six-gap product is exactly \([7\cdot3458\cdot t(1+Lq)]^4\) as an integer, since \(7\cdot26\cdot19=3458\). For \(q=p>19\), the omitted-index vertical depths are \((1,1,1)\) and horizontal depths are \((1,0,0)\). Hence all nine charts have nonzero exponents, with each row of the exponent table equal to \((2,1,1)\). The vertical gaps have the same ratio as those of the cubes \(1,8,27\).
- Take \(t=q(q+2)\), \(R=(0,t,t+t^2)\) and \(C=(1,1+16t,1+16(t+t^2))\). Both axes have omitted-index depths \((2,1,1)\) for \(q=p>7\). The global product is the exact integer fourth power \([8t^2(q+1)]^4\), and \(H_0V_0=(2t)^4\) is already a fourth power. The unique zero exponent is at \((0,0)\). Every possible second chart with both omitted indices different has exponent two. This tests the global relation together with one supplied fourth-power class.

The local computations use \(q=p\) only to specify the depth. For a finite additional list of primes, one can take \(q\) divisible to high enough order at each of them and to order one at the indicated fresh prime. At each additional prime the value tends to the corresponding nonzero seed cube, so Hensel gives local roots there as well. The displayed global fourth-power identities hold for every integer \(q\). [Lean local tables and exact products](../lean/WholeSquareRectangleGapLocal.lean)

There is also a fixed marked row variant of the first pattern. Set \(s=1+p\), \(t=s^4-1\), \(R=(0,t,t+t^2)\), and \(C=(1,8,27)\). The first row is fixed to \((1,2,3)\), whose reduced polar last coordinate is 7. The six-gap product is \(3458(ts)^4\). For \(p>26\), the horizontal depths are zero and the vertical depths are \((2,1,1)\). The same unit lifts give all nine local cubes. Thus a fixed marked polar line and fixed global cofactor still allow a fresh obstructing prime in every chart. [Fixed line and cofactor](../lean/WholeSquareRectangleGapLocal.lean)

These constructions do not supply a single table with all nine roots rational. They exclude deriving the two bounded classes from the global product equation and the stated local tests. The remaining global question is whether simultaneous rational cubeness forces a bound on the corrected mixed contrast for a disjoint pair, or supplies some other uniform bound on those two classes. [Pinned kernel](../evidence/WholeSquareRectangleGapClasses.kernel.log)
