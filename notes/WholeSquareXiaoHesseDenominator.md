# The Hesse denominator after removing transversal contents

Take the crossed root table \(g^\times_{ij}=U_i r_{ij}V_j\) of a positive primitive sorted grid. Here \(U_i\) are the row gcds and \(V_j\) are the column gcds after removing the row gcds. Write
\[
 A=\prod_iU_i,\qquad C=\prod_jV_j,\qquad P=AC,\qquad B=\prod_{ij}r_{ij},\qquad M=P^3B.
\]
Let \(L\) be the common row and column sum of the **crossed cubes**, and \(S\) the common sum of the cubed **transversal scores**. Thus \(s=S/M=a/b\) in lowest terms, with \(a,b>0\). Put
\[
 Q=\frac{P^3}{\gcd(P^3,L)}.
\]
The exact comparison, including the primes dividing the axial gap product \(\Delta\), is
\[
 \gcd(P^3,S)=\gcd(P^3,L),\qquad
 \frac{b}{\gcd(b,B)}=Q,\qquad
 b\mid B\,\gcd(L,K),\qquad b\le B^{13},
\tag{1}
\]
where \(K\) is the product of the absolute values of the nonzero complementary cube minors of \((r_{ij}^3)\). In particular the entire part of \(b\) beyond \(B\) is determined by the ordinary common sum and the removed factors. [Gcd removal](WholeSquareXiaoMatching.md#an-effectively-finite-slice-with-moving-matching-support) · [Minor charge](WholeSquareXiaoHeight.md#what-primitivity-gives-at-a-prime)

## Exact cancellation at every prime

Fix a prime \(p\). At most one \(U_i\) and at most one \(V_j\) can be nonunits. Indeed, two nonunit rows would give \(L\equiv0\), and the column sums would force the remaining row to vanish modulo \(p\), against primitivity. The column assertion is symmetric. Each \(U_i^3\) and \(V_j^3\) divides \(L\). It also divides \(S\), by evaluating \(S\) on the opposite parity, where each transversal contains one entry of the corresponding stripped row or column. This proves equality of the truncated valuations in (1) at a prime occurring on at most one side.

At an overlap write \(u=v_p(U_i)>0\), \(v=v_p(V_j)>0\), and move the intersection to the upper left. Denote the **cube** entries in cyclic order by
\[
 \begin{pmatrix}T&x&y\\ z&d&e\\ w&f&h\end{pmatrix}.
\]
The complementary four entries are units. Otherwise, since their two-by-two row and column sums are zero modulo \(p\), a vanishing entry would force the other three to vanish. We have \(p^{3(u+v)}\mid T\), \(p^{3u}\mid L,x,y\), \(p^{3v}\mid z,w\), and \(d+f=L-x\), \(e+h=L-y\). Therefore \(fh-de\) is divisible by \(p^{3u}\). Using \(z+w=L-T\) in the score sum gives
\[
 S=Txy+zde+wfh\equiv Lde\pmod {p^{3(u+v)}}.
\]
As \(de\) is a unit, the valuations of \(S,L\) agree after truncation at \(3(u+v)\). This argument uses no restriction on the residue characteristic. It uses both score traces globally, since in the one-sided cases the trace on the opposite parity contains the removed factor in every term.

Compare \(v_p(b)=(v_p(P^3)+v_p(B)-v_p(S))_+\) with \(v_p(Q)=(v_p(P^3)-v_p(L))_+\). When \(v_p(Q)>0\), the congruence gives \(v_p(S)=v_p(L)\) and \(v_p(b)=v_p(B)+v_p(Q)\). Otherwise \(v_p(b)\le v_p(B)\). This proves the exact quotient in (1). Also \(v_p(L)\ge3\max(u,v)\), so \(v_p(Q)\le3\min(u,v)\le v_p(L)\). Thus \(Q\mid L\). The earlier minor-charge theorem gives \(P^3\mid LK\), so \(Q\mid K\). Its bound \(K\le B^{12}\) yields (1). The exponent 13 bounds the integer size. Prime divisibility uses \(B\gcd(L,K)\).

## The two opposite gaps at a common scale prime

For \(p^n\parallel Q\) with \(n>0\), both scale depths \(u,v\) are positive and \(n\le3\min(u,v)\). The crossed row and column carrying these scales meet in a unique cell. In physical coordinates their union consists of that cell and the four cells in the complementary rectangle. Each of the four complementary cubes is divisible by \(p^n\). Additivity lets us compute the row gap and column gap opposite the intersection within that rectangle, so each gap is divisible by \(p^n\). The intersection cube carries both scale factors and is divisible by \(p^{2n}\). The assignment extends through ties in the score triples. [Prime location on a full grid](../lean/WholeSquareXiaoHesseCharge.lean)

Let \(G_v,G_h\) be the respective least common multiples of the three vertical and the three horizontal cube gaps. The resulting simultaneous budget is
\[
  Q\mid\gcd(L,G_v,G_h),\qquad Q^2\mid\Delta.
\]
This improves the condition from the product of six gaps by requiring the full power in **each** axis. Each axis lcm divides the corresponding product of gaps, which gives the square divisibility. If every prime of \(Q\) is carried at the same crossed position, the full \(Q^2\) divides that cell's cube and \(Q^2\le Z^3\). The hypothesis in this last bound refers to the prime support of \(Q\) and the two removed scale factors at the selected position.

The four incident gaps are units at every \(p\mid Q\). The four physical arms belong to the complementary crossed block. They are units because the vanishing crossed row and column force that block to have zero margins modulo \(p\), and one zero entry would contradict primitivity. Every incident gap can be evaluated between the intersection and one of those arms. Let \(C_v,C_h\) be the gcds of the gaps on each axis. Coprimality with \(C_v C_h\) makes the bound more precise:
\[
  Q\mid\gcd\!\left(\frac{L}{\gcd(L,C_v C_h)},\frac{G_v}{C_v},\frac{G_h}{C_h}\right).
\]
This estimate removes common axial content also from the ordinary cube sum, regardless of how the primes of \(Q\) are distributed among the nine crossings.

The exact cancellation gives \(P^3\mid LQ\). The height proof accepts this divisibility as its scale input and gives \(Z^6\le3QB^9\) on the full grid type. For example, on \(b\le b_0\), a reverse estimate \(B^2\le CZ\) would give \(Z^3\le9b_0^2C^9\). The axis gcd and the single-position estimate bound the excess but leave an upper estimate \(QB^9\le C Z^{6-\varepsilon}\) open. Here \(Q=b/\gcd(b,B)\) is the Hesse denominator excess. The earlier inert cofactor is the quotient `cofactor / inertPart` in `afterInert` and has its own height criterion. [Shared height proof](../lean/WholeSquareXiaoHeight.lean) · [Earlier inert cofactor](../lean/WholeSquareDoubleLineCofactorAspect.lean)

## The two integral Hesse triples

Write \(R_i=\prod_j r_{ij}\) and \(T_j=\prod_i r_{ij}\). The two original integer score triples are \(E_i=U_i^3 C R_i\), \(O_j=V_j^3 A T_j\). Their common product is \(P^3B\). The two Hesse equations after cancellation are exactly
\[
 b\sum_i U_i^9 R_i^3=a A^3 B,\qquad
 b\sum_j V_j^9 T_j^3=a C^3 B.
\tag{2}
\]
Equivalently the two triples \((U_i^3R_i/A)_i\) and \((V_j^3T_j/C)_j\) have product \(B\) and cube sum \(aB/b\). The reduced denominator of that cube sum is \(Q\). The row comparisons also give an archimedean bound in this direction. For \(k\ne i\), \(U_i\le U_k R_k\). Multiplying over the two other rows gives \(U_i^3R_i/A\le B\). Each of the three terms of the cancelled cube sum is therefore at most \(B^3\), so \(s\le3B^2\) and \(a\le3B^{15}\). This cancellation distinguishes the content of each projective triple from the six crossed line contents. If \(G_+,G_-\) are the gcds of the two integer triples, the primitive products are \(bD_\pm=M/G_\pm^3\). In particular
\[
 \frac B b = D_+\left(\frac{G_+}{P}\right)^3
            = D_-\left(\frac{G_-}{P}\right)^3.
\]
A uniform bound for the individual content ratios or the two minimal-model pole denominators remains open. [Primitive triple and minimal-model equations](WholeSquareRationalHesseDescent.md#exact-component-and-formal-group-depths)

## An eight-root obstruction and the exact missing equation

The existing ellipse supplies eight positive integer root polynomials of degree two on an unbounded progression, with all nine additive cube values positive and distinct. The ninth value \(W\) is a degree-six polynomial and is a noncube when the parameter is \(-1\bmod31\). The eight known root polynomials are pairwise coprime over \(\mathbb Q[n]\), certified by their distinct irreducible reductions modulo 13. For every pair, Bézout and clearing constant denominators bound the gcd of their evaluations uniformly in \(n\). Each crossed row and column contains at least two known roots. Thus every removed gcd is bounded uniformly, even if a ninth integral cube root is permitted when defining the gcd. This is also true if the partial table is first made primitive by its known-root gcd, since that gcd is bounded and its cube divides \(W\).

For this comparison define the residual product on the eight known cells by the same two steps, omitting the missing root when taking gcds. The resulting product is of order \(n^{16}\), hence of order \(Z_8^8\) for largest known root \(Z_8\asymp n^2\). Alternatively use the positive real ninth root \(W^{1/3}\) and remove only positive **integer** factors from each crossed row and column. The full algebraic residual product is then of order \(n^{18}\), or \(Z^9\), with \(Z\asymp n^2\). These estimates rule out a subcritical reverse bound for either relaxation. The real parameter \(s\) stays in a bounded interval on this sequence, because the nine roots have comparable sizes. The two cubed-score traces, common cubed product, and exact nonzero difference \(\Delta\) of the second coefficients all hold on these tables. Distinctness within each triple can also be imposed by removing finitely many parameters, since the cube-score products use disjoint factor supports within a parity. [Polynomial coprimality and ninth obstruction](WholeSquareFibreHeight.md#the-branch-with-all-heights-growing)

Write \(M_8\) for the product of the eight known roots, so the common cubed product of either score triple is \(M_8^3W\). The extra equation, when imposed **over \(\mathbb Q\)**, is
\[
                         s^3 M_8^3 W = S^3 .
\tag{3}
\]
Equivalently one can impose the exact second-coefficient equation on the two **rational normalized discriminant marks**. With \(d=U_- - U_+\) oriented so that \(\Delta>0\), it reads
\[
                        d^3 M_8^6 W^2=\Delta^3,\qquad d\in\mathbb Q.
\tag{4}
\]
In fact \(d=\Delta/M^2\), and \(M=M_8W^{1/3}\). The second equation before rational normalization survives the eight-root family. Equation (4) with rational \(d\) forces \(W\) to be the cube of \(d M_8^2 W/\Delta\). Likewise a nonzero rational solution of (3) recovers \(W^{1/3}=S/(sM_8)\). The eight-root family satisfies both algebraic equations, and each rational condition is equivalent to the ninth lift. A subcritical bound on \(B\) on the full varying rational locus remains open. In particular (1) controls the denominator *by* the residues, while an upper bound on the residues sufficient to close the height argument remains open. [Normalized second coefficient](WholeSquareDiscriminantPair.md)

Lean checks the overlap congruence, exact truncated gcd, both rational forms of the ninth condition, and the denominator bound. It also checks the Hesse excess identity, divisibility into the reduced axis gcd, the full-grid square divisibility and height inequality, and the bound for a single crossing. The ellipse asymptotics use the written argument. [Denominator and audit](../evidence/WholeSquareXiaoHesseDenominator.kernel.log) · [Full-grid module](../lean/WholeSquareXiaoHesseCharge.lean) · [Full-grid audit](../evidence/WholeSquareXiaoHesseCharge.kernel.log)
