# Private sextic denominators and the choice of crossing

Let \(Z\) be the largest root of a full sorted primitive integer
grid. Mark a row and a column. Write \(d_h,d_v\) for their physical
contents, recovered by the exact sextic denominator formulas.
Let \(K_h,K_v\) be their outer cube gaps in their respective
primitive scales. Thus the raw outer gaps are \(K_hd_h^3,K_vd_v^3\).
Multiplying the two one-line inequalities gives
\[
                  Z^4<K_hK_v(d_hd_v)^3.
\]
For the two unmarked-row root denominators in units of \(d_h\),
let \(G_h\) be their gcd. Define \(G_v\) by transposing. Let
\(D,E\) be their full nonsplit parts. They are coprime factors
of the two marked contents. The crossed mixed-difference bound
\((DE)^3<3Z\) gives
\[
               Z^3<3K_hK_v\left(\frac{d_hd_v}{DE}\right)^3 .
\]
All nine markings satisfy the inequality. The divisor in this
calculation comes from the actual complementary rectangle.
[Exact sextic scales](../lean/WholeSquareSexticDenominators.lean) ·
[Mixed-difference bound](../lean/WholeSquareSexticCrossOverlap.lean) ·
[Cancellation](../lean/WholeSquareSexticPrivateCredit.lean)

## Both opposite-axis minors credit the private widths

For marked content \(d\) and widths \(a,b\) on its other two lines,
put \(G=\gcd(a,b)\) and \(P=d/G\). Exactly
\[
                       P=(d/a)(d/b).
\]
Indeed \(d=\operatorname{lcm}(a,b)\). The factor \(d/a\) divides
every root of the marked line and of the line of width \(a\).
The other factor does the same for the line of width \(b\).
They are coprime. With full contents \(d_r,d_i,d_k\) on the three
lines, the factors are \(\gcd(d_r,d_i)\) and \(\gcd(d_r,d_k)\).
Thus each private prime power can occur in two marked scales,
while the remaining shared width occurs in a unique marked scale.

The private product on the horizontal axis divides **both** signed
Runge minors on the vertical axis, and is coprime to the vertical
scale. The two minors compare the two columns complementary to
the marked column, with their ordinary reduced first-step ratios
and their reduced fractions for the product of the three root
differences in marked units. The existing strip theorem applies to
the two strips just identified. Its argument uses the full grid.
The transpose gives the other credit for the same marked crossing.
[Strip credit](../lean/WholeSquareRungeCreditGrid.lean) ·
[Private-scale identity and actual perpendicular minors](../lean/WholeSquareSexticPrivateCredit.lean)

Write \(T=P_hP_v\), \(S=G_hG_v/(DE)\), \(K=K_hK_v\), and let
\(S_h,S_v\) be the two actual Runge scores, with their signed
minor residuals as in the terminal bound. The two perpendicular
credits give \(T^4 Z^8<81S_hS_v\), and the previous section gives
\(Z^3<3K(TS)^3\). Raising these bounds to degrees four and
three cancels \(T^{12}\) and gives
\[
                  Z^{36}<3^{16}K^4 S^{12}(S_h S_v)^3 .
\]
For example a cap \(K^4S^{12}(S_hS_v)^3\le C Z^{35}\) on one of
the nine pairs gives \(Z<3^{16}C\).
The matched-corner bound \(N^3<3Z^2\) from the overlap note gives
an alternative \(Z^{32}<3^{16}K^4U^{12}(S_hS_v)^3\), with \(U\)
only the unmatched split overlap. The **same** private credit
applies to that branch. Neither sufficient cap is uniform so far.
[Runge scores](WholeSquareRungeTerminal.md) ·
[Matched phase budget](WholeSquareSexticCrossOverlap.md) ·
[Power cancellation](../lean/WholeSquareSexticPrivateCredit.lean)

The matched-corner inequality can retain the complementary line
contents. Let \(F\) be the product of the full contents of the
two unmarked rows and the two unmarked columns. Both corner
products are multiples of \(F\), since any row and column
contents are coprime. Put \(A'=af/F\), \(B'=bc/F\) for the
opposite products in the complement. At an active prime on the
marked row, the full contents of the two unmarked columns
are units. Clearing either unmarked row by its reduced width
gives its primitive row times a unit scalar at this prime.
Consequently \((A')^3\equiv(B')^3\pmod{p^{3k}}\), where \(k\)
is the full horizontal overlap exponent. Both products are
units at \(p\), and their ratio still tests the same phase.
Transposition proves the vertical assertion. The linear and
quadratic factors therefore carry the same credits after division
by \(F\):
\[
                  N^3\mid3(B'-A'),\qquad U^3\mid(A')^2+A'B'+(B')^2 .
\]
In particular \(FN^3<3Z^2\) and \(F^2U^3\le3Z^4\). The first
inequality yields the stronger written bound
\[
                 F^4 Z^{32}<3^{16}K^4 U^{12}(S_h S_v)^3 .
\]
The algebraic cancellation in Lean allows the extra factor \(F\).
[Primitive cell factors](../lean/WholeSquarePhysicalScale.lean) ·
[Phase factorization](../lean/WholeSquareSexticCrossOverlap.lean)

## Exact residual of the two transverse minors

Fix \(p>3\) split, with an active overlap on a marked row of depth
\(e\). In each of its two complementary rows every root has the
same valuation, since its reduced denominator in marked units is
the same at all three columns. By primitivity at least one such
depth is zero. Write the depths of the two complementary rows
as \(0,f\), with \(0\le f<e\). Set \(s=p^f,t=p^{e-f}\).
In two compared columns their roots, in the order unit row,
lower-depth row, marked row, can be written
\[
                    (a,sb,stc),\qquad (A,sB,stC)
\]
with \(a,b,A,B\) units. The horizontal phase is unmatched on
this pair of columns precisely when \(aB-Ab\) is a unit.
The overlap contributes depth \(e-f\), and the private part
contributes depth \(f\). Any marked column has unit content at
\(p\). Each compared column has a root difference that is a unit,
so reducing its ordinary slope cancels no power of \(p\).
The two products of its three root differences are \(p\)-integral
in the marked column units. Hence reduction of their fractions
also has no effect on the valuation of the perpendicular minor.

The signed ordinary determinant based at the marked row is
\[
 s\big[(a-stc)(B-tC)-(A-stC)(b-tc)ig].
\]
It has valuation exactly \(f\) in the unmatched case. If \(f>0\),
the signed step-product minor after dividing by \(s\) reduces to
\(a^2b-A^2B\). Cube additivity gives \(a^3=A^3\bmod p\), so this
second residue is also a unit when \(aB-Ab\) is a unit. Thus
**both perpendicular minors have exactly the private depth and
zero further credit** for the shared mismatch when \(f>0\).
Changing the order to the sorted row order changes at most the
signs of the two polynomials.

If \(f=0\), the ordinary determinant remains a unit. Put
\(u=b/a, v=B/A\) in the residue field. The other minor is
\(a^3(v-u)(u+v-1)\). On an unmatched pair it vanishes precisely
when \(u+v=1\). Since the three relative phase ratios belong to
one coset of the cube roots of unity, three distinct ratios can
have at most one pair with this sum. The scalar identities in
this argument are kernel checked. Their interpretation as the
valuations of the reduced minors is the written argument above.
[Signed factors and their residues](../lean/WholeSquareSexticMarkingObstruction.lean)

## Quantifiers for the choice of marking

A common prime can be active on only the unique deepest line of
its orientation. It is absent from every transverse marked content.
Indeed, if the three content depths are \(e_0,e_1,e_2\), the
overlap at marked line \(r\) has depth
\(\max(0,e_r-\max(e_i,e_k))\) for the other two lines \(i,k\).
A prime therefore contributes to at most three of the nine
crossings, and is inactive at the other six.
On the three perpendicular markings at that active line the
tested pairs of phases are the three pairs of a length-three vector.
There are respectively three, one, or zero matched markings when
all phases coincide, exactly two coincide, or all are distinct.
Thus the precise simultaneous condition is that a row and a
column be chosen with their complementary pair matching at
**every** active split prime of their respective axis. Even if
each individual prime admits a matching complementary pair, two
different singleton choices at each possible marked row can make
the horizontal intersection empty.

The count also gives a quantitative substitute for simultaneous
matching. Let \(J\) be the product of active split prime powers
with three distinct relative phases, over both axes, and \(L\)
the corresponding product with exactly two distinct phases.
Each prime is assigned to its unique active line. Over all nine
crossings, a factor in \(J\) occurs in the unmatched part at
three crossings, and a factor in \(L\) at two. Therefore
\[
                  \prod_{r,c}U_{r,c}=J^3 L^2.
\]
Write \(K_\Pi,S_\Pi,C_\Pi\) for the products of the six primitive
outer gaps, the six Runge scores, and the six full contents,
respectively. Every line content contributes to six of the nine
complements. Multiplying the nine degree-32 inequalities and
taking a cube root gives
\[
             C_\Pi^8 Z^{96}<3^{48}K_\Pi^4 S_\Pi^3 J^{12} L^8.
\]
The product \(JL\) divides \(C_\Pi\), since each active prime
is assigned to its unique marked content at its full overlap
depth. Set \(C_*=C_\Pi/(JL)\). Cancelling \((JL)^8\) now gives
\[
                  C_*^8 Z^{96}<3^{48}K_\Pi^4 S_\Pi^3 J^4.
\]
This eliminates every exactly-two-phase contribution even when
no single marking matches all of them. A cap
\(K_\Pi^4 S_\Pi^3 J^4\le C C_*^8 Z^{95}\) would give
\(Z<3^{48}C\). The bound retains both signed-minor scores at
each crossing.

A sharper cancellation uses \(T\mid F\) before taking powers.
Each of the four factors of \(T\) divides its corresponding
unmarked line content. Set \(A=F/T\) at each crossing. The
matched-factor bound gives \(A Z^2<3KT^2U^3\) after canceling
\(T\). Square and use \(T^4 Z^8<81S_hS_v\) to obtain
\[
               A^2 Z^{12}<3^6 K^2 U^6 S_h S_v .
\]
Let \(G_\Pi\) be the product of the six shared overlaps. The
six private factors multiply to \(C_\Pi/G_\Pi\), and each
occurs in three crossings. Since the products of the four
unmarked contents multiply to \(C_\Pi^6\), we have
\(\prod_{r,c}A_{r,c}=(C_\Pi G_\Pi)^3\). Each marked line's
primitive outer gap and score also occur in three crossings.
Multiplying over the nine crossings and taking the cube root gives
\[
   (C_\Pi G_\Pi)^2Z^{36}<3^{18}K_\Pi^2 S_\Pi J^6 L^4 .
\]
The assignment of each active power to its unique line gives
\(JL\mid C_\Pi,G_\Pi\). Write
\(A_*=(C_\Pi/(JL))(G_\Pi/(JL))\). After canceling \((JL)^4\),
the remaining inequality and sufficient uniform cap are
\[
 A_*^2 Z^{36}<3^{18}K_\Pi^2 S_\Pi J^2,\qquad
 K_\Pi^2S_\Pi J^2\le C A_*^2 Z^{35}\ \Longrightarrow\ Z<3^{18}C.
\]
The global product identities here use the written content
calculation and the phase count. Lean checks the phase count at
each marked line and the nine-crossing multiplication
given the stated product identities.
[Phase-vector count](../lean/WholeSquareSexticMarkingObstruction.lean) ·
[Nine-crossing inequality and cutoff](../lean/WholeSquareSexticPrivateCredit.lean)

The three-distinct-phase powers also divide a sum and an endpoint
product which both use all three complementary positions. For a
horizontal marked line, write \(a_j,b_j\) for the physical roots
of its two unmarked rows divided by their own respective full row
contents \(d_i,d_k\), in increasing row order. For each
\(p^s\mid J_r\) in the part assigned to this marked row, the
three ratios \(x_j=b_j/a_j\) are units with equal cubes modulo
\(p^{3s}\) and pairwise distinct residues modulo \(p\). Cancel
unit factors from \(x_0^3-x_1^3\) and \(x_0^3-x_2^3\), then
subtract and cancel \(x_1-x_2\). This gives
\[
           x_0+x_1+x_2=0,\qquad x_0^2=x_1x_2\pmod{p^{3s}} .
\]
All column contents are coprime to \(J_r\). Divide the numerator
of the sum by their product \(C_v\), and the numerator of the
endpoint product by \(C_v e_0\), where \(e_0\) is the first
column's content. The resulting integers still have the full credit
\[
  J_r^3\mid \frac{\sum_j b_j\prod_{l\ne j}a_l}{C_v},
  \qquad
  J_r^3\mid \frac{b_0^2 a_1 a_2-a_0^2 b_1 b_2}{C_v e_0}.
\]
The second quotient is positive since \(x_0>x_1>x_2\).
In fact, for raw roots \(\widetilde b_j,\widetilde a_j\) the
cube of \(\widetilde b_j/\widetilde a_j\) is \(1+\Delta/\widetilde
a_j^3\), where \(\Delta>0\) is the common vertical cube step.
Dividing out the row contents multiplies every ratio by the
same positive constant. The endpoint numerator factors as a
sum of two positive rectangle differences with coefficients
\(b_0a_1\) and \(a_0b_2\), so this budget keeps the actual spread.
Use the transposed formulas on the other axis. From the first
formula and its reciprocal, the rough height bound is
\(J_r^6 C_v^2(d_i d_k)^3\le9Z^6\). Multiplying the six bounds
gives \(J C_\Pi^2\le9Z^6\). The earlier rectangle budget gives
\(J^3 L^2 C_\Pi^4\le 27Z^{12}\), which is at least as strong
as the rough bound. In fact \(C_\Pi\le Z^3\) because the product of
the nine roots is divisible by \(C_\Pi^3\). A further improvement
from the endpoint formula would require estimates for its actual
rectangle differences. A uniform \(C\) in the cutoff above
remains open.
[Identities over the full congruence ring](../lean/WholeSquareSexticMarkingObstruction.lean)

## Local and algebraic controls

The following exact local construction precludes such a selection
from the additive equations and any preassigned finite collection
of local cubical-lift tests. For every \(n\ge1\), assign distinct split primes
\(p_r,q_c>3\) to the three rows and three columns, outside any
additional finite test set. At \(p_r\), prescribe cube values
modulo \(p_r^{6n+1}\) as an additive table. Set the row offsets
on the marked, left complementary, and right complementary rows
respectively to \(0,1,p_r^{3n}\). Give column \(j\) the offset
\(p_r^{6n}(j+1)^3\). The row depths are \(2n,0,n\).
After dividing each root by its indicated power, choose residues
\((1,2,3)\), \((1,1,1)\), and \((1,\zeta,\zeta^2)\), with
\(\zeta\) of order three modulo \(p_r\). These residues lift by
Hensel after the indicated cube power has been removed. The
entire nine-cell lift is exact in \(\mathbb Z_{p_r}\).
The three relative phases differ, so for **every** marked column
the shared depth \(n\) is unmatched and both transverse signed
minors have valuation exactly \(n\), which is the private depth.
Use the transposed prescription at each \(q_c\). The case with
different singleton choices uses two primes per designated row
and replaces the third residue vector with two equal phases and one
different phase at the appropriate position.

The designated primes may also avoid \(7\cdot26\cdot181\).
Then the same-axis signed minors at the active marked row are
units at its designated prime. The unit row with equal phases
has reduced ordinary slope \(7/26\) modulo the prime, by lifting
its cube gaps and cancelling the common step depth. The other
row's slope reduces to \(-\zeta\), whose value in
\(X^2-X+1\) is zero. At \(7/26\) that value is \(543/26^2\),
a unit. The ordinary row's normalized step product is integral,
while the all-distinct row's normalized product has a pole of
depth \(3n\). Their reduced product determinant is therefore a
unit as well. This profile leaves no further credit for the
shared mismatch in either of the two axes' signed minors.

Apply CRT separately to the three row and three column offsets.
At each extra test prime prescribe every value congruent to one,
modulo nine at 3 and modulo the prime elsewhere. All extra local
roots exist by Hensel. Add multiples of the product modulus to
order the columns and then to separate the row intervals, so the
nine additive integer values are positive, ordered and distinct.
Thus for every finite set of test primes and every \(n\), a single
additive value table has local roots at every test prime and an
unmatched prime on **each axis of every one of the nine markings**.
The Lean theorem `all_markings` checks the same-table quantifier
over all six chosen primes and arbitrary positive depth. The
ordering, extra tests and number-field realization below are
written arguments.
[Hensel profile and coefficient CRT in Lean](../lean/WholeSquareSexticMarkingObstruction.lean)

This also gives full positive algebraic root controls with the same
quantifiers and actual ninth cube. To ensure that the desired
local phases are realizable by embeddings of one field, add nine
auxiliary primes \(\ell_{ij}>5\) to the CRT, away from the previous
primes. At \(\ell_{ij}\) prescribe row offsets \(0\) at \(i\) and
\(2\) elsewhere, and column offsets \(\ell_{ij}\) at \(j\) and
\(3\) elsewhere, modulo \(\ell_{ij}^2\). Only the value at cell
\((i,j)\) then has valuation one there. After choosing ordered
offsets one can also make their nine values jointly primitive.
Any prime in their common gcd divides the first nonzero row-gap
integer. At primes dividing the CRT modulus there is a unit
value already. At the other finitely many primes of the row gap,
adjust the common base by a CRT multiple so the first value is a
unit, keeping positivity by a further multiple.

The nine cube classes are independent over \(\mathbb Q(\zeta_3)\)
by their nine private valuations. Hence their positive real cube
roots generate a field of degree \(3^9\) over \(\mathbb Q\). This
follows from Kummer independence and the fact that the degree is
at most \(3^9\) by successive adjunction. At each designated prime
the chosen local roots give a homomorphism from the quotient
algebra defined by the nine cubics. This algebra is the degree
\(3^9\) field, so the homomorphism is an embedding. The local
obstructions therefore occur at actual prime places of a single
algebraic grid with all nine cube equations exact. The construction
uses varying number fields and proves no failure of the global
selection assertion restricted to rational grids.

The rational two-row relaxation continues to allow arbitrary
common overlap and arbitrary polar cutoffs. The new construction
allows every marking and uses actual local ninth roots, at the
cost of working locally or over the bounded-degree number field.
A rational full-grid argument must control the unmatched part
through a property beyond these local profiles and the two
transverse minors.
[Earlier rational and algebraic controls](WholeSquareSexticCrossOverlap.md)

Both modules were checked in the original environment with Lean 4.33.1 through
the shared slot. The transcript records the checkout pins, source
hashes and `#print axioms` output.
[Kernel transcript](../evidence/WholeSquareSexticPrivateCredit.kernel.log)
