# Exact polar lines and completion at one cross

Write

\[
\mathcal P(x,y,z)=(x^2-yz,\ y^2-zx,\ z^2-xy),\qquad
J(x,y,z)=x^3+y^3+z^3-3xyz.
\]

Reduction divides an integer triple by the positive gcd of its
coordinates. For a primitive positive line `0<x<y<z`, its reduced
polar `(a,b,c)` has

\[
0<c,\quad -2c<a<0,\quad a<b<c,\quad a+b+c>0,\quad a^2>bc.
\]

Conversely these conditions and `gcd(a,b,c)=1` give an increasing
positive integral line after applying `P` and reducing. The first
raw inverse coordinate is positive by `a²>bc`. The consecutive
differences are `(b-a)(a+b+c)` and `(c-b)(a+b+c)`. The norm
`2J=(x+y+z)((x-y)²+(y-z)²+(z-x)²)` is positive on both
chambers, and `P(P(x,y,z))=J(x,y,z)(x,y,z)`. Thus reduction
makes the map an involution between the two primitive domains.
The bound `c≤M` therefore gives an exact table of primitive lines.
For example the older signed box allows `(-1,1,2)` at `M≥2`, and
its projective key is `(1,-3,-5)`. The new chamber excludes it.
[Exact equivalence and table](../lean/WholeSquareExactPolar.lean) · [Earlier menu](../lean/WholeSquarePolarMenu.lean) · [Kernel](../evidence/WholeSquareExactPolar.kernel.log)

For the signed input write `(A,B,C)=P(a,b,c)`, `s=a+b+c`,
`t=gcd(c-a,c-b)` and `d=gcd(A,B,C)`. The second polar content and
the computation of the inverse divisor are

\[
\gcd(\mathcal P((A,B,C)/d))=J(a,b,c)/d^2,\qquad
d=\gcd(C,st).
\]

The first identity applies with the two chambers interchanged as
well. The second follows by subtracting `C` from the other two
coordinates of the raw polar. If the decoded primitive line is
`(X,Y,Z₀)`, the two ordinary steps and the two cube gaps are

\[
\begin{aligned}
Y-X&=(b-a)s/d, & Z_0-Y&=(c-b)s/d,\\
Y^3-X^3&=(b-a)s(A^2+AB+B^2)/d^3, &
Z_0^3-Y^3&=(c-b)s(B^2+BC+C^2)/d^3.
\end{aligned}
\]

An actual line of content `m` multiplies the steps by `m` and
the gaps by `m³`. The formulas use only the signed input.
[Content and step formulas](../lean/WholeSquareExactPolar.lean)

## Exact extension of two perpendicular line shapes

At a marked cell `(i,j)`, let `U` be the primitive row and `V`
the primitive column. For a primitive entire grid the marked
physical root is `T=lcm(U_j,V_i)`. The row and column contents
are `d=T/U_j` and `e=T/V_i`, respectively. The physical cube
at any `(k,l)` is

\[
B_{kl}=(eV_k)^3+(dU_l)^3-T^3.
\]

The five arm values already have positive integral roots. The exact
extension test is that each of the four remaining values is a
positive integral cube. Positivity and the strict order on both
arms give the strict order on the whole array. Pairwise distinctness
then follows from the exclusion of a positive nonconstant
three-term arithmetic progression of cubes. The arm contents are
coprime because `T` is their least common corner scale after
multiplying by the primitive marked entries. A common prime in all
nine roots would divide both contents. Thus a successful code gives
a primitive grid, unique at the marked scale. If all but the ninth
root are supplied, the complete shapes already prescribe its cube
value. For a grid of arbitrary content, common integral dilation
remains free.
[Scale identity](../lean/WholeSquarePhysicalScale.lean) · [Exact extension and uniqueness](../lean/WholeSquarePolarCrossCode.lean) · [Kernel](../evidence/WholeSquarePolarCrossCode.kernel.log)

## One datum from the perpendicular direction

Let `Z` now denote the greatest physical root, `X=U₂` the
primitive row height, and `c` its last reduced polar coordinate.
At the mark define `r=V_i/U_j`. This ratio compares the primitive
entries obtained by normalizing the two different lines. In a
primitive entire grid, `r=d/e` is reduced. Thus `num(r)=d` and
`e≤U_j`, since `e` divides `U_j`. The outer cube gap of the last
row exceeds `Z²` and equals the outer cube gap of the marked row.
Consequently

\[
Z^2<(dX)^3<27\bigl(\operatorname{num}(r)c^2\bigr)^3.
\]

A one-sided bound on the magnitude of the same ratio also suffices.
If `r≤R`, then `d≤R e≤R U_j` and

\[
Z^2<(R U_j X)^3\le (R X^2)^3<729(Rc^4)^3.
\]

Either orientation can be chosen. In particular at the line with
least full content among all six, every such ratio is at most 1
when oriented from that line towards a perpendicular line. A uniform
bound on the polar coordinate for a line with this content property
would give an effective bound on every primitive grid. The available
content comparisons do not give that polar bound.
[Mixed bounds](../lean/WholeSquarePolarCrossCode.lean) · [Earlier content comparisons](../lean/WholeSquareAdaptiveLineRadical.lean)

For a different datum, take the physical ratio of two roots inside
one perpendicular line, `q=g_{kj}/g_{ij}`, using the marked row
`i` as the denominator. This fixes the shift to one parallel row
in row-content units. The relative width of row `k` divides
`den(q)`, since its root at the mark is `U_j q` in those units.
The row content is the lcm of the two relative widths. Control of
the other width still needs input from the full grid.

The earlier perimeter family with corners `(1,9;10,12)` fixes
the last-row shape `(10,v,12)` and the last-column endpoint ratio
`9/12`. Its clearing scale is unbounded while the middle cube is
omitted. This tests the physical-ratio condition on the eight-cube
relaxation. The exact cross and mixed bounds above use kernel-checked
algebra and the positive cube progression theorem. The geometric
construction of that perimeter family is used only for comparison.
[One-width bound](../lean/WholeSquarePolarCrossCode.lean) · [Perimeter family](WholeSquareOuterSlopeDenominators.md#ordered-integer-controls-with-a-missing-middle-cube)
