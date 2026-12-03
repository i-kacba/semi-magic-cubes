# Nine rectangle products at 3

**Formalization status.** For sorted positive integer roots, `restrictedRectangleShape` proves the necessity of the five shapes below under the assumption that all nine products are 9 or 27 times integer fourth powers. `regularShape` gives the same restriction on the residue-3 mask assuming only that no edge product has 3-adic valuation divisible by four. With no assumption on the products, `gridCode_allowed` restricts the ternary array to 584 listed codes, and `regularMask_allowed` restricts its residue-3 cells to 124 masks. [Unconditional restrictions](../lean/EdgeProductThreeTernary.lean) Realizability of all 25 masks over the 3-adics still has computational evidence only. [Tree and grid theorem](../lean/EdgeProductThreeTree.lean) · [Rectangle valuations](../lean/EdgeProductThreeValuation.lean) · [Finite certificate](../lean/EdgeProductThreePatterns.lean)

Index a rectangle by its pair of rows and pair of columns, each chosen in the
order 01, 02, 12. Suppose every product of its four edge increments is in
`9·Q₃^{*4}` or `27·Q₃^{*4}`. Mark the second class. The proposed complete
list of labelled 3-adic patterns is:

| Marked rectangles | Shape in the 3 × 3 rectangle index array | Labelled choices |
| ---: | --- | ---: |
| 0 | Empty | 1 |
| 4 | Intersections of two rows and two columns | 9 |
| 6 | Two full rows or two full columns | 6 |
| 8 | Everything except one cell | 9 |

In particular, two marked rectangles cannot occur. The conclusion applies to
the restricted global case if every product has fourth-power class supported
on 2 and 3, by the [separate descent argument](edge_product_descent.md).
The table by itself gives no restriction on a grid whose products have other
local classes. [Exact enumeration and constructed controls](../evidence/edge_product_three_adic.py)

## From a rectangle to six marks

Write the nine cube values as `r_i−c_j` using additivity. The six marks are
distinct: strict row and column order gives distinct marks of each kind, and
a coincident row and column mark would give a zero cell. Use the 3-adic
valuation. Write `d(S)` for the minimum of the pairwise difference valuations
of a set of two or more marks. Its least containing ball has depth `d(S)`.

For two distinct nonzero roots `x,y`, put `s=min(v₃(x),v₃(y))`. After
dividing both by `3^s`, the factor `x²+xy+y²` has valuation one if the
two unit residues are equal, and zero otherwise. Indeed in the first case
it is 3 modulo 9 and in the second it is 1 modulo 3. Thus
`v₃(x−y)=v₃(x³−y³)−2s−e`, where `e=1` exactly when the cube gap has
valuation greater than the smaller of the two cube valuations.

For a horizontal edge the endpoints are two column marks viewed from a row
mark. The smaller cube valuation is the depth of the triple of marks.
The indicator is one precisely when the row mark lies outside the least
ball containing the two column marks. The vertical rule exchanges the roles.
For a rectangle let `h,v` be the two pair depths, `d₁,…,d₄` its four triple
depths, and `e` the sum of its four indicators. All triple depths are
multiples of three because they are minima of cube valuations. Adding the
four edge valuations gives
$$
  v_3(P) = 2(h+v) - 2\sum_i d_i/3 - e
         \equiv 2(h+v+d_1+d_2+d_3+d_4)-e \pmod 4 .
$$
In the two allowed classes this must equal `2+(e mod 2)` modulo four.

## Finiteness and the reverse checks

The balls spanned by six marks form a rooted tree. Discard balls with only
one occupied child. Each internal node then has two or three children and
there are at most five internal nodes. The least ball of a set of leaves
is their least common ancestor. Its depth matters only modulo two in the
displayed congruence. Recursively partitioning each node into two or three
unlabelled blocks enumerates the 2,485 trees on six labelled leaves.
Testing the nine congruences over the possible depth parities gives the table.

Each of the 25 surviving patterns has a binary tree realizing it. At an
internal node choose a depth divisible by three, matching its prescribed
parity and at least three above its parent. Assign the two children digits
0 and 1 at that depth. Every cross difference has valuation divisible by
three and normalized unit congruent to 1 or −1 modulo 9, so has a cube root
in `Q₃` by Hensel lifting. Adding sufficiently high multiples of a power of
three to the marks arranges positive real entries and distinct values
without changing the residue tree.

The script independently lifts all nine cube roots for one constructed
six-mark example per pattern. It verifies the exact valuations of all
eighteen edge differences below the working precision and the normalized
product units modulo 3. A unit congruent to 1 modulo 3 is a fourth power
in `Q₃` by Hensel's lemma. These examples are local witnesses.
