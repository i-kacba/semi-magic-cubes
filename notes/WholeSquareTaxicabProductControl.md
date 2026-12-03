# Separate taxicab witnesses for the product-shape ratios

The bounded pilot found no ordered interior shape with nine witnessed ratios. Of
1,345 distinct marked shapes, 1,331 had three witnessed positions and 14 had
four. The scale trials inferred from the recorded witnesses for `a`
yielded zero compatible scales. The global question remains open. [Pilot](../evidence/WholeSquareTaxicabProductControl.py) ·
[Output and input hashes](../evidence/WholeSquareTaxicabProductControl.final-pilot.log)

## Finite coverage

Write the adjacent root quotients as `a,b,c,d` in row-major order. The
five other root quotients are `ab,cd,ac,bd,abcd`. The pinned `ratio` is
the cube of the corresponding root quotient. With `f(x)=1-1/x^3`, an
ordered shape gives `kv=f(a), kw=f(ab), v=f(ac), w=f(abcd)`. Thus every
candidate with `a,b,c,ab,ac` in a finite catalog can be tested by
joining the two products at `a`, solving `w=f(ab)f(ac)/f(a)`, and
checking that `1-w` is a positive rational cube. The code counts
the interchangeable `ab,ac` pair once and would score both orientations
of a surviving asymmetric candidate. A modular prefilter preserves all
exact product matches because its modulus is prime to every input
denominator. All surviving products and cube-root checks use exact
arithmetic. [Pinned ratio](../lean/WholeSquareRectangleQuotients.lean) ·
[Anchor construction](../lean/WholeSquareTaxicabProductControl.lean) ·
[Anchor identities](../lean/WholeSquareTaxicabProductControlExample.lean)

- **Finite join, pending kernel enumeration.** Let `C4000` be the set
  of quotients from the 11,761 pairwise equalities in the 11,627 sum rows
  of the recorded `witness_fixed_sum.band_ctrl4000.txt`. They represent
  4,017 primitive rectangles and 4,017 distinct quotients. The 283
  unordered product pairs gave 496 anchors and 651 anchor triples up to
  exchanging `ab,ac`. None gave an ordered interior shape. The exact
  finite claim is that no ordered interior shape has all five
  `a,b,c,ab,ac` in this recorded set.
- **Marked shapes, pending kernel enumeration.** The seed list uses
  every triple of pairs with a common gap assembled from the small
  table's equalities in both orientations (806 triples), every complete
  two-row or two-column strip in the 850 recorded eight-cube examples
  (1,700 strips), and the two explicit rational triples in
  `WholeSquareShapeQuotientTest`. These give 1,345 distinct shapes.
  The lookup tests their 10,365 distinct target quotients against the
  small table, the 898,947 pairwise equalities of the recorded
  `witness_fixed_sum.band_ctrl100000.txt`, the 4,017 and 2,519 supplied
  rectangles in the two rectangle-product tables, the crossings and
  complete rectangles of the 850 examples, and the seed-strip
  rectangles. Every included crossing is checked by exact cubing.
  The exact finite claim is that for each of these 1,345 shapes at
  least five of its nine positions lack a matching quotient in this
  union. The large table supplies lookups for the tested shapes and
  the product join is exhaustive over `C4000`.
- **Scale check, pending kernel enumeration.** For each tested shape,
  each recorded rectangle at label `a` offers two possible chart
  values `h=(1-(x/y)^3)/v`, with `x` the smallest root and `y` either
  middle root. No such trial satisfied the open interval and all four
  boundary cubes in exact arithmetic.

## Checked four-rectangle control

Among the tied controls, the one with the shortest largest coordinate string
has `(k,v,w)=(152551/157464,8911/13824,1388224/1520875)`. Its marked strip
has common-gap root pairs `(1122,3564),(1584,3630),(2530,3916)`. Lean
checks `Ordered`, all four `Interior` cubes, the mark
`CubeValue (1-k)`, and the admissible midpoint `(1+1/w)/2`.
[Example certificate](../lean/WholeSquareTaxicabProductControlExample.lean)

The four root tuples below are in the order smallest, two middle roots,
largest. Each tuple verifies `x³+t³=y³+z³` and `q=yz/(xt)`.

- `a = 1296/935` from `(17,24,54,55)`
- `b = 6325/4272` from `(72,115,165,178)`
- `ab = 3105/1513` from `(51,115,162,178)`
- `ac = 24/17` from `(17,26,36,39)`

The five missing lookups are `c=55/54`, `d=178/165`, `cd=89/81`,
`bd=115/72` and `abcd=115/51`. The checked witness for `a` gives
inferred chart scales `1` and `k/v`, both outside the open interval.
The printed catalog misses are finite membership results and give no
nonexistence statement for rational rectangles at those quotients.

For each of the four witnesses, `test_of_witness` applies
`WholeSquareRectangleQuotients.of_rectangle` to obtain the exact
`Test(q³)` required by `all_rectangles`. This includes the two
elliptic points with a common internal parameter `u>2` for that
test. Compatibility at a shared chart scale would require
`WholeSquareProductShape.Conditions` and would imply the official
statement by `official_iff`. The older face and reciprocal-curve
controls concern additive gap ratios and independent elliptic points.
Morgenstern's gluing requires shared roots up to scale. Both Lean modules pass against Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with standard axioms only.
[Kernel logs](../evidence/WholeSquareTaxicabProductControl.kernel.log) ·
[Control kernel log](../evidence/WholeSquareTaxicabProductControlExample.clean-kernel.log) ·
[Face controls](nine_quotient_control.md) ·
[Morgenstern's methods](http://www.multimagie.com/English/Morgenstern07.htm)
