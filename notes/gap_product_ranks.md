# Rank obstruction for products of gaps in both directions

Sort the two axes of the positive additive cube grid. Let `H` be a
horizontal gap and `V` a vertical gap. The corresponding rectangle
has cube roots `a,b;c,d` in row order. Since the cubes have additive
offsets,

```text
b³ = a³+H,   c³ = a³+V,   d³ = a³+H+V,
(bc)³ − (ad)³ = H V.
```

Both products are positive, and `bc>ad`. Therefore every cross product
of a horizontal and vertical gap is a positive rational cube
difference, as is every individual gap. In particular all fifteen
associated curves `E_D: Y²=X³−432D²` must have positive Mordell–Weil
rank. The equivalence of positive rank and a positive pair is proved
in [the single-gap note](single_gap_limits.md). These conditions depend
only on the rational cube classes of the six gaps.

By Fermat for exponent three, no perpendicular pair can have product
in the trivial cube class. More generally it is incompatible if the
product class has rank zero. This excludes infinitely many pairs of
gap lengths even when both lengths can separately occur in at least
three disjoint positive cube pairs. The classes `7` and `49` both
occur, with rational pairs `(2,1)` and `(11/3,2/3)`, but their product
is a cube. The classes `7` and `98` likewise occur, using `(5,3)` for
`98`. Their product is in class `2`, and `E_2` has rank zero: its
minimal model `Y²=X³−27` is 36a3 in
[Cremona's tables](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999).
The single-gap lemma provides arbitrarily large integral lengths in
each of the three allowed classes with the required three pairs.

## At least five positive-rank classes

Write cube classes additively in the exponent-three group
`Q_{>0}^*/Q_{>0}^{*3}`. Each axis uses at least two different nonzero
classes. Indeed, if its adjacent gaps and their sum all had class
`D`, dividing by `D` would write the sum of two positive cubes as a
cube. Select two distinct classes in each direction, in sets `A,B`.
None of `A`, `B` or `A+B` contains zero. Their union has at least five
elements, as follows.

- If `A=B={a,b}`, then `a,b` are independent over `F_3`, since they
  are different, nonzero and cannot be inverses. The classes
  `a,b,−a,−b,a+b` are distinct.
- If `A={a,b}` and `B={a,c}`, their union with `−a` has four elements.
  If both `a+b` and `a+c` were among those four, they would have to
  be `c` and `b` respectively. This implies `2a=0`, impossible.
- If the sets are disjoint and all cross sums remain in their union,
  for each fixed `a∈A` at least one of its sums with `B` stays in `B`:
  at most one can land in `A\{a}`. Thus the difference between the
  two elements of `B` is `a` or `−a` for each `a∈A`. This forces
  `A={a,−a}`. A nonzero translation by `a` cannot preserve a
  two-element set, so a sum with `B` must land in `A`; this puts a
  member of `B` in the line spanned by `a`, contradicting disjointness
  and the exclusion of zero.

Consequently at least five distinct positive-rank cube twists are
required, and the six gap classes generate a subspace of dimension at
least two over `F_3`. The obstruction does not bound the dimension,
primes or heights in the unrestricted case.

## Products within the axes

The product `D=h k(h+k)` of the three gaps on one axis must also
give positive rank. Here `h,k>0` are the adjacent gaps. They cannot
be equal. If the three root values were `a,b,c` with equal cube gaps,
then `(c/b)^3−(−a/b)^3=2`. The only finite rational point of the
Weierstrass model for `E_2` is `(12,0)`, which gives the pair
`(1,−1)` and hence `a=b=c`.

The 3-isogenous curve `Y²=X³+16D²` contains
the point `(−4hk, 4hk(h−k))`. This point has infinite order. To see
this, reduction at good inert primes bounds torsion orders by six
by the argument of the single-gap note. The displayed point is not
2-torsion since `h≠k`. Its negative `X` cannot be the `X` of
3-torsion, whose only possible negative value satisfies
`X³=−64D²`; that would give `hk=(h+k)²`. If there is 6-torsion,
there is 2-torsion, so `16D²` is a rational cube. In that case the
curve is isomorphic to `Y²=X³+1`, curve 36a1 of rank zero in the
same tables. Its rational points, the six torsion points, are
the origin, `(0,±1)`, `(2,±3)` and `(−1,0)`. The only negative
abscissa has ordinate zero, which again contradicts `h≠k`.
Thus the point is nontorsion, and 3-isogeny preserves rank.


## A rank-zero subgroup rules out an index-three extension

Let the six gap classes lie in a subgroup `W` with a subgroup `K`
of index three, and suppose every class in `K` has rank zero.
Project all classes to `W/K ≅ F_3`. Each gap projects to `1` or `−1`,
and no two perpendicular gaps can have opposite images, because
their product would be in `K`. Thus all six images must agree.
The product of the three gaps on either axis then projects to zero,
contradicting its positive rank.

In particular no two-dimensional group of gap classes can contain a
line whose two nontrivial twists have rank zero. Such lines are
generated by `2`, `5`, and `11`. The class of `1` has rank zero (27a1),
and the other ranks are certified in Cremona's tables:

| Class | Minimal Weierstrass coefficients | Cremona label |
|---|---|---|
| 2 | `[0,0,0,0,-27]` | 36a3 |
| 4 | `[0,0,0,0,-108]` | 108a2 |
| 5 | `[0,0,1,0,-169]` | 675c2 |
| 25 | `[0,0,1,0,-4219]` | 225b2 |
| 11 | `[0,0,1,0,-817]` | 1089a2 |
| 121 | `[0,0,1,0,-98827]` | 3267b2 |

For example, all gaps cannot have cube classes supported on `2` and
one other common prime, regardless of the size of that prime or of
prime factors occurring to exponents divisible by three. The same
holds for `5` and for `11`. The second generator can be any positive
rational number.

## The rank tests allow some gap tuples

Adjacent gaps `(7,49)` and `(13,91)` give the six lengths
`7,49,56` and `13,91,104`. The six individual classes, their nine
cross products and the two products within axes all belong to
`{7,49,13,91,637}`. These five classes have positive pairs,
respectively `(2,1)`, `(11/3,2/3)`, `(2513/1005,1388/1005)`,
`(472/37,465/37)` and `(2032/129,1915/129)`. By taking three
rational pairs for each of the six lengths and clearing all their
denominators together, the six gaps can be scaled by a single cube
so that each occurs in at least three disjoint positive integral pairs.
These individual tests are satisfied. The four corners with perpendicular gap ratio `13/49` would also give a rational point with positive abscissa on a specific rank-zero curve, excluding the shape at every positive rational common scale. [Quotient and external rank computation](rectangle_quotient.md)
