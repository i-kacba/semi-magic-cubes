# A quartic twist for the product of four root increments

In a rectangle of positive integer roots, transpose if needed to write
`a < b < c < d`, with `a³+d³=b³+c³`. Put

    m = b+c-a-d,  n = b²+c²-a²-d²,  P = (b-a)(c-a)(d-b)(d-c).

Then `m,n>0`, and `m⁴+3n²=12P`. Substitution gives the point
`(-3m²,9mn)` on `E: y²=x³−108Px`. These identities, positivity, and
the divisibility of `m` by six are kernel-checked in
[CubeRectangle.lean](../lean/CubeRectangle.lean).

## The point has infinite order (written proof)

For a prime of good reduction `p ≡ 3 mod 4`, pairing `x` with `−x`
in the quadratic character sum gives `#E(F_p)=p+1`. For each odd prime
`ℓ`, Dirichlet's theorem supplies a good prime `p ≡ 3 mod 4` with
`p ≡ 1 mod ℓ`. Reduction injects the prime-to-`p` torsion and thus
excludes rational `ℓ`-torsion. A good prime `p ≡ 3 mod 8` bounds the
rational 2-primary torsion order by four. If all two-torsion is rational,
it already exhausts that bound. Otherwise the only nonzero rational
two-torsion point is `(0,0)`. A rational half of it would have
`x²=−108P`, by the doubling formula for `y²=x³+Ax`,
`x(2Q)=(x(Q)²−A)²/(4y(Q)²)`. This is impossible since `P>0`.
Our point has nonzero ordinate, so its order is infinite.

## Ten excluded fourth-power classes (two-isogeny descent and finite checks)

Consequently `P=D t⁴` with positive rational `t` requires the curve
`y²=x³−108Dx` to have positive rank. In particular the product of
the four root increments can never be a fourth power.

For `D=2^i 3^j` with `0 ≤ i,j < 4`, use the standard rational
two-isogeny descent for `y²=x³+Ax` and its partner with coefficient
`−4A` (Silverman and Tate, *Rational Points on Elliptic Curves*,
Chapter III). If their descent-image sizes are `s,s'`, the rank
satisfies `2^r=s s'/4`. Remove fourth-power factors from each coefficient
by rational coordinate scaling. Every class in its image is represented
by a signed squarefree divisor `e` of that coefficient with

    w² = e u⁴ + (A/e) v⁴,   gcd(u,v)=1.

This includes the classes of the identity and of `(0,0)`. The sign test
and enumeration modulo 256 and 243 give supersets of both images.
A product of their sizes below eight proves rank zero. The complete list
excluded by this computation is `1,2,3,4,6,12,18,36,108,216`.
For example, for `D=1` the two supersets are `{1,−3}` and `{1,3}`.
[Reproduce the local tests with Python](../evidence/edge_product_descent.py)

This restricts **every** rectangle in a completed grid. A single
rectangle can satisfy the test: `(a,b,c,d)=(1,9,10,12)` has
`(m,n,P)=(6,36,432)`. There is no proof here that one of the nine
rectangles must have an excluded product.

## Restrictions on the nine products

The norm form is integral: with `m=6u` and `n=2v` the rectangle
identity becomes `P=v²+108u⁴=v²+3(6u²)²`. At an odd prime
`p ≡ 2 mod 3`, the form `x²+3y²` has no nontrivial zero modulo `p`.
Indeed, a square root of `−3` would give a primitive cube root of unity
in the residue field. Removing the common power of `p` from `x,y`
therefore gives even valuation of `P`. At 2 the same conclusion holds:
after removing the common power of two, exactly one odd term gives an
odd norm, and two odd terms give a norm congruent to 4 modulo 8.

At 3 the two summands `v²` and `108u⁴` have valuations
`2 ord₃(v)` and `3+4 ord₃(u)` of opposite parity. Their minimum
is the valuation of `P`, so `ord₃(P)` is never 1 modulo 4.
In particular, if all prime factors beyond 2 and 3 have exponents
divisible by four, even valuation at 2 combined with the table above
leaves only `P=9t⁴` or `P=27t⁴` with a positive integer `t`.

For the nine rectangles obtained by choosing two rows and two columns,
multiply all nine products. Each of the eighteen horizontal or vertical
root differences occurs exactly twice. The total is a square. Thus if
all nine fourth-power classes are supported on 2 and 3, an even number
are in class 27, and at least one is in class 9. This also excludes any
configuration in which all nine products lie in one nonsquare square
class, regardless of its prime factors.
[Lean identities for the integral norm and the nine rectangles](../lean/CubeRectangle.lean)

Both surviving classes occur in positive rectangles. The example
`(1,9,10,12)` above has `P=27·2⁴`. The roots
`(8289411,21578755,27755286,31366390)` satisfy the cube-sum identity
and have `P=9·5645640⁴`. These checks concern four cells.


## A six-cell control for repeated twists

For the two rows of roots `(119,168,668)` and `(378,385,705)`, all three
vertical cube gaps equal `52324993`. The two adjacent rectangles have
products `8029·7⁴` and `8029·20⁴`. Dividing their marked coordinates
by the square and cube of the respective scale gives points
`U=(−108,9612)`, `V=(−243,14013)` on `y²=x³−108·8029x`.
They are independent: modulo 11, `4U=4V=(4,1)` has order three;
modulo 47, `16U=(28,32)=−16V` has order three. The reduction and
doubling argument above bounds rational torsion by four. If `aU+bV`
were torsion with coprime coefficients, multiplying by 4 or 16 and
reducing would give both `a+b=0` and `a−b=0` modulo three. This would
make both coefficients divisible by three. Thus even adjacent rectangles
with the same fourth-power class need not give dependent points.

## Local grids with all nine products in class 9

Let `A=(0,9,25)` and take the nine additive values
`1+L(A_i+3A_j)`. They are distinct for `L≠0`: the nonzero
differences within `A` have magnitudes 9, 16, 25, disjoint from
27, 48, 75. At each prime in any prescribed finite set, choose a
positive integer `L` sufficiently divisible that all nine entries
have cube roots close to 1 in that local field. This follows from
Hensel's lemma at 1, also at 3 by taking `L` sufficiently small
3-adically. One integer `L` can meet all the divisibility conditions.
The entries have positive real cube roots as well.

For roots `x,y` of neighboring entries, the root difference equals
the corresponding cube gap divided by `x²+xy+y²`. As `L → 0` locally,
this denominator divided by 3 tends to 1. If the two axis differences
in `A` are `r²,s²`, the four cube gaps of the rectangle give
`P/[9(Lrs/3)⁴] → 1`. The fourth powers contain a neighborhood of 1
in every such local field. Therefore all nine products can be in
`9·Q_p^{*4}` at every prescribed prime simultaneously.
This leaves a genuinely global condition to check even for the
restricted class-9 case.
