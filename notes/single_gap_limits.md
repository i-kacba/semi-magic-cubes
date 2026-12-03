# Arbitrarily many pairs in a single cube class

Let `d>0` be an integer. If `x^3-y^3=d` has a positive rational pair, then for every
positive integer `N` some integer `L=d*m^3` has `N` pairwise disjoint representations
as the difference of positive integer cubes. In particular, for the purpose of admitting
at least three such pairs, a cube class can be ruled out only if it has no positive
rational pair at all.

## Positive rational pairs are nontorsion

The change of variables

```text
X = 12*d/(x-y),     Y = 36*d*(x+y)/(x-y)
```

puts the curve into the form `E: Y^2=X^3-432*d^2`. In the other direction,
`x=(Y+36*d)/(6*X)` and `y=(Y-36*d)/(6*X)`. A positive pair lies in the open region
`X>0, Y>36*d`.

For every prime `q≡2 mod 3` of good reduction, the cube map on `F_q` is bijective,
so `#E(F_q)=q+1` by solving for `X` at each affine `Y` and adding the point at infinity.
Prime-to-`q` torsion injects under reduction. Dirichlet's theorem gives good primes
`q≡5 mod 12` and `q≡2 mod 9`, for which `v_2(q+1)=1` and `v_3(q+1)=1`, respectively.
For any prime `l≥5`, choose a good prime `q≡2 mod 3, q≡1 mod l`. The Chinese remainder
theorem and Dirichlet's theorem give such primes, with `l` coprime to both `q` and `q+1`.
Every rational torsion order therefore divides six.

A point of order two has `Y=0`. The 3-division polynomial is
`3*X*(X^3-1728*d^2)`, so a point of order three with `X>0` has `Y=±36*d`.
Order six would give both a point of order two and a point of order three.
Their `X` coordinates would have cubes `432*d^2` and `1728*d^2`, respectively.
Their quotient would be a rational cube root of four, which is impossible.
Thus a rational point in the positive-pair region has infinite order.

## Passing from rational pairs to integer pairs

The real projective elliptic curve is a compact group. An infinite sequence of distinct
multiples of a nontorsion point has a convergent subsequence. Differences of successive
terms in that subsequence are nonidentity rational points approaching the identity.
Translating by a positive rational pair gives infinitely many distinct rational points in
the open positive-pair region.

In fact the positive-pair condition is equivalent to positive Mordell–Weil rank.
The cubic `X^3-432*d^2` has one real root. The two branches above it join at that root
and at infinity, so `E(R)` is a connected compact one-dimensional group. An infinite
cyclic subgroup is dense in this circle. Therefore a rational point of infinite order
gives rational points in the nonempty open positive-pair region, regardless of the
starting point.

Choose `N` such pairs without a repeated coordinate. Excluding any given coordinate
removes at most two pairs, since fixing either `x` or `y` determines the other. Clearing
all denominators by the same integer `m` produces the stated `N` disjoint pairs for `L`.

For `d=7`, three rational pairs are `(2,1)`, `(73/38,17/38)` and
`(1265/183,1256/183)`. Multiplication by `6954` gives integer pairs
`(13908,6954)`, `(13359,3111)`, `(48070,47728)` with common cube difference
`2353976370648 = 7·6954^3`. The six roots are distinct. The cube-free part of the
gap is `7`, and the other prime factors occur through the common scale.
