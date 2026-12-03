# Rank bound for cube differences supported on inert primes

Let `d` be a positive cube-free integer whose prime factors are all
`2 mod 3`. Suppose at least one of them is `2` or `5 mod 9`, and
write `k` for the number of its prime factors. Then the curve
`Y²=X³−432d²` has rank at most `k−1`. If `d≡±1 mod 9`, the bound
improves to `k−2`.

Use `b=4d` and the maps of the [3-isogeny descent](eight_cube_gap_exclusion.md)
on `E+: y²=x³+b²` and `E−: y²=x³−27b²`. The support argument for
`α=y−b` bounds its rational image by classes of primes dividing
`2b`. At 2 there is no extra class when `d` is odd, by the
valuation argument there. When `d` is even, 2 is already one
of the `k` prime generators. If `d≡±1 mod 9`, the same argument
at 3 applies, since `b²≡7` and `2b≡±1 mod 9`. It shows that
`α` must be a cube over `Q_3`. This imposes one independent
linear condition since at least one generator is `2` or `5 mod 9`.

The conjugation argument of the same descent bounds the dual
image by the Eisenstein unit class `ζ`. Choose a prime `p|d`
with `p≡2` or `5 mod 9`. Its residue field in `Q(ζ)` has order
`p²`, so `ζ` has order three in the residue field and is not a cube.
The dual image is locally trivial at this prime:

- For `p` odd, write `e=v_p(b)∈{1,2}`. If `v_p(x)>0` and
  `3v_p(x)<2e`, then `e=2,v_p(x)=1`, so `y²` has impossible odd
  valuation three. Otherwise `3v_p(x)>2e`, and the normalized
  square is `−27(b/p^e)^2 mod p`, a nonsquare at an inert prime.
  A unit `x` gives a rational nonzero residue for `y−3b√−3`.
  A nonintegral `x` also gives a rational unit residue after
  removing a cube power of `p`. Such residues are all cubes.
- For `p=2`, write `d=2^a D` with `D` odd and `a∈{1,2}`.
  If `v₂(x)=1` the valuation of `y²` would be three. If `a=1`
  and `v₂(x)≥3`, the normalized square `y²/2^6` would be
  `−27D²≡5 mod 8`. In the remaining positive-valuation case
  `a=1,v₂(x)=2`, `y/8` is even and
  `(y−3b√−3)/8` has residue 1 in `F_4`, since `√−3=1+2ζ`.
  If `a=2,v₂(x)=2` the quotient by 8 again has residue 1
  because `y/8` is odd and `b/8` is even. If `a=2,v₂(x)=3`,
  the odd square `y²/2^8` would have residue 3 or 7 modulo 8.
  For `a=2,v₂(x)≥4` its residue would be 5. These cases are
  impossible. Unit and nonintegral `x` give the same rational
  unit residues as at odd primes.

In each case a nonzero cube residue lifts at `p≠3`. Infinity
contributes the trivial class. It follows that `dim αhat=0`.
The rank formula gives the two bounds.

## Consequence for both axes

For any prime `p≡2` or `5 mod 9`, the two nontrivial classes
`[p]` and `[p²]` each have rank zero. Consequently the six gap
classes of a full grid cannot lie in the span of `[p]` and any
single other class, by the [rank-zero line obstruction](gap_product_ranks.md#a-rank-zero-subgroup-rules-out-an-index-three-extension).
In particular, the cube-free parts of the six gaps cannot all
be supported on `p` and one other prime, regardless of which
other factors occur to exponents divisible by three.

If any difference between any two of the nine entries has a
cube-free part supported on just two inert primes, at least one
`2` or `5 mod 9`, with product including its exponents `±1 mod 9`,
it also fails the rank test. A positive rational pair would give
a nontorsion point. These exclusions impose no upper bound when
the gap classes are unrestricted.
