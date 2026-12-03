# The published eight-cube gap tuple has no rational completion

Fix the four adjacent gaps from the published eight-cube example,
namely `(240597,1147627)` and `(4118877,231536907)`. With the smallest
entry denoted by `t`, the cells in the bottom left and top right are
`t+235655784` and `t+1388224`, respectively. Their difference is
`234267560 = 2³·5·5856689`. This difference cannot occur between
positive rational cubes. The obstruction allows arbitrary changes
to `t`, with no restrictions on the root denominators.

## An elementary infinite descent

Let `d=pq` where `p,q` are odd primes with `p≡5`, `q≡2 mod 9`.
We prove `A³+B³=d C³` has no integer solution with `C ≠ 0`, allowing signs. It suffices to consider primitive solutions. [Lean proof](../lean/EightCubeDescent.lean) Suppose one exists with `|C|` minimal. Then
`gcd(A,B)=1`: any prime dividing both would also divide `C`,
since `d` is squarefree. Both `p` and `q` are inert in the
Eisenstein integers, so they divide `A+B`, and neither divides
`A²−AB+B²`. Indeed divisibility of the latter by an inert prime
would force it to divide both `A` and `B`.

Write `ζ=ζ_3` and `λ=1−ζ`. The two conjugate factors
`A+ζB` and `A+ζ²B` share no prime outside `λ`, since a shared
prime would divide both `A` and `B` or the difference `ζ−ζ²`.
Their norm `A²−AB+B²` has no common divisor with `A+B` outside 3.
Hence the equation
`(A+B)(A²−AB+B²)=d C³` makes every Eisenstein valuation of
`A+ζB` outside `λ` a multiple of three. At `λ` the valuation is
zero if `3∤C`, and one if `3|C`. For the latter case `A,B` are
3-adic units and `A+B≡0 mod 3`, so
`A²−AB+B²=(A+B)²−3AB` has 3-adic valuation one. The Eisenstein
integers are a PID, so `A+ζB` is a unit times a cube times
the indicated power of `λ`.

At the inert prime `p`, one has `A+ζB≡Aλ`, with `A` a rational
unit and therefore a cube in the residue field. The class of
`λ` there is the class of `ζ²`, since `λ²=−3ζ` and rational
units are cubes. The reduction of `ζ` is not a cube in
`F_(p²)^*`, whose order `p²−1` is divisible by three and not by nine.

If `3∤C`, the unit in the cube factorization is therefore
`±ζ²`. The cube itself, modulo 3, is a nonzero rational constant:
in characteristic three `(f+gζ)^3=f³+g³`, and `λ` does not divide
the cube. Multiplying a nonzero constant by `±ζ²=∓(1+ζ)` gives
both coefficients nonzero modulo 3. But the original equation
with `d≡1 mod 9` and `3∤C` forces exactly one of `A,B` to be
divisible by 3, a contradiction.

If `3|C`, the single factor of `λ` accounts for the full
nontrivial residue class at `p`. The unit is `±1` and its sign
can be absorbed into the cube. Thus `A+ζB=λ(f+gζ)^3` for
coprime integers `f,g`, since any common rational prime of `f,g`
would also divide both `A,B`. Expanding and taking norms gives

```text
A+B = 9 f g (f−g),
A²−AB+B² = 3 U³,   U = f²−fg+g² ≥ 1,
f g (f−g) = d (C/(3U))³.
```

`C/(3U)` is an integer. Otherwise at a prime in its denominator
the valuation of the displayed rational cube times squarefree
`d` would be negative. The three nonzero integers `f,g,f−g`
are pairwise coprime. Their prime exponents are all multiples
of three, apart from one assigned factor of each of `p,q`.

If `p` and `q` are assigned to different integers, the linear relation among the
three factors gives a signed sum of three cubes with coefficients
`5,2,1 mod 9`. No such sum is zero modulo 9 if at most one of
the three cube roots is divisible by 3. Cubes are `0,1,−1`
modulo 9, and neither `±5±2±1` nor any of its two-term versions
is zero modulo 9. The coprimality guarantees the hypothesis.

Thus `p` and `q` go into the same factor. That factor has the form
`d C'³`, and the other two factors are signed cubes. Rearranging
the linear relation among the three factors gives another
primitive solution with nonzero third coordinate `A'³+B'³=d C'³`, absorbing signs
into the roots. Here `0<|C'|≤|C|/(3U)<|C|` by the product equation,
contradicting minimality.

## Rank zero by 3-isogeny descent

More generally let `d=pq` for odd primes `p≡5 mod 9` and
`q≡2 mod 9`. Put `b=4d` and use the 3-isogenous curves

```text
E+: y²=x³+b²,          E−: y²=x³−27b².
```

The 3-isogeny descent maps for this model are `α=y−b` into the
rational cube classes and `αhat=y−3b√−3` into the anti-invariant
Eisenstein cube classes. Their images have dimensions satisfying
`rank(E+) = dim α + dim αhat − 1`. The maps are extended at infinity
and the rational 3-torsion on `E+` in the usual way. [Cohen and Pazuki,
Definition 1.3 and Proposition 2.2](https://doi.org/10.4064/aa140-4-6)

**Rational image.** The factorization `(y−b)(y+b)=x³` gives support
only at primes dividing `2b`, since at any other prime an integral
point has at most one factor with positive valuation. At a prime
where `v(x)<0`, one has `v(x)=−2n`, `v(y)=−3n`, so the valuation
of each factor is already a multiple of three. At 2, `v₂(b)=2`.
If `v₂(x)=1`, the right-hand side of the equation of `E+` has odd
valuation and there is no point. If `v₂(x)=0`, the factors are units.
If `v₂(x)≥2`, then `v₂(y)=2`. The normalized 2-adic units `y/4,b/4`
have sum and difference of which exactly one has valuation one.
That factor therefore has valuation three before normalization,
and the product being a cube forces the other valuation to be
a multiple of three. The special 3-torsion points give the class
of `2b` or its inverse, so they introduce no factor of 2 either.

Thus each image class is represented by `p^i q^j`. We now show that
it is a cube over `Q_3`. Here `d≡1 mod 9`, so `b²≡7 mod 9`.
For an integral `x`, the only cube residue for `x³` compatible
with `x³+7` being a square modulo 9 is zero. Consequently one of
`y±b` is a unit congruent to `±2b≡±1 mod 9`. Indeed `x³` is divisible
by 27, so `y²≡b² mod 27` and `y≡±b mod 27`. The unit is a 3-adic
cube and the other factor has trivial cube class by the product
identity. If `v₃(x)=−2n<0`, normalize `y` by multiplying by `3^(3n)`.
The square of this normalized unit is a cube modulo 9, hence is 1,
so the normalized unit is `±1 mod 9`. It has the same residue as
the normalized `y−b`. At 3-torsion the class of `2b≡−1 mod 9`
is also trivial. Since the unit cube class group is generated
by 2, with `p` in class `2²` and `q` in class `2`, the restriction
is `2i+j=0` over `F_3`. Thus `dim α≤1`.

**Eisenstein image.** The norm identity
`(y−3b√−3)(y+3b√−3)=x³` gives support only above `2,3,p,q`,
by the same difference-of-factors argument. All of these primes
are inert or ramified in `K=Q(ζ_3)`. Hence their places are fixed
by conjugation and the anti-invariant class has valuation zero
modulo three at each of them. The Eisenstein integers are a PID,
so after removing a cube the class is represented by a unit,
and the only possible generator modulo cubes is `ζ_3`.

At the inert prime `p`, the number `3b√−3` has valuation one. If
`v_p(x)>0`, reduction of the equation of `E−` after dividing by
`p²` would make `(y/p)²` equal to `−27(b/p)² mod p`. This is
impossible because `−3` is a nonsquare at an inert prime.
If `x` is a unit, `y−3b√−3` reduces to a rational nonzero unit;
if `v_p(x)=−2n<0`, dividing out the cube power `p^(−3n)`
gives the same conclusion. All of `F_p^*` consists of cubes
because `p≡2 mod 3`, and a nonzero cube residue lifts to a cube.
But the reduction of `ζ_3` is not a cube in `F_(p²)^*`:
it has order three and `p²−1` is not divisible by nine.
Thus `dim αhat=0`.

The dimensions give rank zero for `E−`, whose equation is
`y²=x³−432d²`. A positive rational pair with difference `d` would
give a nontorsion point by the [single-gap lemma](single_gap_limits.md).
For the published gap tuple take `p=5`, `q=5856689`, whose primality
can be checked by trial division up to `isqrt(q)`. Division of the
would-be roots by two reduces the required difference to `d`.

This rules out the one fixed gap tuple and the entire stated family
of difference classes. The general existence problem allows other
gap tuples.
