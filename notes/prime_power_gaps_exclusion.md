# Prime-power differences of two positive cubes

For every prime `p`, there is at most one coprime pair of integers
`x > y > 0` for which `x³ − y³` is a power of `p`, even when the exponent is
allowed to vary. Consequently each fixed positive prime power has at most one
representation as the difference of two positive integer cubes.

## Reduction to the generalized Ramanujan–Nagell equation

For a coprime pair, write `d = x − y` and `Q = x² + xy + y²`. Then
`x³ − y³ = dQ`, and

```
Q = d² + 3dy + 3y²,
gcd(d,Q) = gcd(d,3),
```

since `gcd(d,y) = 1`. Also `Q ≥ 7`. If `p = 3` and `3 ∤ d`, then
`Q ≡ d² ≡ 1 mod 3`. If `3 | d`, then `3 ∤ y` and `Q ≡ 3 mod 9`.
Thus `Q` cannot be a power of 3. If `p ≠ 3` and `dQ = pⁿ`, coprimality
gives `d = 1`, so

```
Q = 3y² + 3y + 1 = pⁿ,
3(2y + 1)² + 1 = 4pⁿ.
```

Here `p ∤ y`, because `Q ≡ 1 mod p` would follow from `p | y`. Modulo
`p`, the ratio `(y + 1)/y` is a nonidentity cube root of unity. Consequently
`p ≡ 1 mod 3` and `p ≥ 7`.

## All exceptions in Bugeaud–Shorey's Theorem 1

For primes `p`, Theorem 1 bounds the number of positive solutions `(t,n)` of
`D₁t² + D₂ = λ²pⁿ` by one outside eleven explicit tuples and the three
families `F, G, H`. Here `(λ,D₁,D₂) = (2,3,1)`, with coprime positive
coefficients, both odd, and `p ∤ D₁D₂`. The theorem permits `λ = 2` for
odd `p`. [Paper, Sections 1–2 and Theorem 1] · [DOI]

- The seven isolated exceptions with two solutions have tuples
  `(2,13,3,2), (√2,7,11,3), (1,2,1,3), (2,7,1,2), (√2,1,1,5),
  (√2,1,1,13), (2,1,3,7)`. The four cases stated with three or five
  solutions have tuples `(2,1,7,2), (2,3,5,2), (2,1,11,3), (2,1,19,5)`.
  None has `(λ,D₁,D₂) = (2,3,1)`.
- In `F`, the triple is `(F_{k−2ε}, L_{k+ε}, F_k)` for `k ≥ 2` and
  `ε = ±1`, with Fibonacci numbers `F_i` and Lucas numbers `L_i`.
  The condition `L_{k+ε} = 1` forces `k + ε = 1`, hence `k = 2` and
  `ε = −1`. The base would be `F₂ = 1`, which is excluded.
- In `G`, the first coefficient is `D₁ = 1`.
- In `H`, a positive integer `s` must satisfy `3D₁s² − D₂ = ±λ²`.
  Here `9s² − 1 ≥ 8`, so it cannot equal `±4`.

The paper defines one further family `I`, with `λ = 1` and base `u²−1`
for even `u ≥ 2`. This base is prime only for `u = 2`, which gives the
already listed exception `(1,2,1,3)`.

The theorem gives at most one `(t,n)` for each prime in this problem. Since
`t = 2y + 1` and `x = y + 1`, this proves the primitive-pair assertion.

## Scaling and cube grids

For `X > Y > 0` with `X³ − Y³ = pᴺ`, the common divisor
`g = gcd(X,Y)` is a power of `p` because `g³ | pᴺ`. Dividing by `g`
gives a primitive pair. If the unique primitive pair for `p` is `(x,y)`
with gap `pⁿ`, then the exponents occurring are exactly `N = n + 3a` for
integers `a ≥ 0`. Their unique representations are
`(X,Y) = (pᵃx,pᵃy)`.

Every positive axis gap of an additive grid `x_ij³ = A_i + B_j` with nine
distinct positive cubes occurs in three different pairs along the other
axis. Such a gap is at least 7 and has at least two distinct prime divisors.
By the [smooth-gap exclusion](smooth_gaps_exclusion.md), one of those
divisors is greater than 13.

[Paper, Sections 1–2 and Theorem 1]: https://irma.math.unistra.fr/~bugeaud/travaux/bushodef.pdf#page=3
[DOI]: https://doi.org/10.1515/crll.2001.079
