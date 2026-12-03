# Review of the degree-one gap-ratio exclusion

An independent review of [the degree-one note](degree_one_gap_ratio.md)
found no gap. The statement holds as written: on a rational family of
additive grids with generically distinct cubes, a same-axis gap ratio
cannot have degree one. Like the constant-ratio result, it constrains
families only. It does not restrict individual rational grids. The
kernel reconstruction is rechecked exactly by
`degree_one_gap_ratio_review_checks.py` (standard library only), which
reports all checks passed up to `N(n) ≤ 100`.

```text
python3 -I degree_one_gap_ratio_review_checks.py 100
```

## Equivariant maps on the fixed cubic

- **Row maps.** Since `λx³=y³` on `E`, `(z_i x)³−(y_i y)³ = x³−y³ = 1`.
  So `f_i` maps `E` to `E` and commutes with each deck element
  `(x,y)↦(ζ^a x, ζ^b y)`. The map `λ=y³/x³` has degree 9, so these
  elements form the whole deck group.
- **Deck group.** The fixed sets of `(ζx,y)` and `(x,ζy)` are `x=0` and
  `y=0`, so they are disjoint. Neither element fixes a point at
  infinity. The elements with `a=b` fix the three points at infinity,
  so they give `[ζ^{±1}]` about `O=[1:1:0]`. The elements `(1,2)` and
  `(2,1)` have no fixed points, so they are the translations by `K`.
  `[ζ]` fixes each point at infinity, so `K=ker(1−ζ)`. Commuting with
  `[ζ]` gives `T=ζT`, and commuting with the translations gives
  `(n−1)K=0`, so `n≡1 mod (1−ζ)`.
- **Descent.** On the quotient, `[n]` descends to the normalized `[n]_Q`,
  because `π^*` intertwines the two invariant differentials. Hence
  `y³∘f_i = π^*(U∘[n_i])` and `y_i³−1 = π^*(F_{n_i}/U)`. Here `π` is
  étale, so cube quotients on `E` have divisors in `3·Div(Q)`.

## Divisor orders modulo three

The local analysis is correct. A degree count also confirms it
independently. Each `P∈S` is fixed by `[ζ]` and by `[n]`, so
`[ζ](P+z)=P+ζz`. Then `F_n(P+z)` has only `z^{3k}` terms and vanishes
at `z=0`. Hence `F_n` has order at least three at the two finite branch
points. Its poles lie on `ker(n)` and have total order at most `3N(n)`.
Since `|B_n|=3N(n)−6` and every point of `B_n` is a zero, the zero count
is at least `3N(n)`. Equality therefore holds everywhere: the points of
`B_n` are simple zeros, the branch zeros are exactly triple, the origin
pole does not cancel, and there are no other zeros. This agrees with the
derivative argument and its `n³≠1` computations.

## Eisenstein kernel reconstruction

The generator argument is correct, and `Λ≅Z[ζ]` because the class
number is 1. Equal kernels in fact give equal ideals
`(n−ζ^j)=(m−ζ^k)`, which is more than the norm equality the note uses.
The equilateral-triangle step gives `m∈ζ^k{n, n̄}`. The checks confirm
this direction over all 14,400 pairs with `N(n),N(m) ≤ 100`. The bound
of two functions cannot be improved using divisors alone. For
`n=−3−2ζ`, one has `B_n=B_{n̄}` while `U∘[n̄]≠U∘[n]`. The pigeonhole
over three rows is therefore needed.

## Remarks

- The note defines `y_i=Y_i/X_i` and assumes `X_i≢0` without saying so.
  Distinct cubes allow one identically zero cell. If `X_i≡0`, then
  `λ=(Z_i/Y_i)³`, so the degree of `λ` is divisible by three. That case
  is excluded too. Nonconstant `f_i` already rules out `Y_i≡0` and
  `Z_i≡0`. So the statement holds without positivity.
- Writing `λ=y³/(1+y³)` on `E` shows that `U` and `λ` differ by a Möbius
  map. This explains why `U` has the same deck group.
