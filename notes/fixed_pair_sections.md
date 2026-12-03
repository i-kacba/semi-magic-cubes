# No rational-function completion with two fixed positive pairs

Let `d>0` be rational, and fix two positive rational affine pairs `(x1,y1)`,
`(x2,y2)` on `E_d: X^3-Y^3=dW^3` whose four cubes are distinct. Let the
third pair `(x,y)` be the generic point of `E_d`. Over `Q(E_d)` the
equations `z_i^3=y_i^3+t` for the two fixed entries and `z_3^3=y^3+t`
have only the two translations `t=0,d`. This includes the cube-ratio case
omitted from [the generic section argument](generic_pair_sections.md).

Put `α=y1^3`, `β=y2^3` after ordering them so that `0<α<β`, and put
`a=α-β<0`. The pair `(z1,z2)` defines a morphism `f:E_d→E_a`. If `f`
is constant then so is `t`; a simple zero of `y^3+t` rules out `t≠0,d`.
As in the generic argument, a nonconstant map requires `a/d=s^3` for
`s∈Q`: over `Q(ζ)` the twist descent kills the homomorphism part if
`a/d` is not a cube, since all geometric endomorphisms of `E_d` are
defined there. When `a/d=s^3`, composing with the inverse of the scaling
`(x,y)↦(sx,sy)` gives an endomorphism plus a translation, all over `Q`.
The rational endomorphism ring is `Z`, the conjugation-fixed part of
`Z[ζ]`. The resulting map has multiplication part `[n]` for a nonzero
integer `n`, and `deg f=n²`.

On `E_d` set `U=y^3`, `V=z1^3`, `h=U+V-α=z_3^3`. Use the invariant
differential `ω=dy/x²` on the source and `ω'=dz1/z2²` on the target.
Scaling the source by `s` pulls `ω'` back to `ω/s`, so `f*ω'=cω`
with `c=n/s`. In particular

```text
(dU/(3ω))^3 = [U(U+d)]²,
(dV/(3ω))^3 = c³[V(V-a)]².
```

## A cube completion has at most nine triple zeros

At a zero of `h` of order `m>0` where `U,V` are regular, the sum of the
right-hand sides has order at least `m-1`: the sum of the differentiated
terms before cubing is `dh/(3ω)`, and a sum of two cubes is divisible
by the sum of its bases. Substituting `V=α-U` changes the sum by a
multiple of `h`, so at the zero one has

```text
ord G(U) ≥ m-1,
G(U) = A(U)² + c³ B(U)²,
A(U) = U(U+d),   B(U) = (α-U)(β-U).
```

The roots of `A` and `B` are disjoint. Thus a zero of `G` is neither
`0` nor `-d`, and `U:E_d→P¹` is unramified there. Indeed the map has
degree nine and only the branch values `0,-d,∞`, as is seen by
adjoining the cube roots of `U` and `U+d`. Let `λ²=-c³`, with `λ≠0`.
The factors `A-λB` and `A+λB` have no common root. The discriminant of
`A-λB` as a quadratic in `U` is

```text
D(λ) = d² + [2d(α+β)+4αβ]λ + (β-α)² λ².
```

The two roots of `D` are negative real numbers, since the middle
coefficient exceeds `2d(β-α)`. At most one of `λ,-λ` can be one of
these roots. A linear factor has no repeated root. Hence `G` has at
most one repeated root, of multiplicity two. Since `3|m`, each zero
under consideration is triple, over that single value of `U`, and
there are at most nine of them.

## Pole counts and the two small degrees

`U` has three poles, each of order three, and `V` has `3n²` poles of
order three because `f` is étale. At a pole of `U` take `q=1/y` and write `x/y=η(1+dq³)^(1/3)`
with `η³=1`. In a parameter `τ` with `dτ=ω` and `τ=0` at the pole,
the expansion of `ω=−η^(-2)(1+dq³)^(-2/3)dq` gives

```text
τ = −η^(-2)(q−dq⁴/6+O(q⁷)),
U = −τ^-3−d/2+O(τ³).
```

At a pole of `V` the same calculation uses `z2³=z1³−a` and the
target parameter `cτ`. It gives `V=−c^-3 τ^-3+a/2+O(τ³)`.

If `c≠-1`, every pole of either function is a triple pole of `h`.
All zeros are therefore in the regular region, so `3n²≤9` and
`|n|=1`. If `c=-1`, each common pole cancels, and the value of `h`
there is `(a-d)/2-α<0`. Thus all its zeros are still in the regular
region. The other poles give at least `3n²-3` triple poles, hence `|n|≤2`.
In these pole counts `h` is nonconstant, since it has at least one pole
unless `|n|=1` with `c=-1`; that case would give `β-α=d` and repeated
cube values in the two fixed pairs.

If `|n|=2` with `c=-1`, one has `β-α=8d` and `λ=±1`. For `λ=1`,
`A-λB` is linear. For `λ=-1`, `D(-1)=0` would give
`4(α/d)^2+36(α/d)-49=0`, whose discriminant is `16·130`. Therefore
there is no repeated root of `G` and no zero of `h`, contradicting
the existence of poles.

If `|n|=1`, since `h` has poles it needs a repeated root of `G`.
The equation `D(λ)=0` and `λ²=-c³∈Q` make `λ` rational because the
middle coefficient of `D` is nonzero. In fact `λ<0` and so `c<0`.
Write `β-α=k³d` with `k=|s|>0`. The square `λ²=1/k³` implies
`k=r²` with `r>0` rational. Set `u=r³`, `T=α/d`. Then `λ=-1/u`,
`β/d=T+u²`. Rearranging the discriminant condition gives

```text
(2T+1+u²)² = (u+1)²(u²-u+1).
```

Thus `v²=r^6-r³+1` for some rational `v`. If `r≠1`, set `S=r+1/r>2`
and `w=v(r-1)/r²`. Then `w²=(S-2)(S³-3S-1)`. With `q=1/(S-2)`,
the point `(q+3,w q²)` lies on `Y²=X³-21X+37`, the rank-zero elliptic
curve 324a1 with rational group of order three. Its two finite points
are `(3,±1)`, whereas `q+3>3`. Hence `r=1`, forcing `β-α=d` and a
repeated value, contrary to the choice of fixed pairs.

[Cremona's curve data for 324a1](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999)

This excludes a rational-function section in the third pair even when
the first two pairs are fixed with cube-related gaps. It places no
restriction on the existence of individual exceptional completions.
