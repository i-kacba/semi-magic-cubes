# No elliptic-curve completion with four fixed positive cubes

Fix the top left two-by-two block of an additive grid as

```text
α       α+d
β       β+d
```

where the four entries are distinct positive real numbers, `d>0`,
and `β>α`. Any other row can start with `U,U+d`, and any other column
can start with `V,V+β-α`. The remaining corner must equal `U+V-α`.
Consider the completion surface on which all five new entries are cubes.

**Theorem.** A curve of geometric genus zero or one cannot parametrize a
nonconstant completion with generically distinct entries, even over `C`.

Let `a=α-β<0`. The first two entries of the new row and column define
maps to the elliptic curves `E_d: x³-y³=d` and `E_a: z1³-z2³=a`.
Here `U=y³`, `V=z1³` and `h=U+V-α` is a cube. By a map to a projective
model we use its induced rational functions on the open completion
surface. The maps into the projective elliptic curves extend everywhere.

If both maps are constant then all entries are constant. If the map
to `E_a` is constant and the other moves, the simple-zero argument
of [the generic translation classification](generic_pair_sections.md)
forces `V=α` or `V=α+d`. Étaleness of a nonconstant map of elliptic
curves preserves these simple zeros. Either translation repeats a
column. If the map to `E_d` is constant and the other moves, the same
argument with the axes interchanged forces `U=α` or `U=β`, repeating
a row. On a rational curve both projections are constant.

## The common elliptic quotient

Suppose both projections move, and work over `C`. Removing translations
gives two isogenies. Choose `s` with `s³=a/d` to identify the second
target with `E_d` by scaling. The endomorphism ring of `E_d` is
`Z[ζ]`, where `ζ` is a primitive cube root of unity: in a complex
uniformization the diagonal cubic symmetry acts as `ζ`, and a lattice
stable under `ζ` is a rank-one module over the principal ideal domain
`Z[ζ]`. The resulting homomorphisms `φ,ψ` to `E_d` span a one-dimensional
space over `Q(ζ)` after tensoring with `Q`, since `φ` is an isogeny.
Thus `[q]ψ=[p]φ` for coprime nonzero `p,q∈Z[ζ]`, where `[u]` denotes CM
multiplication by `u`. If `rq+tp=1`, the isogeny `χ=[r]φ+[t]ψ`
satisfies `φ=[q]χ` and `ψ=[p]χ`. Étaleness of `χ` implies that each
zero or pole of the resulting function `h` on `E_d` has order divisible
by three. The maps from this middle curve are `[q]` and `[p]`, followed
by translations and, for the latter, scaling by `s`. Their invariant
differential ratio in the fixed-pair notation is `c=p/(qs)`, with
the CM scalars read in the embedding given by their differentials.

On either target `E_b`, its three points at infinity form a subgroup
`K_b`. For example, the automorphisms `(x,y)↦(ζ^i x,ζ^j y)` preserve
both cube coordinates and scale `dy/x²` by `ζ^(i+j)`. The three with
`i+j=0` are translations, because their origin-preserving parts have
derivative one in characteristic zero, and their images of the
origin are exactly the three points at infinity. This identifies
`K_b` and shows that both cube coordinates descend to `E_b/K_b`.
This subgroup is also the fixed subgroup of `[ζ]`, hence stable under
the endomorphism ring. Scaling identifies the two subgroups. Consequently `U,V,h` descend
further to `E_d/K_d`, and all their zero or pole orders for `h` are
unchanged when pulled back. The maps between the quotients are still
multiplication by `q,p`, followed by translations and identification.

## Counting triple zeros and poles

The derivative calculation in [the fixed-pair proof](fixed_pair_sections.md)
applies with the ratio `c` above. A zero of `h` in the regular region
is triple and forces a single repeated root `U_0` of

```text
[U(U+d)]²+c³[(α-U)(β-U)]²,
```

with `V_0=α-U_0`. Neither coordinate is a branch value on its target,
since the two quadratic factors before squaring have disjoint roots.
The cube coordinate on either target quotient has degree three. At
the three points over a fixed nonbranch value, its derivatives with
respect to the invariant differential are distinct. Indeed the residual
order-three group from diagonal scaling permutes the three points,
scales the differential by primitive cube roots of unity, and fixes
the cube coordinate. None of these derivatives is zero.

The sum of the two derivatives must vanish after multiplying the
second by the fixed nonzero factor `c`. Thus at most three pairs
of target quotient points above `(U_0,V_0)` can occur. A given pair
comes from at most one point of the middle quotient: differences
of two preimages lie in `ker[p]∩ker[q]={0}`. Hence there are at
most three zeros of `h` on the middle quotient, each of order three.

The cube coordinate has a single triple pole on each target quotient.
Thus `U,V` on the middle quotient have `N(q),N(p)` triple poles, where
`N` is the Eisenstein norm. At most one pole is common, again by
coprimality. The local expansion in the fixed-pair proof applies since
the quotient maps are étale. A common pole survives unless `c³=-1`.
In the latter case its value in `h` is `(a-d)/2-α`, which is nonzero.
There is at least one surviving pole: otherwise both pole sets would
consist of the same single point, so `p,q` would be units, and `c³=-1`
would imply `(β-α)/d=1`, repeating a fixed cube.

There must therefore be a regular zero of `h`. A repeated root of the
polynomial above requires `λ²=-c³` and `D(λ)=0` or `D(-λ)=0`, where `D`
is the quadratic discriminant in the fixed-pair proof. Both roots of
`D` are negative real numbers. In particular `c³` is negative real.
Since `s³=a/d<0`, `(p/q)³` is positive real. A power of `ζ` times
`p/q` is then positive real and belongs to `Q(ζ)`, so it is a positive
rational `m/n` in lowest terms. Integers coprime over `Z` are also
coprime over `Z[ζ]` by Bézout. Thus `N(p)=m²` and `N(q)=n²`.

There are at most three triple zeros. When `c³≠-1`, the union of the
pole sets gives at least `m²+n²-1` triple poles, so `m=n=1`. When
`c³=-1`, at least `m²+n²-2` triple poles survive, so the remaining
possibilities are `(m,n)=(2,1),(1,2)`. The case `(1,1)` would repeat
a fixed cube as above.

## Excluding the last degrees

When `m=n=1` the two maps to the quotient targets are isomorphisms.
Thus `U,V` are cyclic degree-three functions on the middle curve.
Choose generators `g_U,g_V` of their deck groups with the same
primitive cube root of unity as multiplier on invariant differentials.
At a regular zero `P` of `h`, any other zero lies in both fibers over
`(U_0,V_0)`, so is of the form `g_U^i P=g_V^j P`. The derivative of each
function on its orbit is multiplied by the inverse of its generator's
differential multiplier at each step. Since the two nonzero derivatives
cancel at both zeros, one has `i=j mod 3`. If there is a second zero,
then `i` is nonzero. The maps `g_U^i,g_V^i` have the same homomorphism
part and agree at `P`, so they are equal and `g_U=g_V`. Conversely,
if `g_U=g_V` the whole orbit of `P` consists of three triple zeros,
but `h` has at most two triple poles. If `g_U≠g_V`, there is at most
one triple zero. There are two distinct poles in this case, since
the generators fix their respective unique poles and would agree if
those poles coincided. This again contradicts equality of zero and
pole degrees.

When `c³=-1`, the cases `(m,n)=(2,1),(1,2)` require a common pole,
since otherwise there would be five triple poles. Transpose the grid
if necessary so that `(m,n)=(2,1)`, and then `(β-α)/d=8`.
Identify the middle quotient with the first target by its degree-one
projection. The other projection takes origin to origin since the
poles coincide there. It is doubling followed by scaling with
`s³=-8`, up to a factor of `ζ` in the doubling map. Such a factor
fixes the cube coordinates, so it can be dropped.

On the plane cubic `E_d` with `U=y³` one has

```text
x([2](x,y)) = y (U+2d)/(2U+d).
```

Indeed the tangent line can be written `(x+y²t,y+x²t)`. Its third
intersection has `t=-3xy/(2U+d)`, and negation on `E_d` is
`(x,y)↦(-y,-x)`, by collinearity with the origin at infinity.
Therefore with `u=U/d` and `T=α/d`, the remaining cube on the
middle quotient satisfies

```text
h/d = u - 8u(u+2)^3/(2u+1)^3 - T.
```

Its numerator over `(2u+1)^3` is

```text
−[(36+8T)u³+(90+12T)u²+(63+6T)u+T].
```

This cubic has no cancellation at `u=-1/2`, and its leading
coefficient is nonzero. All its zeros must lie away from the branch
values of `u` and be triple, by the derivative argument. But for
the first three coefficients `A=36+8T`, `B=90+12T`, `C=63+6T`,
one has `B²-3AC=1296`. This rules out a triple root.

Thus the distinct-entry open subset of every such completion surface
contains no nonconstant curve of geometric genus at most one. Its
individual rational points are undetermined.
