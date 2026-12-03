# Every gap ratio must vary on a low-genus family

Work on the projective root variety of additive three-by-three grids.
Suppose a curve of geometric genus zero or one parametrizes a nonconstant
grid and passes through a real grid with nine distinct positive entries.
Then every ratio between two of its six gaps is nonconstant. This is a
geometric statement over `C`. The ratio need not be a rational constant.

Use the row and column order at the positive grid. Divide all root
coordinates by one nonzero root coordinate, and view the resulting roots
as functions on the smooth projective parameter curve.

## Two gaps along one axis

If any two gaps on one axis have constant ratio, write its three shifts
as `0,p,λp` with fixed `λ>1`. In each row write the cube roots as
`X_i,Y_i,Z_i`. The row maps to the smooth plane cubic

```text
E_λ: z³ = λy³ + 1−λ,    y=Y_i/X_i,  z=Z_i/X_i.
```

Set `b=1−1/λ`, so `0<b<1`. The functions `u=y³` and `w=yz` give a
map to the elliptic curve `Q: w³=λu(u−b)`, completed at infinity.
After setting `Y=2u/b−1` and rescaling `w`, it has model
`Y²=X³+1`. The map `u:Q→P¹` has degree three, has a triple pole at
the origin, and is cyclic with generator `[ζ]:(X,Y)↦(ζX,Y)`.
The fiber `S` at `u=1` has three distinct points, since the finite
branch values are `0,b`. Each point in `S` has `Y=2/b−1>1`.

No nontrivial translation preserves `S`. Such a translation would
have order three and make `S` a coset of a subgroup `T` of order
three. As `[ζ]` preserves `S`, it also preserves `T`, and acts
trivially on it because `Aut(T)` has order two. Hence for `P∈S`,
`(1−ζ)P∈T` and `(1−ζ)²P=0`. The identity `(1−ζ)²=−3ζ` makes
`P` a 3-torsion point. But the nonzero 3-torsion on `Y²=X³+1`
has `X(X³+4)=0` by the 3-division polynomial, so its `Y` is `±1`
or `±√−3`. This contradicts `Y>1`.

Let `f_i` denote the maps from the parameter curve to `Q` and
`u_i=u∘f_i`. The common nonzero gap gives

```text
(u_i−1)X_i³ = p,      (u_i−1)/(u_j−1) = (X_j/X_i)³.
```

If all maps are constant, the first identity makes all nine
cube coordinates proportional to `p` with constant factors, so
the projective grid is constant. For a genus-zero parameter curve
all the maps are constant. In genus one a nonconstant map to `Q`
is étale. Its `u_i−1` has simple zeros at the preimage of `S` and
poles of order three. Consequently the cube quotient identity
forces every map to be nonconstant, and their preimages of `S`
to be identical. In particular their degrees are equal.

Compare any two maps `f_i,f_j`. After translating the origins,
their homomorphism parts factor through a common isogeny to `Q`,
followed by multiplication by coprime Eisenstein integers `q,p'`,
respectively. This is the Bézout decomposition for maps to a
curve with endomorphism ring `Z[ζ]` used in the
[fixed-corner argument](fixed_corner_elliptic_curves.md#the-common-elliptic-quotient).
On the common curve, the preimages of `S` under these two multiplication
maps followed by their translations are still identical. Their
cardinality is `3N(p')=3N(q)`, where `N` is the Eisenstein norm.
They are stable under the translations in both kernels. The joint
translation subgroup has order `N(p')N(q)` by coprimality, and acts
freely. Thus the common norm divides three. Norm three for both
would make both divisible by `1−ζ`, so the norm is one.

The maps therefore differ by an automorphism of `Q` preserving
`S`. Its homomorphism part determines it within this stabilizer,
since no nontrivial translation preserves `S`. The stabilizer has
order at most six because the Eisenstein unit group has order six.
It contains the order-three subgroup fixing `u`, so at most two
distinct functions `u∘γ` result from its automorphisms `γ`.
Applying this to all three row maps shows that two `u_i` coincide.
The common gap then makes the cube coordinates of those rows equal,
contradicting distinct entries.

## One gap on each axis

Let `d,v` be the chosen perpendicular gaps and `α` the first entry
of their two-by-two block. A constant ratio `r=v/d` is positive
and distinct from one at the specified grid. Set `t=α/d`. Dividing
the other corner roots by the first gives cube roots of

```text
(t+1)/t,    (t+r)/t,    (t+1+r)/t.
```

If `t` is nonconstant these functions give a map to a Kummer cover
of the `t`-line of degree 27. The three cube classes are independent
by their simple zeros at `−1,−r,−1−r`, respectively. Branching occurs
at these three points and at zero, with inertia of order three at
each, since the constants are algebraically closed. Infinity is
unramified. Riemann–Hurwitz gives genus `1+27(−1+4/3)=10`.
There is no nonconstant map to this curve in genus zero or one.

Thus `t` is constant and all four corner ratios to `α` are constant.
Normalize the grid by its first corner root. The four corresponding
cube values are fixed, positive, and distinct. The
[fixed-corner theorem](fixed_corner_elliptic_curves.md) excludes
a nonconstant completion with distinct entries.

For a fixed rational `r>0` with `r≠1`, the same cover is geometrically
integral over `Q`. Faltings' theorem gives finitely many rational
points on its smooth projective model. Thus only finitely many
positive distinct rational two-by-two blocks up to common cube
scaling have that perpendicular gap ratio. This does not give a
bound uniform in `r` or control the rational completions of each block.
The restriction on families still leaves individual full grids open.
