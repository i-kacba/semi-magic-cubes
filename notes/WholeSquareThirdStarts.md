# Weighted third starts at bounded root height

Fix a root cutoff `N`. For `0 < p < q`, let `S_N(p,q)` consist of the integer
cube values `a` for which `a, a+p, a+q` have positive integer roots at most
`N`. Put `t_N(p,q) = |S_N(p,q)|`. Fix an unordered pair of different starts
`a,b` in this fiber and count the completions with weight
`|S_N(p,q) \ {a,b}| = t_N(p,q)-2`. The restrictions on `p,q` exclude
repeated columns. Positivity and the cube progression theorem rule out
every cross-row collision once the three starts are distinct.

Write `W(N)` for the total weight over all pairs and offsets, and `A(N)`
for the number of sorted positive distinct root grids with height at most
`N`. All offset pairs involved lie in `0 < p < q < N³`. Sorting the three
starts recovers the grid without changing the cutoff. Insertion and erasure
of the marked start give the exact identity

\[
W(N)=\sum_{0<p<q}\binom{t_N(p,q)}2(t_N(p,q)-2)
    =3\sum_{0<p<q}\binom{t_N(p,q)}3=3A(N).
\]

Each triple contributes three pairs. A fiber of size two contributes zero.
Fibers of size at most one have no pairs. [Lean](../lean/WholeSquareThirdStarts.lean)

## Testing the counting theorems

Two complete rows fix `p,q` and two known affine points on
\(C_{p,q}:Y^3-X^3=pW^3,\ Z^3-X^3=qW^3\subset\mathbf P^3\). In the
chart `W=1`, the functions `X³+p` and `X³+q` have disjoint simple zero
sets. Their classes are independent modulo cubes over
\(\overline{\mathbf Q}(X)\), so the affine curve is geometrically integral.
The Jacobian has rank two on the projective curve when `p q (q-p) ≠ 0`.
For example, the `Y,Z` columns suffice when both are nonzero. If exactly
one vanishes, its equation has a nonzero derivative in `X` or `W`.
Both can vanish only with `X=W=0`. This is a smooth complete intersection
of degree 9 and genus 10. The count takes `W=1`, keeps the positive box,
and deletes the two known affine points. At infinity the only rational
point is `[1:1:1:0]`, outside the affine count.

The affine curve bound of Castryck–Cluckers–Dittmann–Nguyen, Theorem 3,
applies in `A³` with degree 9 and gives `O(N^(1/9) log N)` uniformly in
`p,q`. The projective bound of Binyamini–Cluckers–Kato, Theorem 1, gives
`O(N^(2/9) (log N)^12)` in `P³` at that same degree. Removing the two
specified points leaves the same upper-bound exponents. The affine bound
is weaker here than the elementary uniform divisor bound for one gap,
which gives `t_N(p,q) ≤ τ(p) = O_ε(N^ε)` because `p < N³`. Neither
theorem estimates the weight supported on pairs with a third start.
[Affine theorem](https://arxiv.org/abs/1904.13109) · [Projective theorem](https://arxiv.org/abs/2401.03982) · [Gap bound](literature_sumsets.md)

For the simultaneous system, order the nine roots row by row from
`x00` to `x22`. The equations for `i,j ∈ {1,2}` are
`xij³ + x00³ - xi0³ - x0j³ = 0`, with coefficient matrix

```text
 1 -1  0 -1  1  0  0  0  0
 1  0 -1 -1  0  1  0  0  0
 1 -1  0  0  0  0 -1  1  0
 1  0 -1  0  0  0 -1  0  1
```

For a pair of rows, take the upper-left `2×6` block. Its projective
model is three-dimensional in `P⁵`, of degree 9. A bound on this
whole model counts pairs even in fibers of weight zero.

The projective fourfold in `P⁸` is geometrically integral of degree 81.
Indeed, the nine cube values are the nine distinct linear forms
`a_i, a_i+p, a_i+q` in five affine variables. Valuations along their
nine different hyperplanes give nine independent classes modulo cubes.
The affine cover is free over the five-variable coordinate ring with
basis given by powers `0,1,2` of each of the nine roots. Its generic fiber
is a field by Kummer theory, so the cover is integral and has dimension
five. The four cubics then give degree `3⁴`. The Jacobian has full rank
where all roots are nonzero. Before counting, the target discards every
collision hyperplane `xij=xkl` with `(i,j)≠(k,l)`, and keeps the positive
chamber sorted along both axes. The three pairs of repeated rows and the
three pairs of repeated columns are among these discarded loci.
The earlier line-contact theorem also excludes all positive-dimensional
projective linear spaces through a point of this locus, since each
would contain a projective line through the point. In the affine cone
the radial line of each primitive point still supplies its integral
scales. [Line-contact certificate](../lean/TangentGridRigidity.lean) · [Kernel](../evidence/tangent_grid_rigidity_lean.log)

- Brüdern–Wooley, *The Hasse principle for systems of diagonal cubic
  forms*, Theorem 1.1, requires `s > 6r` and all `r`-column minors
  nonzero. Here `s=9`, `r=4`, and the three columns from the first row
  sum to zero. Positivity leaves that dependence intact. The theorem
  supplies existence and a lower bound in its range.
  [Source](https://arxiv.org/abs/1304.5165)
- Dehennin (October 2026), Theorems 3 and 8, applies in arbitrary
  codimension. With `d=81`, the projective dimension is four and the
  affine dimension is five. The bounds are `O(N⁴ (log N)^κ)` for
  primitive projective points and `O(N^(4+1/81) (log N)^κ)` for raw
  integer points. The sublinearity in that paper concerns the degree.
  The earlier Castryck–Cluckers–Dittmann–Nguyen Theorem 1 gives
  `O(N⁴)` for projective points at this fixed degree, and summing over
  scales still gives `O(N⁴)` for all sorted grids. These theorems allow
  restriction to our open locus by upper bounding it by the whole
  variety. Their estimates provide no gain from the restriction or
  improvement on the earlier coarse divisor-based bound.
  [Dehennin, v2](https://arxiv.org/abs/2602.23942v2) · [Fixed-degree bound](https://arxiv.org/abs/1904.13109)
- A `2×2` rectangle has coefficients `(1,1,-1,-1)` and projects to
  the split Fermat cubic surface in `P³`. Its 27 geometric lines pair
  coordinates up to cube roots of unity. A rational point with four
  distinct positive roots is off all of them. The 2026 survey of
  bounds in Browning–Verzobio, §1, gives Salberger's uniform upper
  bound `O(N^(12/7+ε))` for primitive points on a cubic surface
  outside its 27 lines. For the signed primitive count on this
  specific Fermat surface, Sofos proves a lower bound `≳ N (log N)³`.
  These results concern one rectangle. They do not measure the
  subset that extends to three complete rows or count its lifts.
  [Fermat surface](https://arxiv.org/abs/1402.0303) · [Off-line bound cited in §1](https://arxiv.org/abs/2610.13163)

The earlier six-cycle projection is injective on the grid:
`x00³+x11³+x22³=x01³+x12³+x20³`. The remaining cubes are determined
by linear rectangle equations, for example
`x02³=x01³+x12³-x11³`, `x10³=x00³+x11³-x01³`, and
`x21³=x20³+x01³-x00³`. The projection is to one diagonal cubic in
`P⁵`, of dimension four, with coefficients `(1,1,1,-1,-1,-1)`.
All six roots are distinct in the target, so the two triples share
no entry. The 3-dimensional vector subspaces from paired cancellation
in the six-cube paucity problem are thus absent on this positive
image after changing the signs of the last three coordinates.
Brüdern–Wooley give the unrestricted positive bound `O(N^(7/2+ε))`
for this six-variable count. Browning–Glas–Wang, Theorem 1.3, treats the
six-cube equation over `F_q[t]` under two ratios hypotheses; it gives
a bulk term of order `|P|³` in addition to the linear-subspace terms.
Even its analogue over the integers at root cutoff `N` would leave
the three extra cube conditions uncounted. No source checked bounds
that conditioned count by `o(N)`.
[Cycle projection](WholeSquareArrangementCross.md#general-position-covers-and-symmetric-differentials) · [Positive six-cube bound, (1.3)](https://arxiv.org/abs/1404.3846) · [Six-cube asymptotic over function fields](https://arxiv.org/abs/2408.03668)

## Primitive grids and the scale contribution

Let `P(B)` count all primitive sorted positive grids up to height `B`.
Write `Z(g)` for the greatest root of a primitive grid `g`. Every
sorted positive grid has exactly one such representative and one
positive integral scale. The nine roots determine the scale together.
Cube divisibility of the two offsets alone does not establish a common
divisor of the nine roots. The exact counts are

\[
A(N)=\sum_{d=1}^{N}P(\lfloor N/d\rfloor)
    =\sum_{g\text{ primitive},\,Z(g)\le N}\lfloor N/Z(g)\rfloor.
\]

In particular, an eventual sublinear **primitive** count is compatible
with a nonempty finite set of primitive grids. Each surviving primitive
point of height `Z` gives `W(N) ≥ 3⌊N/Z⌋`. In the extended
nonnegative reals,

\[
\lim_{N\to\infty}\frac{W(N)}{3N}=\sum_{g\text{ primitive}}\frac1{Z(g)}.
\]

The upper bound follows term by term from the floor inequality. For
the lower bound restrict to any finite collection of primitive grids
and pass to the limit before taking the supremum over those collections.
A bound `P(N)=O(N^θ)` with `θ<1` would make the reciprocal sum finite
by dyadic summation. Its value would still be positive in the presence
of even one primitive grid. Thus an estimate `W(N)=o(N)` for the open
locus is equivalent to nonexistence. If a theorem isolates exceptional primitive points
or subvarieties, every exception with a positive distinct grid must
also be resolved. In terms of the cube-value cutoff `X`, the required
bound is `o(X^(1/3))`. Even `O(N^(1+ε))` for all ordered positive
completions is compatible with a single primitive grid.

The Lean module checks the bounded start-triple equivalence, the
marked-pair bijection and its binomial weight, uniqueness of the
primitive scaling and the finite floor sum. The asymptotic identity
and the comparison with point-counting theorems are mathematical
arguments in this note. The open estimate is the weighted sum of
new third starts over all pairs and heights. [Pinned kernel and axiom output](../evidence/WholeSquareThirdStarts.kernel.log)
