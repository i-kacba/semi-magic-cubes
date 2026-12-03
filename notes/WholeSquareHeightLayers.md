# Exact root-height layers

Let `A(N)` count sorted positive distinct root grids with largest root at
most `N`, and put `L(N)=A(N)-A(N-1)` for `N≥1`. The largest root sits at
`g22`. Each primitive grid `G` of height `Z(G)` gives a root grid in layer
`N` exactly when `Z(G)` divides `N`, with the unique scale `N/Z(G)`. The
factorization and its uniqueness cover every grid in the layer. Thus

\[
L(N)=\#\{G\text{ primitive}:Z(G)\mid N\}.
\]

Equivalently, dividing all roots by the largest root gives a rational
grid with largest root 1. Its least common denominator equals the
primitive height, since an integer multiple of all normalized roots
has integral coordinates exactly when its multiplier is divisible by
that height. Consecutive positive layers have disjoint sets of these
normalized grids. A shared grid would have height dividing both `N`
and `N+1`, and every primitive height is at least 9.
[Lean layer equivalence and adjacent layers](../lean/WholeSquareHeightLayers.lean) · [Kernel](../evidence/WholeSquareHeightLayers.kernel.log)

## What layer bounds and periods imply

- A bound `L(N)≤C` at every positive height is equivalent to there
  being at most `C` primitive grids. Any finite selection occurs
  together at a common multiple of its heights. For a finite total
  set, the bound is attained at every common multiple. The same
  equivalence holds for a bound past any threshold, since each common
  multiple can be multiplied to clear it. A cardinality bound by itself
  gives no explicit height cutoff.
- If `L(N+T)=L(N)` eventually for a positive `T`, every primitive
  height divides `T`. To see this, take a positive multiple `b` of
  `T` past the threshold. For any primitive height `z`, the layer
  at `bz` contains all primitive representatives from layer `b`
  and also the chosen representative of height `z`. By periodicity
  the finite counts at `b` and `bz` agree. Thus every representative
  occurs at `b`. Layer `b+T` has the same count and is a subset of
  that whole set. Now `z` divides both `b` and `b+T`, so it divides
  `T`. The proof uses the eventual equalities only at multiples of
  `T`, and works with an unknown threshold.
- Conversely, a positive common multiple `T` of all primitive heights
  is a period from `N=1`. At that height `L(T)` equals the total
  number of primitive grids. An eventual period exists exactly when
  the primitive set is finite. Its least positive period is the lcm
  of the primitive heights, with value 1 for the empty set. A known
  period gives an explicit height cutoff `Z≤T`. A positive period
  below 9 would therefore force the primitive set to be empty.

The `o(N)` criterion from cumulative counting asks for more than
uniform boundedness of the layers. One primitive grid of height `Z`
already contributes 1 on every multiple of `Z` and at least
`⌊N/Z⌋` to `A(N)`. For a finite nonempty primitive set, the layers
are bounded and periodic and `A(N)/N` converges to the strictly
positive sum `∑_G 1/Z(G)`. In particular, even a layer bound of 1
would still leave the existence of one primitive grid open.
[Earlier scale sum](WholeSquareThirdStarts.md#primitive-grids-and-the-scale-contribution)

## What fixing the actual maximal corner gives

Use zero-based indices and write the root array as

```text
a  u  v
z  x  b
w  y  N
```

Choose `b=g12`, so the last two rows have common cube difference
`D=N³-b³>0`. Both `y³-x³` and `w³-z³` equal `D`. For a positive
cube difference `d`, a possible ordinary step `s>0` divides `d`,
and fixes the smaller root through `d=s(3r²+3rs+s²)`, strictly
increasing in `r>0`. Thus two divisor choices fix `(x,y)` and `(z,w)`.
Next `E=N³-y³>0` fixes `v³-u³`, so a divisor choice of `E` fixes
`(u,v)`. The remaining cell must satisfy

\[
a^3=u^3+w^3-y^3.
\]

These three gap equations and the last equation give the four independent
rectangle equations for the displayed array. Keeping positivity, order
and distinctness gives exactly the target layer. In particular, the
last expression must be a positive perfect cube, and its root must
obey those inequalities. The rest of the reconstruction only supplies
candidates for this test.

The corresponding injection into a bounded root choice and three
divisor choices gives the pointwise bound

\[
L(N)\le N\left(\max_{1\le d\le N^3}\tau(d)\right)^3
      = O_\epsilon(N^{1+\epsilon}) .
\]

This holds for each height and follows directly from the corner
equations. The Lean bound takes any uniform bound on `τ(d)` for
`1≤d≤N³` as an explicit input. The displayed asymptotic uses the
classical divisor estimate. The exact ninth cube appears at the final
test, and this counting bound uses only uniqueness of that root. A
uniform constant would require a bound on how many descriptors pass
the final cube and order tests across all values of `b,D,E` at one
height. Similarly, a period would require information tying the full
sets of successful descriptors at different heights. The disjointness
of successive normalized layers excludes a comparison that transports
the same primitive grid from one height to the next.
[Corner theorem](../lean/WholeSquareHeightCorner.lean) · [Kernel](../evidence/WholeSquareHeightCorner.kernel.log)

For one fixed axial gap `H`, the earlier estimate `600 N⁴ < H³`
bounds the possible heights. At fixed `N` in the layer computation,
`D` and `E` range with the boundary roots. Bounding completions for
each fixed gap by a growing divisor bound gives no constant upper
bound for the candidates that pass the ninth-cube test across the
changing gaps. [Fixed-gap bound](../lean/WholeSquareSharpAxialGap.lean)

As a limit of the counting strategy, abstract heights
`2^(2^(i+2))` for `i=0,1,…` give an unbounded layer count of order
at most `1+log log N` for `N≥2`. At `N=2^(2^(i+2))` the layer
contains the first `i+1` objects. This example concerns abstract
divisor-count functions with heights at least 9. A growing pointwise
bound cannot be converted into a finite primitive set by the
common-multiple argument alone.
