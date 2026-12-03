# Common decompositions at a marked maximal corner

Fix `N`, the smallest root `a`, and the root `b` immediately above `N`
in the last column. Use the same positions as in the exact-height code.

```text
a  u  v
z  x  b
w  y  N
```

Put `S=a³+N³`, `T=a³+b³`, `D=S-T=N³-b³`. The four rectangle equations
are equivalent to two successive common-summand conditions:

\[
v^3+w^3=S,\qquad v^3+z^3=T,\qquad
y^3-u^3=K,\qquad y^3-x^3=D,\qquad K=N^3-v^3.
\]

At the first stage choose `v` occurring in both sums, then recover `w,z`.
The second stage chooses the common upper root `y` in the two differences.
Retaining positivity, order and distinctness gives exactly the marked
fiber of the original layer. The earlier ninth-cell test
`a³=u³+w³-y³` follows by subtracting the first sum from the equation
for `K`. Conversely the ninth-cell test and the earlier three gap
equations give both common sums and both common differences.
[Algebra and exact scope](../lean/WholeSquareCommonDecompositions.lean)

## Polars and the divisor code

For a positive pair of roots `r,s`, write `P=r+s` and `Q=s-r`. A sum
`U=r³+s³` has `P | U` and `4U=P(P²+3Q²)`. A positive difference
`V=s³-r³` has `Q | V` and `4V=Q(Q²+3P²)`. In each case the polar square
and the parity and positivity of `(P±Q)/2` are exact tests of the pair.
For the first common-summand stage, the two sum divisors are `v+w`
and `v+z`. Their difference `w-z` is a divisor of `D` and determines
the ordered pair `(z,w)` because its cube difference is `D`. One of
the sum equations then determines `v`. At the second stage, `y-x`
determines `(x,y)` from `D` and the equation for `K` determines `u`.
Thus each stage is injective into a single step divisor of the
**same** integer `D`. Each occurrence of a step must pass its actual
cube conditions.

The first stage excludes the known pair `(b,N)`. The second excludes
that pair and the pair `(z,w)` already chosen at the first stage.
Consequently for every `N : ℕ` and every `a,b : ℤ` with `b<N`, the
number of marked integral grids is bounded by

\[
\#\{g\in\mathrm{ExactGrid}(N):g_{00}=a,\ g_{12}=b\}
\le (\tau(N^3-b^3)-1)(\tau(N^3-b^3)-2).
\]

Lean injects the fiber into the ordered distinct pairs of divisors
after erasing the anchor step `N-b`. The subtractions are in `ℕ`,
so this also handles `τ(D)≤2`. The remaining equations test which
codes lie in the image. The bound uses uniqueness once each pair
is fixed. It gives
`O_ε(N^ε)` per marked fiber by the classical divisor estimate,
since any nonempty fiber has `0<b<N`. The divisor cap itself
can grow even at fixed mark ratios. Taking `(N,a,b)=(3m,m,2m)`
gives `D=19m³`. For squarefree `m` coprime to 19, this has
`τ(D)=2·4^ω(m)` at the parameter level.
[Finite cardinal bound](../lean/WholeSquareCommonDecompositions.lean)

## What the moving curves give

Write `C(p,q)` for the projective curve in `P³` given by
`Y³-X³=pW³, Z³-X³=qW³`. The first common-summand curve is
`C(T,S)` on `W=1` via `(X,Y,Z)=(-v,z,w)`. The fixed point
`(-a,b,N)` is excluded by `a<v`. The second curve is
`C(K-D,K)` via `(X,Y,Z)=(u,x,y)`. It contains the two marked
points `(a,z,w)` and `(v,b,N)`, excluded by `a<u<v`.
For admissible first marks `0<a<v<b<N`, both coefficient pairs
have `0<p<q`. Thus each curve is a smooth geometrically integral
complete intersection of two cubics. The functions `X³+p` and
`X³+q` have disjoint simple zero sets in the affine chart, which
proves geometric integrality by independence modulo cubes.
The two gradients have rank two everywhere. In particular if
`Y=Z=0`, the equations force `X=W=0`, and if exactly one of `Y,Z`
is zero its row has a nonzero derivative in `X` or `W`.
Adjunction gives degree 9 and genus 10. The sole rational point at
infinity `[1:1:1:0]` is also excluded at each stage. The affine
coordinates being counted have absolute values at most `N`.

- Dimitrov–Gao–Habegger, Theorem 1.1, bounds each rational fiber
  by `c(10,1)^(1+ρ)` where `ρ` is the Jacobian rank. Yu–Yuan–Zhou
  (2026), Theorem 1.3, gives the explicit genus-10 bound
  `B(ρ)=10^21 (1+5/(4√10))^ρ`. With curve bounds `B₁,B₂` uniform
  on the respective stages, the marked fiber is bounded by
  `(B₁-2)(B₂-3)` using the exclusions above. A uniform rank cap
  for both families would therefore suffice. The curve of the
  second stage depends on the first shared summand `v`. Theorem 1.2
  of Yu–Yuan–Zhou also applies to a subgroup after translation by a
  known point. A uniform rank cap for a subgroup containing all
  admissible candidates would suffice. The available marks supply
  individual points, and containment of the candidates remains open.
  [Rank bound](https://arxiv.org/abs/2001.10276) · [Explicit preprint](https://arxiv.org/abs/2602.01820)
- Katz–Rabinoff–Zureick-Brown, Theorem 1.1, gives the constant
  `7448` over `Q` when the genus-10 Jacobian rank is at most 7.
  That hypothesis has no uniform verification for these marks.
  A bound depending only on the genus for all rational points
  would suffice, for example via the conditional uniformity of
  Caporaso–Harris–Mazur. The unconditional affine determinant
  bound in degree 9 and ambient dimension 3 is
  `O(N^(1/9) log N)` at each stage. Their product is weaker for
  integral roots than the bound from the two step divisors.
  [Small rank](https://arxiv.org/abs/1504.00694) · [Conditional uniformity](https://doi.org/10.1090/S0894-0347-97-00195-1) · [Affine bound](https://arxiv.org/abs/1904.13109)

For fixed rational ratios `(a/N,b/N)`, normalize the maximum to 1.
Rational points on the first curve are finite by Mordell. For each
first point the second curve is fixed over `Q` and also has finitely
many rational points. Thus there is an unconditional finite bound
depending on **both ratios** for all integral grids at a given
physical scale with those ratios. Changing only the physical scale
multiplies both curve coefficients by a cube and preserves the
rational isomorphism class. If the ratios move, the coefficient
ratios move as well. A uniform bound across all marks is open in this
analysis. Even a uniform bound per marked triple would leave the
number of successful `(a,b)` choices at a given `N` to control.

Lean certifies the four equations, the forced second-stage marks,
exact polar reconstruction, the injective step parameters and the marked
divisor inequality. The curve geometry and rank-dependent
applications use the stated external theorems. [Pinned kernel and axiom output](../evidence/WholeSquareCommonDecompositions.kernel.log)
