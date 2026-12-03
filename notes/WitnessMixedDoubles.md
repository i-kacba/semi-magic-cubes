# Bounded score ties and mixed doubles

R47 first searches exact ties between transversal products. If
the tied parity is `(k,u,u)` and the other is `(p,q,r)`, divide
all scores by `u`. The product identity gives `k/u=abc`, where
`a=p/u`, `b=q/u`, and `c=r/u`. The cube sum gives

\[a^3+b^3+c^3=2+(abc)^3,\qquad
c^3=\frac{2-a^3-b^3}{1-a^3b^3}.\]

When the ratios avoid one, this is equivalent to the reciprocal
sum in the tie parameterization. On a sorted grid with a cycle
tie, two opposite-parity ratios lie below one. On an adjacent-swap
tie, two lie above one. The pilot takes two ratios below one
with reduced denominators at most 16, and also the reciprocals
of both. Ordering the two positive fractions eliminates exchange
without a bound on the third ratio. There are 79 fractions and
6,320 tests. The forced value is never a rational cube.
[Normalized equations and exhaustive pilot](../lean/WitnessTieProfiles.lean)
· [Pilot output](../evidence/WitnessTieProfiles.scan.jsonl)

The physical reconstruction would use each designation of the
three score ratios as the two successive interior ratios and the
normalized interior root. They determine the parameters of the
tied fibre by `recover` and `interior_lift`. The pilot's lift code
uses a reciprocal axial root to specify `X`, tests the three
other axial cubes, and checks all nine additive values. The empty
profile list rules out the stated score band before any axial test.
[Tied grid reconstruction](WholeSquareMixedCubicTieGeometry.md)
· [Symmetric lift and converse](../lean/WholeSquareScoreDoubleBranch.lean)

## Mixed doubles outside R46

The ten listed gaps use only the 60-grid corner archive portion
of R46. Each group has three distinct marked rational points.
The selected gaps are the first ten representatives by integer
size with those archive and mark conditions after skipping 721,
whose earlier denominator analysis is indexed separately.
[R46 class assignments](../evidence/WitnessCubeClassJoin.groups.jsonl)
· [Selection and coverage](../lean/WitnessMixedDoubles.lean)

For every ordered distinct pair `P,Q` test `2P+Q` and `2P−Q`,
including the reflections of their finite results. The reversed
order supplies `P+2Q` and, up to reflection, `P−2Q`. The first
step is the tangent at `P`. The second is the chord through the
doubled point and the signed second mark, with the tangent used
if those points coincide. The filter removes the R46 input marks
with both signs and the entire signed one-chord output of R46 at
the chosen gap. The archive index check puts these classes outside
the R45 catalogue. Each surviving positive `(Y,X)` gets every
attached offset `e`, with the exact cube test on `X³+e`.

There are 120 distinct signed points after exclusion, yielding
43 positive forced-value tests. Each gives a valid eight-cell
array from the two saved full rows in its class, with a noncube
in the ninth position. No new complete line occurs, so the
join has no three-line candidate. `mix_enumerated` proves the
coverage of the mixed words and `fresh_exact` proves the
duplicate filter. `no_completion` verifies the forced third-cell
exclusion for every permitted word, sign and attached offset.
[Scan and reduction data](../evidence/WitnessMixedDoubles.scan.jsonl)

All ten curves have two independent rational marks. At the
indicated good prime in each result record, the Mordell images
of the first two marks and their sum lie outside the subgroup
of doubles. The rank certificate checks each reduction and a
nonsquare `X−e₀` with `e₀³=432D²` for each of the three images.
For a finite double this quantity is a square by the explicit
doubling identity. The rational Mordell curve has no rational
two-torsion because `432D²` is a noncube. A relation between the
two marks would have both coefficients even by good reduction.
Dividing the relation by two and repeating forces both to vanish.
The good-reduction homomorphism is the standard elliptic-curve
input to this rank argument.
[Doubling formula and finite rank checks](../lean/WitnessMixedDoublesRank.lean)

## A new eight-cell extension

On gap `170548651`, the marked points `(555,74)` and `(592,333)`
give the positive reflection of `2P+Q`

\[ (Y,X)=\left(\frac{1533947924}{2131343},\frac{1251069123}{2131343}\right). \]

Together with `(74,555,291)` and `(333,592,394)`, this gives eight
distinct positive roots with six equal sums after the usual
permutation. The ninth value is
`2192800200616978279472660696/9681887697839410607`, a positive
noncube. The example refutes exhaustion of the positive eight-cell
extensions of these two rows by the marked one-chord roster.
[Eight roots, six sums, new point, and ninth test](../lean/WitnessMixedDoublesControl.lean)

## Reproduction

Run from `src` in the original environment under the existing shared lease.
The Formal Conjectures pin is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
with Lean 4.33.1.

See the [Lean replay instructions](../LEAN.md).

[Pinned kernel, source hashes and `#print axioms`](../evidence/WitnessMixedDoubles.kernel.log)
