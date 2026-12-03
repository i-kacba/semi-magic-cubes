# AP-free pairwise control and common scales

Lean file: [PairwiseScaleControl.lean](../lean/PairwiseScaleControl.lean). It imports
`PairwiseGapControl`, uses standard axioms only, and has no `sorry` or `native_decide`
([log](../evidence/pairwise_scale_control_lean.log), a clean sequential build of CubeProgressions →
PairwiseGapControl → PairwiseScaleControl, Lean 4.33.1). Scripts:
[pairwise_scale_control_rootno.py](../evidence/pairwise_scale_control_rootno.py) (root numbers over all
scales) and [pairwise_scale_control_certify.py](../evidence/pairwise_scale_control_certify.py) (PARI
witnesses).

## Proved in Lean

`cell3 i j = 84 (1 + a i + b j)` with `a = (0, 25, 52)` and `b = (0, 18, 33)`. The cells are
`84·{1, 19, 34, 26, 44, 59, 53, 71, 86}`.

- The array is additive, positive and injective, and no three cells are in arithmetic
  progression (`cell3_apfree`, `decide`). So Euler's three-cell test (`noCubesInAP`) does not
  apply, unlike the two controls in [pairwise_gap_control.md](pairwise_gap_control.md).
- **`pairwise_control3`.** Each of the 24 distinct positive differences `84 g` has an explicit
  witness `y³ − x³ = 84 g` with `x, y > 0`. The longest has 28-digit denominators.

## Computation (PARI 2.x via cypari2, not formalized)

- **Witness source.** Each witness comes from an `ellrank` generator of `Y² = X³ − 432c²`, with
  `c` the cube-free part. It is mapped to `x³ + y³ = c` by `x = (36c+Y)/(6X)` and
  `y = (36c−Y)/(6X)`, then a small multiple with `xy < 0` is taken. Classes `126`, `420` and
  `2100` have rank 2; the other 21 have rank 1.
- **Root numbers.** `W(c) = −w₃(c) ∏_{p∣c, p≡2 (3)} (−1)`, with `w₃(c) = −1` iff
  `c ≡ ±1, ±3 (mod 9)`. This agreed with `ellrootno` on about 800 values. Over a scale `λ`, the
  24 root numbers depend only on three things:
  - the exponents mod 3 of `λ` at 3 and at the primes of the gaps;
  - `λ' mod 9`;
  - the sign `χ(λ')`.

  Here `λ'` is the part of `λ` coprime to those primes. So the minimum over **all** rational
  scales of the number of classes with `W = +1` is a finite search. The search is exhaustive
  branch-and-bound, so the minima below are exact relative to the formula.

## Common scales for given shapes (computation)

**Shape `(5, 53, 34, 47)`**, which passes all 18 rectangle projections. This is `H = (5, 53)`,
`V = (34, 47)`; its 24 gaps are distinct.

- **`λ = 1`.** `ellrank` gives upper bound 0, i.e. rank 0, for the classes of
  `5, 11, 23, 24, 29, 39, 47, 52, 76, 81, 100`. Ten distinct classes fail; `24` and `81` share
  class `3`.
- **All scales.** Every rational scale leaves at least 5 classes with `W = +1`. A pass would need
  5 even classes of rank `≥ 2` at once. The minimum 5 is attained, e.g. at `λ = 553610`. There
  `19λ`, `100λ` and `134λ` have rank 2, but `29λ` and `76λ` have rank 0, so it fails.
- **Scan.** Over cube-free `λ ≤ 1.7·10⁵` the minimum is 6. In all 117 scales with six even
  classes, some even class has rank `< 2`. No passing scale was found. Whether one exists at
  larger `λ` is open.

**Eight-cube tuple `(240597, 1147627, 4118877, 231536907)`.**

- Every scale leaves at least one class with `W = +1`.
- At `λ = 1` the class `29283445` is unconditionally rank 0 (`EightCubeDescent`).
- The scales attaining the minimum are huge, about `4·10²⁸`, with classes near `10³⁷`. They
  were not tested.

## Searches

- **No universal parity obstruction.** Among 356 random shapes, 5 admit a scale with `W = −1`
  on all 24 classes. For six AP-free shapes that admit one, the smallest such scale is
  `≥ 2.3·10⁹`.
- **How the control was found.** It allows a few even classes, provided PARI shows they have
  rank 2. It was found in a nine-minute random scan of AP-free shapes with entries `≤ 30` and
  scales `≤ 300`.
- **No full grid.** No full cube grid appeared.
