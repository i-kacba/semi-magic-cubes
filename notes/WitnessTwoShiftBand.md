# Denominator bands for the saved shifts 10621 and 6229477

The fourth saved gap pair gives the aligned rows
`(59,60,186)` and `(3,22,184)` with shifts
`H=10621` and `K=6229477`. The earlier certificate covers
integral rows for this seed. The new input is a band of
reduced denominators for its positive rational completions.
[Saved integer scope](saved_seed_completion.md)

For positive roots `X,Y,Z`, the target equations are
`Y³=X³+H` and `Z³=X³+K`. Adding an integer preserves the
reduced denominator of a rational number, and cubing
cubes its reduced denominator. Thus all three roots have
one reduced denominator `d`. Clearing it gives
`b³=a³+Hd³` and `c³=a³+Kd³`, with `gcd(a,d)=1`.

For each fixed `d`, put `D=Hd³`. Every positive first
pair has `t=b−a>0`, `t∣D` and `t³≤D`. The identity
`4(D/t)−t²=3(2a+t)²` recovers the only possible first
root for that step. Check exact equality and coprimality,
then test whether `a³+Kd³` is a cube. The divisor bound
supplies the entire search at each included denominator.
[Exact generator and coverage](../lean/WitnessTwoShiftBand.lean)

## Results

- For `2≤d≤64` there are 126 integer first pairs at the
  corresponding scales. Each is a rescaling of an
  integral pair, so none has reduced denominator `d`.
- The secant through `(60,59)` and `(−3,−22)` on the
  curve in `(Y,X)) produces the positive pair
  `(8859/386,4387/386)`. The exhaustive window
  `385≤d≤387` has 2, 3 and 2 first pairs respectively.
  Exactly one survives coprimality, the secant pair.
  Its ninth numerator is `358356953054115`, a noncube.

`no_completion_in_bands` covers both denominator intervals
for all positive rational roots satisfying the two shifts.
[Low band](../lean/WitnessTwoShiftBandLow.lean)
[Secant window and final theorem](../lean/WitnessTwoShiftBandHigh.lean)
[Low scan](../evidence/WitnessTwoShiftBand.scan.jsonl)
[Window scan](../evidence/WitnessTwoShiftBand.high.jsonl)

The secant pair gives eight distinct positive cubes with the
two saved rows. Its forced value is
`358356953054115/57512456`. It refutes the hypothesis that
the least denominator of every positive eight-cell completion
shares a prime with the smaller shift. Here
`gcd(386,10621)=1`. Lean verifies the eight roots, all six
sums and the forced noncube.
[Control and hypothesis](../lean/WitnessTwoShiftBandControl.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessTwoShiftBand.kernel.log)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
