# Fixed-column-gap translates at b=2241

The two complete rows in additive coordinates have roots
`(188,225,2241)` and `(279,298,2242)`. Write the first two
roots of a proposed third row as `X,Y`. Then
`Y³−X³=H=225³−188³`, and the third value is
`F=X³+2241³−188³`. Permuting the additive cells to the
semi-magic square gives all six sums equal to
`2242³+225³+X³`. [The two complete rows](WitnessGapJoin.md)

Start from the two marked `(Y,X)) pairs and their reflections
`(−X,−Y)`. In each of two rounds retain the input list and add
every affine third intersection of a line through two input
points. A repeated point gives the tangent. Omit a line if its
cubic coefficient vanishes, and remove duplicates after each
round. This procedure accepts the rational denominators it
produces.

The first round gives 12 points and the second gives 40.
Eleven pairs have both roots positive. Nine of those pairs
have a nonintegral coordinate, and nine give eight distinct
positive roots. The exact rational cube test for
`F` succeeds only at the two original pairs, with ninth
roots 2241 and 2242 respectively. Those pairs repeat a known
row, so the search gives zero full witnesses.
[Search output](../evidence/WitnessFixedColumnTranslate.scan.jsonl)

## Eight-cell translates outside the known rows

The proposed inequality is `188 ≤ X ≤ 279` for every
eight-cell translate of these two rows. The examples below
test its two endpoints. Their forced values are positive,
with all six sums equal and no rational cube root of the
forced value.

| Side | `X` | `Y` | Forced value `F` |
|---|---:|---:|---:|
| Below | 1133/18 | 3077/18 | 65598850587005/5832 |
| Above | 1651131/2269 | 1657882/2269 | 135894472983290834632/11681631109 |

`mem_first` and `mem_final` specify the exact finite
enumeration. `census`, `lifts_exact` and `no_complete_roundTwo`
certify its counts and cube exclusions. `below_checked`,
`above_checked` and `control_facts` certify the positive,
distinct eight roots, six sums and forced noncube for each
example. `bracket_false` refutes the proposed inequality.
[Scope](../lean/WitnessFixedColumnTranslate.lean)
[Certificate](../lean/WitnessFixedColumnTranslateCertified.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessFixedColumnTranslate.kernel.log)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
