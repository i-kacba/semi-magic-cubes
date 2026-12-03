# Extreme-column translate of the lower R35 control

The lower R35 control has two complete columns. Read those
columns as rows, and put the two extreme roots first:

| Row | First | Second | Unused |
|---|---:|---:|---:|
| 1 | 1133/18 | 1640559997/2187324 | 3077/18 |
| 2 | 279 | 1667925685/2187324 | 298 |

This fixes a curve `Y³−X³=H` with
`H=4412854220771784184178870989/10465002937649548224`
and forced value `F=X³+4745953`. The two rows satisfy
both translate identities. The five R34–R35 column-gap
curves were checked before the scan. The new `H` lies in
a different rational cube class from each of their gaps.
[R35 control and scope](WitnessTransposedSecants.md)
[New gap and class certificate](../lean/WitnessNestedColumnSecants.lean)

Start with the two marked `(Y,X)` pairs and their signed
reflections `(−X,−Y)`. In each of two rounds retain every
input point and add all affine third intersections from
ordered input pairs, using the tangent at a repeated anchor.
Discard a line when its cubic coefficient vanishes and remove
duplicates after each round. The generator produces 12 points
in the first round and 40 in the second, including 15 positive
pairs, all nonintegral. Thirteen pairs give eight distinct
positive roots and a positive forced value. The exact
rational cube test on those 13 values gives zero lifts.
`exact_first`, `exact_second`, and `census` certify these
particular two rounds.
[Scan](../evidence/WitnessNestedColumnSecants.scan.jsonl)

## Unequal reduced denominators

The hypothesis asks whether `den X=den Y` in every positive
eight-cell translate of this six-cell seed. Seven admissible
pairs in the generator have unequal reduced denominators.
Retain the following one:

| Root | Exact value |
|---|---:|
| `X` | 4390252918599339747845478580281247/8532629466629686327623389205762 |
| `Y` | 853571458730011759261895693665299908773/1036868067525906223160139009505786716 |

The Lean example checks positivity, eight distinct roots,
the exact reduced denominators, all six sums after the
semi-magic permutation, and the positive forced noncube.
`same_reduced_denominator_false` refutes the hypothesis.
[Certificate](../lean/WitnessNestedColumnSecantsCertified.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessNestedColumnSecants.kernel.log)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1), using the saved R35 comparison and controls.

See the [Lean replay instructions](../LEAN.md).
