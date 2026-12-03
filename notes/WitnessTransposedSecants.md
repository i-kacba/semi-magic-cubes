# Column pairings and transposed secant controls

For two aligned rows `(a,b,c)` and `(d,e,f)` in additive
coordinates, the first two columns give
`Y³−X³=H=b³−a³=e³−d³`. The last cell is forced to be
`F=X³+K` with `K=c³−a³=f³−d³`. Start from `(b,a)`,
`(e,d)) and their signed reflections. Each of two rounds
retains the input points, adds the affine third intersections
from all ordered pairs and removes duplicates. Repeated
points give tangents. The generator admits every denominator
it produces.

## Compare the three original pairs

Use the rows `(188,225,2241)` and `(279,298,2242)`.
Columns are numbered from zero. The first pair uses the
certified R34 checkpoint, and the other two run the same
two-round protocol on their own curves.

| Columns | `H` | `K` | Positive pairs | Eight distinct roots | Positive `F` with eight distinct roots |
|---|---:|---:|---:|---:|---:|
| 0, 1 | 4745953 | 11247838849 | 11 | 9 | 9 |
| 0, 2 | 11247838849 | 4745953 | 15 | 13 | 13 |
| 1, 2 | 11243092896 | −4745953 | 15 | 13 | 12 |

Each curve gives 12 points in round one and 40 in round two.
The exact cube test gives zero ninth roots among the
configurations with eight distinct roots and positive
`F`. The original pair's only cubic lifts are the two
known repeated rows. [R34 data and proof](WitnessFixedColumnTranslate.md)
[Alternate pairing certificates](../lean/WitnessTransposedSecantsPairings.lean)

## Transpose the two R34 controls

Each R34 control supplies two complete columns. Use these as
the new complete rows, and pair their extreme roots. Both
offsets are positive, so each positive candidate pair also
has a positive forced value. The new six-cell seeds and their
two-round outcomes are as follows.

| Seed | Complete rows in generator order | `H` | `K` | Positive pairs | Eight distinct roots |
|---|---|---:|---:|---:|---:|
| Below | (1133/18, 279, 188), (3077/18, 298, 225) | 125202851011/5832 | 37297307467/5832 | 13 | 11 |
| Above | (188, 1651131/2269, 279), (225, 1657882/2269, 298) | 4423748168649379843/11681631109 | 15072967 | 15 | 13 |

Both searches give 12 round-one points and 40 round-two
points. All positive pairs in the two transposes are
nonintegral. Their 24 positive eight-cell translates give
zero rational ninth roots. The five tested gaps are in
pairwise distinct rational cube classes, which excludes
identification of the searches by common rational scaling.
[Gap classes and offset signs](../lean/WitnessTransposedSecantsClasses.lean)

The denominator-support hypothesis says that, for a given
six-cell seed, every prime in a reduced denominator of
`X` or `Y` already divides a denominator of the six fixed
roots. This fails for each transposed seed. In the first,
`(X,Y)=(1640559997,1667925685)/2187324` introduces prime 43
with input denominator lcm 18. In the second, the pair in
`above_control` introduces prime 2 with input denominator
lcm 2269. Both controls have eight distinct positive cubes,
all six sums equal with their positive forced value, and a
noncube ninth cell. The scope certificates and exact forced
values are recorded with each example.
[Below certificate](../lean/WitnessTransposedSecantsBelow.lean)
[Above certificate](../lean/WitnessTransposedSecantsAbove.lean)
[Search evidence](../evidence/WitnessTransposedSecants.controls.jsonl)

`mem_first` and `mem_final` give the generator's exact
membership conditions. `no_completion` takes the certified
empty lift list and excludes every rational ninth root in
the corresponding finite scope. [Common proof](../lean/WitnessTransposedSecants.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessTransposedSecants.kernel.log)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1), using the saved R34 checkpoint.

See the [Lean replay instructions](../LEAN.md).
