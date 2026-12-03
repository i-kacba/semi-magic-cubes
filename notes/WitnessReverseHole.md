# Reversing the open cell with the R47 axes

R48 reconstructs all 43 positive eight-cell trials from the ten
R47 mixed-double curves. Write an R47 trial before rearrangement
as two full rows `(a₀,a₁,a₂)`, `(b₀,b₁,b₂)` and a partial row
`(x,y,·)`. The transpose fixes the two full lines
`(a₀,b₀,x)` and `(a₁,b₁,y)`. Their relative cube gaps agree.
The third line already has two known roots `(a₂,b₂)` and a
forced noncube in its third position. The new search keeps the
six roots of the two full lines and replaces the third line.
[R47 provenance and previous ninth-cell tests](WitnessMixedDoubles.md)

## Exact search scope

Each of the 43 transposed strips supplies all three position
pairs. For a selected increasing root pair `(X,Y)` on one
full line write `d=Y³−X³` and `e=Z³−X³`, where `Z` is its
remaining root. The other full line supplies the same two
offsets. A replacement has to satisfy both
`Y′³−X′³=d` and `Z′³−X′³=e`.

Use the whole R46 catalogue of 1,129 marked pairs in 545 cube
classes. For a positive reduced gap `d=a/b`, its integral class
representative is `a b²=d b³`. Look up the class signature and
rescale by the exact positive cube root of the gap ratio.
Class invariance and uniqueness of the catalogue signature
ensure that any compatible marked pair is included. Matching
`e` after the same cube rescaling is the full catalogue shape
test.
[Exact lookup and transport](../lean/WitnessReverseHoleCatalogue.lean)

For each position pair, take the transported catalogue points
and the two points from the retained axes on `Y³−X³=d`. Add
one chord between distinct points when at least one endpoint
is a retained-axis point. Use both choices of sign on the
second endpoint and include both reflections of each finite
output. Lexicographic order removes duplicate pairs. Remove
the two retained pairs and the original partial pair when the
chosen positions contain it. For every remaining positive
candidate with `X′³+e>0`, test that value for an exact rational
cube. A hit would give the third line and go through the standard
permutation, distinctness, positivity and six-sum checks.
[Source and chord coverage](../lean/WitnessReverseHole.lean)

## Results

The 43 sorted shape keys are distinct. None of the 129 gap
placements has a complete catalogue shape match. A catalogue
class matches in 43 placements. The combined finite rosters give
154 positive point occurrences after the repeat filter. Of these,
147 have a positive forced remaining value and all 147 fail the
rational cube test. In 104 trials the omitted position changes
and the other eight entries are distinct positive cubes.
[Exact scan](../evidence/WitnessReverseHole.scan.jsonl)

`strips_exact` identifies the transposed seeds with the positive
R47 inputs. `pair_covered` and `candidate_exact` give the precise
positions, chord scope and duplicate filter. `no_catalogue_shape`
excludes two simultaneous offsets on a rescaled catalogue line,
and `no_third_line` excludes them at each tested positive point.
Other rational points on the two-shift fibres remain outside
this finite result.
[Complete kernel replay](../lean/WitnessReverseHoleCertified.lean)

## Moving the hole while holding the six cubes fixed

At R47 gap `170548651` the retained lines are
`(74,333,1251069123/2131343)` and
`(555,592,1533947924/2131343)`. The original third line has
known roots `291,394` in positions 0 and 1. Using positions 0
and 2 gives the new point

\[ (Y',X')=\left(\frac{3918469825181806}{4542622983649},
                 \frac{3455079310399347}{4542622983649}\right). \]

The remaining position is now 1. Under the six-sum permutation,
the hole moves from the centre to the lower-left cell. Both
arrays keep the same six roots and have eight distinct positive
roots. Both forced ninth values are positive rational noncubes.
The changed position disproves that the fixed six cubes force
the open cell to remain at the centre.
[Both arrays, sums and ninth-cell certificates](../lean/WitnessReverseHoleControl.lean)

## Reproduction

Run from `src` in the original environment under the shared lease at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).

[Pinned kernel, SHA-256 and `#print axioms`](../evidence/WitnessReverseHole.kernel.log)
