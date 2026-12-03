# Varying-sum incidence rosters from disjoint transversals

Start with the root placement `[?,u,v; w,e,f; z,h,i]`. Keep
`u,v,w,z` fixed, with `u³+v³=w³+z³`. Vary the two opposite pairs
`(e,i)` and `(f,h)` on the difference curves
`e³−i³=v³−w³` and `f³−h³=u³−w³`. Each move changes the common
sum `S=w³+e³+f³` and forces the corner `S−u³−v³`.
Lean checks all six sums under these identities.
[Construction](../lean/WitnessVaryingTrades.lean)

## Input and complete scope

The eight roots below are listed in row order, omitting the corner.

- `(16904,34596,24273,1001970,17463,31727,24550,1001961)`, the saved
  `fresh_eight_cube` example.
- `(94581,848160,277140,3889260,5300,838581,273419,3876240)`, the
  saved corner control whose first failed prime was 193.
- `(74655,1341025,420280,5143137,43575,1327200,419650,5113512)`,
  the saved `round12_example_1`.

For each difference curve, start at its seed pair and `(−h,−r)`
for a seed pair `(r,h)). Apply the full secant-and-tangent recurrence
of R22 twice. Each list has eight rational points. Use every pair
from the Cartesian product of the two lists. Retain the grids whose
eight roots are positive and distinct and whose forced corner is
positive. The three seeds give 8, 12 and 12 such grids with 32
distinct sums. The three unchanged seeds serve as controls.

At each of the four shared roots of a grid's complete lines,
take the complementary pairs `P,Q`. Add both orientations of the
second argument for the secants from `P,Q`, from `P` and the tangent
point at `Q`, and from `Q` and the tangent point at `P`. Retain
positive distinct triples and deduplicate by their three-root sets.
Group all lines by exact common sum. The previous OEIS and R20
rosters cover sums at most `10^12`. The least fixed root in the
first term `w³` of our positive sums is `w=24273`, so these rosters
give different sums. [Previous integer rosters](WholeSquareTrades.md)
[Previous rational rosters](WitnessR20.md)

## Results

Lean certifies all 329 listed triples, split as 108, 106 and 115
across the three families. Each additional line shares at most one
root with the rest of its roster. Any line of a four-cycle with
distinct contacts thus comes from the original four lines.
Every roster peels to empty, excluding a six-edge trade on any of
the 32 listed sums using these triples. The separate exact corner
test rules out all 32 marked completions, and the same result holds
after clearing any common denominator. The scope of these exclusions
is the declared generation and the resulting lists.
[Coverage and six-edge exclusion](../lean/WitnessVaryingTradesSearch.lean)

## New eight-cube controls

The 29 changed grids have different sums from the three starting
grids. Three retained examples test whether making the four marked
roots primitive forces the remaining four roots of a compatible
four-cycle to be integral. After dividing the four marked roots by
their gcd, the common root denominators in the three examples are
`2759692996501289`, `338396649915`, and `56029591497602905`.
Thus primitive integral marks can admit a four-cycle with
nonintegral roots and a noncube at the corner.
Lean verifies membership, positivity, distinctness, all six sums,
the exact denominator, and the primitive integer roots obtained
by clearing it. The saved 4,315-control integer archive has maximum
root `3147984580`. Each of the retained primitive grids has a
larger root, so no retained grid duplicates that archive up to scaling.
[Three verified examples](../lean/WitnessVaryingTradesControls.lean)
[Exact search output](../evidence/WitnessVaryingTrades.search.jsonl)
[Lean axiom audit](../evidence/WitnessVaryingTradesR24.kernel.log)

## Next experiment

Group the saved controls by the cube class of the sum, scale each
group to one sum, and combine independent four-cycles within it.
This can supply lines with two shared roots directly, which the
local chord attachments in this run never supplied.

## Reproduce

From `src` in the original environment.

See the [Lean replay instructions](../LEAN.md).
