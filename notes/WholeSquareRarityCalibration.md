# Calibrating one-cell and two-cell closures

The paired population has 56,848,961 marked six-cell scaffolds. Of these, 20,096 close on A,
13,147 close on B, and two close on both. Both joint closures use the same primitive Boyer
crossing. The counts measure this bounded integral experiment, with eligibility fixed before
either test. [Census code](../evidence/WholeSquareRarityCalibration.py) · [Data](../evidence/WholeSquareRarityCalibration.json)

## Existing populations and their denominators

| Source | Units and coverage | What can be measured |
| --- | --- | --- |
| Saved positive seeds | 6,355 literal gap pairs, each supplied by two three-cube starts. Lean proves every saved pair has exactly two positive integral starts at any height. | Third-start rate `0/6,355` for this file. The certificate includes the exact decoding and the factorization-based completion. It leaves discovery completeness and rational starts open. [Saved file and scope](saved_seed_completion.md) |
| Signed sumsets | 1,704,812 two-row seeds with six nonzero integral roots of magnitude at most 12,000. Of these, 1,492,164 are reflected and 212,648 are not. Exact divisor completion allows unbounded signed heights. The separate positive-pair run uses 6,831 pairs drawn from two files. | Third-row rate `0/1,704,812`, with `0/212,648` on the non-reflected part. The reported blind exposure is about 1.20 for the signed population and 0.0022 for the 6,831 positive pairs. These are row-level tests. The census is computational. [Signed stress test](literature_sumsets.md#stress-test) |
| Fixed crossings | 898,947 crossings with all four core roots at most 100,000, 238,300 of them primitive. Both integral difference equations are completed without a height bound on the four arm roots. The larger disjoint core-height block completed 16,100,858 crossings after skips for prior coverage. | In round 11, 5,888/898,947 crossings have at least one recorded two-arm closure, from 7,982 eight-root records. The larger block reported 83,676 eight-root records. A crossing can supply several records, and a marked table can recur at other scales or placements. The full census and divisor replays have computational coverage. The kernel checks specific fibres and bulk validity of the supplied 3,465 new primitive forms. [Rounds 11–13](witness_search.md#17-fixed-common-sums-in-the-original-square-integral-crossing-completions-round-11) · [Certificate](../lean/WitnessFixedSumFactor.lean) |
| Euler rectangles | The recorded rational examples mark both arms over the parametric rectangle. On fixed `p²+3q²=μ` fibres the four rectangle roots become linear in `(p,q)`, and marked elliptic sections give structured extensions. | The saved eight-root records and the certified 1729-rectangle examples supply positive controls for joint closure. Their parameter bounds, sign conditions and selected sections define their coverage. [Euler parametrization and ellipse fibres](witness_search.md#7-parametric-families-in-eulers-plane) · [Explicit examples](../lean/WitnessSearch.lean) |

The certified cube-class catalogue covers 1,129 supplied marks, including inputs from 68
controls. Its completeness covers regrouping the saved marks by cube class and the listed
chord operations. The 43 reverse-hole strips are derived distinct shapes on ten
selected curves. The old replay reports 104 moved-hole eight-root outputs from 147 eligible
positive marked-pair records. Retention uses a prescribed placement and distinctness filter. The denominator is
a selected rational construction, where each new pair already supplies two cube roots.
[Certified mark coverage](../lean/WitnessCubeClassJoinCertified.lean) · [Reverse-hole scope](../lean/WitnessReverseHoleCertified.lean) · [Saved counts](../evidence/WitnessReverseHole.scan.jsonl)

The seven-root diagonal charts retain the union of two cube rectangles and prescribe two
other cube values. The recorded Pell controls establish unbounded width in these charts,
with no sampling denominator for an eighth-root closure. Deleting a tested arm from a saved
eight-root form also gives a seven-root example whose return closure was selected in advance.
There is no unselected seven-root exposure in those controls. The paired census below
supplies a seven-root exposure on its own mask. [Seven-root charts and controls](WholeSquareSecantElimination.md)

The certified axial archive contains 21,590 triples of saved pairs with a common gap.
Of those, 14,888 satisfy its marked secant relation. This measures a six-root configuration
with one shared gap in the set of checked records. Its secant rate describes why a structured
family may be enriched before either tested arm is considered. [Predicates](../lean/WholeSquareAxialSecantArchiveCheck.lean) · [Certified counts](../lean/WholeSquareAxialSecantArchiveAudit.lean)

The six-root seed files impose a complete two-strip shape. The paired census below instead
starts with a rectangle and one marked root on each arm. The two masks are different. The
eight-root example lists select on both closures, so they cannot estimate either marginal or
the correlation in a six-root exposure. Historical tests of other cells in the linked sources
are outside this experiment.

The eight-root fixed-sum archive contains 4,315 distinct primitive marked-hole forms under
the eight hole-fixing symmetries, on 4,098 recorded cores. Its primitive integer heights
span 619 through 3,147,984,580. Four entries have height at most 700, and exactly two also
have their recorded core at most 180. The Euler sample contains 60 distinct primitive
marked-hole forms after clearing denominators, with integer heights 1,258–30,366,862. These
are counts within the respective saved samples. [Archive audit](../evidence/WholeSquareRarityCalibration.archive.json)

Euler's equal-sums parametrization and the Euler-brick analogy are distinct sources. The public
Euler-brick question allows signs and gives a signed control, while its mentioned nontrivial
match has no published entries to count. The existing certificate verifies the printed signed
arithmetic. [MathOverflow source](https://mathoverflow.net/q/507282) · [Lean source check](../lean/EulerBrickSourceCheck.lean)

## Population and shape

Work in additive-grid coordinates and put `A=a³`, `B=b³`, `D=d³`, `E=e³`. A core is
`0 < a < b < d < e ≤ 180` with `A+E=B+D`. For `C=x³`, `G=y³`, use the scaffold

```text
A  B  C
D  E  T        T = C + (D−A)     test A on T
G  U  ·        U = G + (B−A)     test B on U
```

Here the test names A and B label the larger-gap and smaller-gap arms, respectively. All eight
shown values must be positive and distinct. They are capped by `700³`, including the two
candidate values irrespective of their cube status. The pre-test height `Z` is the least integer
with all eight values `≤Z³`. For the complete case it is the largest of the eight roots. Use
`0<Z≤100`, `100<Z≤250`, `250<Z≤500` and `500<Z≤700`. The core cap keeps the enumeration small
and includes the documented Boyer crossing. This choice makes the Boyer fibre a control
and the resulting bands descriptive.

With the hole and marks fixed, sorting the two core rows and columns and putting the smaller
first gap horizontally gives one canonical placement under their swaps and transpose. The
extra marks can fall on either side of, or between, the core levels. Transpose moves the test
labels together with the gaps. The counting unit is a marked scaffold, retaining scales and
distinct decompositions if the marked hole changes. The primitive column filters by the gcd
of the six input roots. A shared factor `g` of those roots gives `g³ | T` and `g³ | U`, so any successful cube
roots retain `g`. Gcd one is
preserved as well. There are 118 cores, including 58 primitive cores.

## Paired observations

Counts in `00,01,10,11` order show failures and successes of A and B. Each line uses one
denominator for both individual tests and their intersection.

| `Z` band | `N` | `00, 01, 10, 11` | A | B | A and B |
| --- | ---: | --- | ---: | ---: | ---: |
| `(0,100]` | 343,177 | 342,641 · 350 · 186 · 0 | 186/N | 350/N | 0/N |
| `(100,250]` | 6,389,356 | 6,382,108 · 3,818 · 3,430 · 0 | 3,430/N | 3,818/N | 0/N |
| `(250,500]` | 21,997,561 | 21,984,689 · 4,662 · 8,210 · 0 | 8,210/N | 4,662/N | 0/N |
| `(500,700]` | 28,118,867 | 28,106,282 · 4,315 · 8,268 · 2 | 8,270/N | 4,317/N | 2/N |

| Primitive `Z` band | `N` | `00, 01, 10, 11` | A | B | A and B |
| --- | ---: | --- | ---: | ---: | ---: |
| `(0,100]` | 318,598 | 318,181 · 274 · 143 · 0 | 143/N | 274/N | 0/N |
| `(100,250]` | 5,810,972 | 5,804,836 · 3,208 · 2,928 · 0 | 2,928/N | 3,208/N | 0/N |
| `(250,500]` | 19,961,283 | 19,951,005 · 3,874 · 6,404 · 0 | 6,404/N | 3,874/N | 0/N |
| `(500,700]` | 25,496,658 | 25,486,119 · 3,697 · 6,840 · 2 | 6,842/N | 3,699/N | 2/N |

In total, the box has 56,815,720 scaffolds with six cubes, 33,239 with seven and two
with eight. For the primitive restriction these are 51,560,141, 27,368 and two. The cube
counts refer to the displayed mask.

Both joint closures have `(a,b,d,e)=(72,115,165,178)` and reduced gap ratio
`(B−A):(D−A)=1147627:4118877`. The arm roots `(x,∛T,y,∛U)` are
`(51,162,618,619)` at `Z=619` and `(675,678,618,619)` at `Z=678`. In sorted row and
column order the hole has zero-based indices `(2,0)` and `(2,2)`. The common vertical
pair and the two horizontal choices describe one clustered success, with the second choice
the integral secant relative of Boyer's example. [Boyer and the secant construction](README.md#elliptic-constructions-from-the-eight-cube-example)

## Conditional tests

For each band and primitive crossing orbit, preserve the paired indicators on its eligible
scaffolds. Compare `n11/N`, `n11/(n10+n11)` and `n11/(n01+n11)` with the marginal rates and
`(n10+n11)(n01+n11)/N` expected joint counts at the empirical margins. Put reflections,
transposes, rescalings and repeated arms from one orbit together in any calibration or
validation split. For a prospective test, fix height and gap-ratio strata and family flags
using the core and information available below the test band. Count the two single closures
and their intersection on the same held-out scaffolds. Leave the Boyer orbit entirely out of
any fit used to predict its class.

In the top band the conditional rates are `2/8,270` for B given A and `2/4,317` for A given B.
The pooled independence expectation for that band is 1.270 joints, with a binary correlation
(φ) of +0.000122. Across all bands the pooled expectation is 4.647 and φ is −0.000163.
Stratifying the top band by exact core gives 2.581 expected joints, all from the Boyer core. The first three bands each give zero expected
joints after conditioning on core and band because no stratum has both observed marginals
positive there. The empirical stratified calculation uses the observed margins and describes
the concentration. One joint-success core cannot identify a transferable dependence
coefficient or give independent-pair confidence intervals. The unpaired historical files
cannot supply the joint table.

The blind model weights candidate value `m` by `1/(3m^(2/3))` and multiplies the two weights
on a scaffold. As a sensitivity check, give weight zero when a value fails a cube-residue
test modulo 7, 9 or 13, and divide the remaining weights by the product of those moduli's
uniform cube-residue densities. The moduli are coprime. This gives a local baseline on the
same trials. Summing the weights accounts for the values and exact number of exposures.

| `Z` band | Blind A · B · A∩B | Residue-adjusted A · B · A∩B |
| --- | --- | --- |
| `(0,100]` | 35.49 · 58.42 · 0.008753 | 205.17 · 523.33 · 0.326633 |
| `(100,250]` | 139.15 · 230.94 · 0.003905 | 943.33 · 2,061.03 · 0.202326 |
| `(250,500]` | 220.84 · 347.24 · 0.001363 | 1,488.28 · 3,100.88 · 0.071155 |
| `(500,700]` | 175.99 · 274.71 · 0.000404 | 1,185.59 · 2,454.33 · 0.021235 |

The blind model misses the marginal counts and the reversal in which arm closes more often.
The congruence adjustment captures part of the excess and still gives only about 0.021 joints
in the band with two observed joints. Both gaps in that core have extra cubic representations.
In a fixed core, eligibility before collision removal factors into the two lists of marks.
Use gap-specific representation rates for the marginals, and form their join with the actual
four collision tests for the joint rate. High-multiplicity taxicab cores, Euler's elliptic
families and signed reflected seeds have distinct exposure mechanisms. The enriched archives
are controls for those mechanisms. The pilot leaves rational points, roots above 700, cores
above 180, other masks and negative roots outside its coverage.

## Exact arithmetic and reproduction

The Lean scope starts from all increasing bounded root pairs and routes equal cube sums into
the same bucket. It checks equality before forming a core. `core_scope` proves the converse,
`core_no_duplicates` fixes the counting unit, and `cube_in_exact` characterizes each cube test.
`pair_scope` identifies the eligible mark pairs. For each left mark the right list loses only
the roots at four candidate collision values, and `pair_count_exact` equates this count with
the explicit population list. `cumulative_exact` and `band_exact` connect the totals to that
scope. Each band subtracts the nested count at the previous cap.

The numerical certificates cover the two arm gaps and their difference at each core.
For a positive cube difference `d`, a possible root step `a` divides `d` and satisfies `a³≤d`.
The checker brackets the unique nonnegative solution of `3x²+3ax+a²=d/a` at each divisor.
It verifies every listed hit by its exact cube equation. `certified_difference` makes these
lists exhaustive. `sparse_count_exact` transports the resulting arm and collision tests
back to `pairCount`. The 24 blocks cover the exact roster of 118 cores and all four caps.
`tally_exact` ties the checked block totals to the cumulative population. All four numerical
profiles and the structural theorems use only standard axioms.
[Lean entry point](../lean/WholeSquareRarityCalibration.lean) · [Scope and sparse proof](../lean/WholeSquareRarityCalibrationSupport.lean) · [Numeric certificates](../lean/WholeSquareRarityCalibrationCertificates.lean) · [Pinned `#print axioms` and source SHA-256](../evidence/WholeSquareRarityCalibration.kernel.log)

The check ran on Lean 4.33.1 (commit `819816b2e0a3`) against formal-conjectures
`9097e2f90e66`. The cohorts, census output, and archive output retain their frozen values.
The floating-point exposure sums are reproducible model calculations.

Reproduce through the shared verification machine `bin/slot` with the parent control healthy.
From the task directory, run `python3 -I WholeSquareRarityCalibration.py` for the
census and `python3 -I WholeSquareRarityCalibration.archive.py <archive-directory>`
for the existing records. Generate the checked block source with
`python3 -I WholeSquareRarityCalibration.certificates.py WholeSquareRarityCalibration.py WholeSquareRarityCalibration.json`,
which asserts agreement with the frozen cumulative totals. Use the pinned formal-conjectures
environment and existing `WitnessFixedSum.olean`. Compile `WholeSquareRarityCalibrationSupport`
and `WholeSquareRarityCalibrationCertificates` in order, then check `WholeSquareRarityCalibration`.
The archive replay reads the marked roots and stored counts. The census computes two candidate
values per scaffold.
