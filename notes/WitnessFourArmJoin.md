# R85 four-arm joins and a donor on the second gap

The 48 R84 tables have 240 crosses with four known arms. Their
normalized keys are distinct and none matches a cross in the
4,315-record archive. A separate join on one arm gap gives 596
changed pivots, 215 of which give positive, distinct tables.
Each of these 215 tables has six rational cubes.
[Scan and recorded pivots](../evidence/WitnessFourArmJoin.scan.jsonl)

## Four shared arms

Place the crossing at the top left of an additive table. Let
$a,b$ be the two horizontal cube values and $c,d$ the two vertical
cube values. The four corners at a pivot value $v$ are

$$
a+c-v,\quad b+c-v,\quad a+d-v,\quad b+d-v.
$$

Read the four arm roots at each possible centre in both catalogues.
Sort the four roots and divide by the least root. This is the
exact key for a common positive rational scale on the unordered
arms. A matched key determines that scale from the least roots.
A compatible donor can then offer any of its other known roots
at the pivot or at any one of the four corners, which determines
the pivot. The centre can be the original hole, or the hole can be
at any of the four corners. This differs from R57's rectangle
join, which fixes the complete rectangle and exchanges full arms.
[R84 generator](WitnessMovingHalfBands.md) · [R57 assembly](../evidence/WitnessCrossAssembly.py)

## Donor on a single arm gap

Take the 192 R84 crosses with known pivots and test both directions
of each. One corner pair lies on the same cube difference curve
as the two chosen arms. These give two marked points on that curve.
Index every pair of known roots in the archive and R84 tables by
its cube-gap signature. At a signature match, take an exact cube
root of the gap ratio to obtain the common scale. This gives
2,630 scaled pair labels, of which 738 differ from the two
marked pairs in their query.

With horizontal root $u$, vertical roots $x,y$ and donor roots
$s,t$ satisfying $t^3-s^3=y^3-x^3$, put the donor in either of
the two corner columns. For the column through $u$, the
new pivot is $u^3+x^3-s^3$. The donor supplies two corner
cubes, and the original four arms supply the other four known
cubes. Check the pivot and both remaining corners with exact
rational arithmetic. The scan deduplicates pivots within each
directed arm query, then tests positivity, distinctness and the
six equal sums after the usual permutation.

The recorded control uses vertical arms $(708,2354)$, the known
corner pair $(2344,2946)$ and the donor $(5199,5351)$ from archive
record 36. The respective reductions on the second-gap curve
at 29 are $(22,9),(22,20),(7,10)$. The kernel checks that the
225 pairs of residues of the original marks omit the donor,
which therefore lies outside their rational subgroup. The donor
changes the pivot of the R84 source. The pivot and the other
two corners each fail cubeness.
[Control and subgroup exclusion](../lean/WitnessFourArmJoinControl.lean)

Lean proves the reconstruction, the forced pivot from any exact
donor pair and the six-sum identity. It replays every recorded
positive pivot, including its exact cube count and missing value.
The catalogue comparison and pivot enumeration are performed
by the exact scan, with the input and output hashes in the audit.
[Reconstruction](../lean/WitnessFourArmJoin.lean) · [Replay](../lean/WitnessFourArmJoinData.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessFourArmJoin.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r75`,
`r79` and `r76` set to the absolute paths of the input checkpoints.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessFourArmJoin.py "$1" "$2" "$3"' sh "$r75" "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessFourArmJoin WitnessFourArmJoinData WitnessFourArmJoinControl
~~~
