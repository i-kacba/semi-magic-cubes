# R92 ordered short middle relations and column joins

The saved gap records below \(10^8\) give 26 ordered triples from
explicit halves. They give 15 strips up to common root scaling.
Their 30 oriented column profiles are distinct, which excludes
every two-strip join in this scope. The 312 transverse labels
yield 39 admissible eight-root trials and no rational ninth
root. Two separate archived rank-three frames yield two more
eight-root trials in the zero-secant chamber.
[Lean](../lean/WitnessShortMiddleJoin.lean)
· [Half constructions](../evidence/WitnessShortMiddleJoin.scan.jsonl)
· [Independent frames](../evidence/WitnessShortMiddleJoin.zero.jsonl)

## Ordered construction

For a saved gap \(D=y^3-x^3>0\), take two of its archived points
\(H,T\) in increasing order of their lower root. Require
\(y_H^3<2x_H^3\). On the same curve take
\[
 P_0=2H,\qquad P_1=T+H,\qquad P_2=T.
\]
Decode and keep exactly the strips with six distinct roots and
strictly ordered positive lower roots. All upper roots are
positive and have the same ordering because the three pairs
have gap \(D\). The placement of \(2H\) is essential. The
identity \(P_0+2P_2=2P_1\) uses the displayed order, and any such
identity recovers a genuine rational half \(H=P_1-P_2\).
For example, at \(D=757701\) the half is \((99,120)\), and
\[
 (P_0,P_1,P_2)=
 \big((944880/99937,9114237/99937),(36,93),(163,172)\big).
\]
Lean checks the ordered archive sublist coverage, every
generated relation and its transport to the elliptic group law.

R84 builds a symmetric triple about an archived midpoint and
R88 translates that midpoint triple. R87 divides points on a
fixed Jacobian before lifting. Here the least mark is the
double, and the final two marks differ by its half. The generator
excludes the four R84 first-gap cube classes and the R91
transverse class using exact rational cube ratios. It reads
all 125 saved gap records below \(10^8\) and uses each length-two
ordered sublist once at its archived scale. Duplicate oriented
strips are removed for the profile join.
[Analytic middle relation](WholeSquareAxialRelationTails.md)
· [R84](WitnessMovingHalfBands.md)
· [R88](WitnessTranslatedHalfSecants.md)
· [R91](WitnessSingleSecantCosets.md)

## Two- and one-gap completion

Use either column of a generated strip as the shared column.
Divide all six roots by the first root of that column. The
common scale is forced by the first entries, so the two
remaining entries of the normalized column are the exact
join key. Lean proves that equal keys in the enumerated set
give equal normalized strips. Such a join repeats the other
column. This gives a finite obstruction to two gaps of the
exceptional type at these archive inputs.

For each of the 26 generated strip labels, take the first
row with either later row. Their first two columns give
transverse marks \(A,B\). Try \(2A,2B,2A-B,2B-A,2A+B,A+2B\).
If the decoded pair is \((z,w)\), place it to the right of
the two known columns and force the remaining cube value to
\(z^3+x^3-a^3\), where \(a\) is the smallest root in the
first column and \(x\) is the root in that column at the hole row.
The certificate checks all 312 labels and proves noncubeness
for every physically eligible result. The gap identities
imply all six equal sums after the semimagic permutation.
All 39 eligible labels have support absent from the saved
4,315-row primitive archive. These label counts include
common rescalings. The determinant test also excludes
every signed unit secant on their real completions.

## Archive controls and zero-secant pivot

The exact archive replay checks both complete triples of each
of the 1,674 original-scale and 4,315 primitive eight-root
records, as well as all 21,590 triples in the 19,553 repeated-gap
records. It finds zero occurrences of the ordered relation.
Lean replays the direct triple test on the 125 input gaps of the
certified construction and checks both marked triples in the near
control. Among the 4,315 primitive records, record 3270 minimizes
the distance to the closer of the two consecutive cubes bracketing
the hole, divided by the difference of those cubes. Its fraction
is \(1466291008/20324788902091<1/10000\).
[Archive replay and near control](../evidence/WitnessShortMiddleJoin.archive.jsonl)

The separate pivot takes the two archived rank-three samples
with gaps in \([10^7,10^9)\), namely \(22910797\) and \(442245349\).
Lean checks their archived mod-two rank data. The same six
transverse words on either pair involving the first row give
24 labels. The two eligible trials are both on the first frame.
For the word \(2B-A\) using row indices 0 and 1, the new pair is
\((66479797/13578,66482461/13578)\). The ninth value is
\(346613044587748279120261/2503268376552\), a noncube. Lean
checks all six sums and rules out the 24 signed determinants
on the real completion by the affine hole-root test.
[Rank data and its interpretation](WholeSquareAxialSecantArchiveAudit.md)
· [Affine determinant test](../lean/WitnessSingleSecantCosetsGeometry.lean)

## Reproduction

Run at the pinned checkout in the original environment through the shared
slot with the recorded axial census in `jobs/axial-secant-archive-audit`.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessShortMiddleJoin.py 100000000 > ../jobs/WitnessShortMiddleJoin.scan.jsonl && python3 -B WitnessShortMiddleJoin.py archive > ../jobs/WitnessShortMiddleJoin.archive.jsonl && python3 -B WitnessShortMiddleJoin.py zero > ../jobs/WitnessShortMiddleJoin.zero.jsonl'
bin/slot /usr/bin/timeout -k 5s 240s bin/build-module WitnessShortMiddleJoin
~~~

[Pins, SHA-256 and Lean axiom audit](../evidence/WitnessShortMiddleJoin.kernel.log)
