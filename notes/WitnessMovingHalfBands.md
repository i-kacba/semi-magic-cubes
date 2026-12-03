# R84 moving bands with a prescribed rational half

The two chosen archive records yield four first gaps. A symmetric
construction on each first-gap curve gives twelve positive triples of
root pairs. The moving third column gives 48 distinct pairs of gaps
with positive, distinct entries and six equal sums. Every forced ninth
value fails the exact rational cube test.
[Scan and smallest control](../evidence/WitnessMovingHalfBands.scan.jsonl) · [Lean enumeration](../lean/WitnessMovingHalfBands.lean)

## Prescribing the half before choosing the band

Use archive records 31 and 36 in both orientations. As in R74, the
two entries of the incomplete translated row pick a common first
gap $D$ and three marked pairs on $b^3-a^3=D$. On
$Y^2=X^3-432D^2$, designate one of the three marks as $R$ and call
the other two $U,V$ in their original order. Take the four offsets

$$
T=U-R,\quad V-R,\quad U-V,\quad 2(U-V).
$$

Set $P=R+T$ and $Q=R-T$. Then $2R=P+Q$ by the group law.
The first two offsets keep one old pair and reflect it about $R$.
The other two allow both pairs to move. Decode all three pairs,
retain six positive distinct roots, and require at least one of
the two proposed band rows to be new.

Order the pairs for $P,Q$ as $(a,b),(d,e)$ with $a<d$. The gap
$G=d^3-a^3=e^3-b^3$ defines the column curve. On it, use the
marks from $(a,d),(b,e)$ and all twelve signed words with
nonzero coefficients and $|i|+|j|\le3$. Decode an output as
$(c,f)$, which ensures $f^3-c^3=G$. The outer shift
$H=c^3-a^3=f^3-d^3$ makes the first two full rows. For the pair
$(u,v)$ from $R$, test the forced value $u^3+H$ exactly.

R74 varied the one-hole row at a fixed band. R75 chose the two
first pairs independently and used the third only in its global
join. Here the two full rows and the incomplete row are constrained
by the half relation before the outer shift is selected. The scan
checks each eligible output against the source shift and the saved
R52, R76 and R79 bands up to scale. It also checks that none of
the three gaps is in an R75 first-gap cube class. Every R75 band
contains a gap in its source first-gap class, so this rules out
duplication with that catalogue under column permutations and
common rational rescaling.
[R74](WitnessMovingGapSlopes.md) · [R75](WitnessMovingBandCollisions.md) · [R83](WitnessBandCosetCRT.md)

## Exact scope and control

There are 576 labels, with four charts, three centres, four offsets
and twelve column words. The positive half counts by chart are
$(2,3,4,3)$, and the eligible trial counts are $(5,13,17,13)$.
The kernel checks the label membership theorem, counts, six sums,
changed shift and the rational cube rejection for every eligible
label. The archive comparisons and the count of distinct gap pairs
are checks in the exact scan.

In the transposed chart of archive 31, the three marked pairs
for $P,Q,R$ in the control are

$$
(107,683),\qquad (803232/469,819804/469),\qquad (564,792).
$$

The column word $(1,-1)$ gives
$(256905940723/50151108,260066318515/50151108)$.
The forced value fails modulo 13. At the good prime 31, the
reductions of $P,Q,R$ are $(21,16),(22,0),(9,30)$.
The periods 6 and 2 give a complete reduction table for the
old subgroup, and it omits the reduction of $R$. Lean checks
this nonmembership and the exact equation $2R=P+Q$ on the
rational curve.
[Control relations](../lean/WitnessMovingHalfBandsControl.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessMovingHalfBands.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r75`,
`r79` and `r76` set to the absolute paths of the input checkpoints.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessMovingHalfBands.py "$1" "$2" "$3"' sh "$r75" "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessMovingHalfBands WitnessMovingHalfBandsControl
~~~
