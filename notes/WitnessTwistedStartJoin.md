# R78 joining third starts on a common cube class

The four R76 bands supply thirteen distinct positive starts in the
selected projective generator. The join has thirteen singleton
classes. Eleven of the starts are new relative to the R77
common-class outputs. No three-row witness occurs in this scope.

## Common scale

For one positive quotient point write its three cube values before
scaling as $(t,t+H,t+K)$. The projective point
$(1,r,s)$ records $r^3=(t+H)/t$ and $s^3=(t+K)/t$.
Its two gaps are $d=r^3-1=H/t$ and $e=s^3-1=K/t$.
The ratio $e/d=K/H$ fixes the shape.

To put rows from several source bands on the gaps of an anchor
band, first multiply the values of row $i$ by $H_0/H_i$.
The same factor aligns its second gap exactly when
$K_i/H_i=K_0/H_0$. A single further positive rational
value multiplier makes all the aligned rows cubical precisely when
the quotients
$(t_i/H_i)/(t_0/H_0)$ are rational cubes. Necessity follows by
taking the quotient of the resulting first cubes. For sufficiency
choose the common value multiplier $1/t_0$. The normalized first
value of every other row is then exactly its quotient above,
and its two internal ratios already have rational cube roots.

Equivalently, on the root triples $(1,r_i,s_i)$, test the exact
shape and the cube class of $d_i$. The required rational root
scale is $(d_0/d_i)^{1/3}$. Thus the join also allows source bands with
first gaps in different classes. On one fixed band the criterion
reduces to equality of the classes of the starts $t_i$.
[Lean scale criteria](../lean/WitnessTwistedStartJoin.lean)

## Generator and overlap

The projective direction curve for each band is
$(K-H)X^3-KY^3+HZ^3=0$. Its marks are the two known row
directions $P,Q$ and $O=[1:1:1]$, above the point at infinity
of the product quotient. Let $A*B$ be the third point of the
line through $A,B$, using the tangent for a repeated mark.
Use affine representatives with first coordinate 1 whenever possible.
First take $U=(P*P)*Q$ and $V=(Q*Q)*P$. For every
$A\in\{P,Q,U,V\}$ take $(A*A)*O$ and $(O*O)*A$. Also take
$O*(P*Q)$. In the elliptic law based at $O$ these are
$2P-Q,2Q-P$, the two reflections $2A-O,2O-A$, and $P+Q$.
Keep positive ordered directions and exclude the two original rows.
This leaves all three witness rows free to change.

The exact replay collapses R77's six common-class labels to the two
starts $U,V$ on the first band. R75 used the exact shape and cube
class join on generated physical rows, as did the earlier bounded
row census. R43 allowed a common value multiplier at the crossing
of two axial profiles and found only two matches with trivial
shared class. R52 used the same projective quotient on five
different bands and tested scales against two fixed old rows.
Here the infinity mark and tangent reflections provide the new
input directions for the scale-free join.
[R77 input and scope](WitnessShiftMumford.md) · [R75](WitnessMovingBandCollisions.md) · [R43](WitnessCommonScaleJoin.md) · [R52](WitnessProjectiveShift.md)

## Result and numerical controls

All 44 labels have an output. The positive new directions number
5, 3, 2 and 3 on the four bands. Their four source shapes are pairwise
different. Within each shape the kernel checks all candidate
pairs, and `no_distinct_rows` quantifies over every positive rational
root scale on both rows. A match forces the same direction and scale.
The Python join would reconstruct each matching triple and test
nine distinct positive roots and six equal sums.

On the first band the gap quotient $d_U/d_V$ has reduced
numerator and denominator congruent to 2 and 4 modulo 13.
Their quotient is 7, outside the cube residues. The new
point $2Q-O$ also fails to join $U$: the gap quotient has
residue 5 modulo 7. These are obstructions after exact gap
alignment, even though each individual quotient point has
three values in one common class.

For a small calibration take the old equal-gap rows
$(32,135,183)$ and $(129,166,202)$. Record the first with
value multiplier 2 and the second with multiplier 5.
The source first-gap ratio is the noncube $2/5$.
After aligning gaps, the start quotient is $(129/32)^3$.
The two rows therefore pass the correct compatibility test.
[Exact scan and residues](../evidence/WitnessTwistedStartJoin.scan.jsonl) · [Kernel proofs](../lean/WitnessTwistedStartJoin.lean)

## Reproduce

From the shared compute directory in the original environment with the R76
checkpoint at the indicated path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessTwistedStartJoin.py "$1"' sh /path/to/WitnessShiftGenusTwoContacts.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessTwistedStartJoin
~~~

[Pins, SHA-256 and axiom audit](../evidence/WitnessTwistedStartJoin.kernel.log)
