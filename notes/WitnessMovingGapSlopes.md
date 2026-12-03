# R74 moving projections of the two-gap curve

The eight fresh archive grids give sixteen charts and 704 labels.
Of the 210 eligible positive trials, 156 come from the three-mark
projection and 54 from the two-mark projection. The residual slope
equation has no rational zero in any of these trials.

## Keeping one gap exact

Use the next eight distinct primitive records after excluding every
array in the saved R73 manifest. These are archive records 19–26.
Take both orientations. In each, two complete rows are frozen and
the incomplete row supplies its two known roots. Use the smaller
column index of those two known roots as the common pivot.
The gap $H$ between the two known columns has three marked pairs.
The gap $K$ from the pivot to the hole column has two marked pairs.
The latter gap may be negative.
[R73 checkpoint](../evidence/WitnessOffAxisBandJoin.scan.jsonl) · [Archive](../evidence/witness_fixed_sum.eight_cube.jsonl)

For the first projection, take every signed word with all three
coefficients nonzero and total absolute value at most four on the
three marked points of $Y^3-X^3=H$. This gives 32 words.
For the second projection, move on $Z^3-X^3=K$ using every signed
two-mark word with both coefficients nonzero and total absolute value
at most three. This gives twelve words. The second projection moves
the hole to the other column. Both use the affine Mordell encoding of
the marked cube pairs.

These are new inputs relative to R73 and a three-mark word generator.
R48 used one anchored chord at each selected pair from its own
43-strip roster. R71 moved a column after generating two rows from a
taxicab rectangle. Here each complete band remains fixed and both
projections move independently on its two exact difference curves.
[R48 generator](WitnessReverseHole.md) · [R71 column construction](WitnessForcedHoleColumns.md)

## Residual slope

Write $(x_0,z_0)$ for the marked pair in the first retained row
on the curve of the still unfilled gap. A chosen moving point fixes
the common pivot $x$. To keep that gap, the last root must satisfy
$z^3=x^3+z_0^3-x_0^3$. For $x\ne x_0$, the line through
$(x_0,z_0)$ and $(x,z)$ has slope $m=(z-z_0)/(x-x_0)$ and the
equation for $m$ is

$$
(x-x_0)^2m^3+3z_0(x-x_0)m^2+3z_0^2m
  -(x^2+xx_0+x_0^2)=0.
$$

The affine change $z=z_0+m(x-x_0)$ is invertible. Thus exact
cubeness of the reduced numerator and denominator of the last value
tests for every rational zero of this polynomial. The search applies
this test to each eligible point from either projection, thereby
allowing arbitrary rational height on the opposite projection.
Poles and trials that cannot give nine positive distinct values
are discarded before the exact test. All 210 eligible trials give
six equal sums after inserting the forced value and permuting the
grid. None supplies the final cube. Only counts are retained.
[Exact scan and input manifest](../evidence/WitnessMovingGapSlopes.scan.jsonl)

Lean proves the slope identity and the equivalence of the two root
tests, checks that the eight inputs are outside the R73 list, and
verifies both chart and word generators. The theorem `exclusion`
quantifies over either word domain, all eight listed sources and
every chart produced from them. For every eligible output it gives
the six sums and rules out any rational slope root.
[Lean certificate](../lean/WitnessMovingGapSlopes.lean)

## Reproduce

Run in the original environment from the shared compute directory with the R73
scan accessible at the indicated path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessMovingGapSlopes.py "$1"' sh /path/to/WitnessOffAxisBandJoin.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessMovingGapSlopes
~~~

[Pins, hashes and axiom audit](../evidence/WitnessMovingGapSlopes.kernel.log)
