# R79 synchronized column translations and outer-gap root lattices

The three small catalogue bands give four new bands after synchronized
column translation. For each new band, the three selected root lattices
contain exactly the two marked outer pairs. A third distinct row in
these lattices is therefore excluded.

## Move the band

Use the verified row pairs
`(32,135,183)/(129,166,202)`,
`(74,291,555)/(333,394,592)`, and
`(176,699,1227)/(765,922,1318)`.
If the first and second rows have the same two gaps, the differences
between their cubed entries are constant. Call this difference $D$.
The three column pairs $(u,v)$ mark the same Mordell curve
$Y^2=X^3-432D^2$ via
$X=12D/(v-u)$ and $Y=-36D(u+v)/(v-u)$.

For each of the three unordered pairs of marks, take both signs of their
difference $T$. Add that same $T$ to all three marked points. For every
affine output take its ordinate to be $-|Y|$ and decode to a positive
column when possible. Keep the bands with six distinct positive roots
and sort their columns by the lower root. These are eighteen labelled
moves. The verified rational outputs have the original vertical gap
and horizontal gap ratios different from all three source ratios.

The preliminary division probe on the three original vertical curves
returned only the first marked column in the nonzero groups of
coefficient residues modulo 2 and 3. The selected move uses the
difference between two column marks. One of the translated marks
lands on an existing column, while the new band has a different
horizontal gap ratio.

R52 and R54 used fixed catalogue bands and searched their plane or
genus-two quotients. R69–R71 generated columns or rows from moving
rectangles and the last cube came from an old or independently moved
start. R75 built two independent starts and appended a column.
Here every column uses the same translation, and the third-row
construction is an integer divisor enumeration. R37 used a
denominator enumeration on one fixed pair of previously saved shifts.
[Catalogue bands](WitnessProjectiveShift.md) · [R37](WitnessTwoShiftBand.md) · [R69](WitnessDiagonalGapMWLast.md) · [R75](WitnessMovingBandCollisions.md)

## Third row at the outer gap

For each retained band let $L$ be the lcm of its six reduced root
denominators. Use the lattices $(eL)^{-1}\mathbb Z$ for $e=1,2,3$ on
both outer roots of the third row. Clearing this denominator gives
the possible positive integer pairs $a<b$ with $b^3-a^3=e^3N$,
where $N$ is the outer cube gap of the band after multiplying
its six roots by $L$. There is no numerator cutoff.

For every factor step $d=b-a$ one has
$0<d^3<e^3N$ and $d\mid e^3N$. The integer square test for
$12(e^3N/d)-3d^2$ recovers every eligible $a$ from its positive
square root $s$ by $a=(s-3d)/6$. The factorization certificate
proves every prime in the roster with Lucas–Pratt residues.
Lean checks the full divisor list for each of the twelve band
and lattice choices. It always recovers exactly the two marked
outer pairs, so every putative third start repeats a known root.

The exact scan also implements full witness validation for every
eligible new pair. It computes the forced middle value, checks it for
cubeness, checks nine different positive roots, applies the Latin
permutation and checks all six sums. In the twelve certified lattices
the repeated outer root excludes all pairs before this final test.
The Lean scope specifies both outer roots in the chosen lattice.
[Exact scan](../evidence/WitnessSynchronizedBandShift.scan.jsonl) · [Lean coverage](../lean/WitnessSynchronizedBandShift.lean)

## Reproduce

From the shared compute directory in the original environment.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessSynchronizedBandShift.py'
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessSynchronizedBandShift.py /path/to/WitnessSynchronizedBandShift.scan.jsonl'
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessSynchronizedBandShift
~~~

[Pins, SHA-256 and axiom audit](../evidence/WitnessSynchronizedBandShift.kernel.log)
