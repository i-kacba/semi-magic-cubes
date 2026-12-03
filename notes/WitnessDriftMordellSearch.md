# R80 signed Mordell sieve on the synchronized bands

Each of the four R79 bands has 2,113 words in the signed diamond
$|n|+|j|\le32$. The selected reductions leave only the identity and
the two marked rows on every band. Exact arithmetic finds no new
third row in this scope.

## Parametrize the two outer roots

Use the four exact bands from R79. Multiply each band by its own
recorded denominator $L$ to work with integral marked roots.
This is a fixed change of units. Both outer roots of a trial row
are arbitrary rationals in the new units. Write $H$ for the outer
cube gap and $M$ for the first gap, with $0<M<H$.
The two marked outer pairs $(a,b)$ lie on $b^3-a^3=H$.
Their Mordell coordinates are
$X=12H/(b-a)$ and $Y=-36H(a+b)/(b-a)$ on
$Y^2=X^3-432H^2$. The group point $[n]P+[j]Q$ gives the
candidate outer roots
$u=(-Y-36H)/(6X)$ and $v=(36H-Y)/(6X)$.
Testing the middle requires the cube $u^3+M$.

R79 selected three denominator lattices. The signed group search
selects points by their coefficients on the same four bands.
R77 worked on genus-two Jacobians and on a cyclic product quotient.
This calculation uses the physical outer difference curve,
its two rational marks, and one remaining cube test.
[Input bands](WitnessSynchronizedBandShift.md) · [R77](WitnessShiftMumford.md)

## Local necessary condition

Multiplying the middle value by $(6X)^3$ gives
$(-Y-36H)^3+216MX^3$. At a good prime $p>3$ with $p\nmid H$,
a cube midpoint forces this numerator to be a cube at every
finite reduction. The computation retains reduction to infinity.
The certificate verifies the primes, the signed chord-and-tangent
tables, and the complete intersection over the finite coefficient
diamond. The good reduction homomorphism for this short
Weierstrass equation is supplied by the existing reduction proof.
[Finite table and coefficient coverage](../lean/WitnessDriftMordellSearch.lean) · [Reduction and cube necessity](../lean/WitnessDriftMordellBridge.lean)

Only $(n,j)=(0,0),(0,1),(1,0)$ survive for each band. The first
word is the point at infinity. The other two give the two
original starts and repeat roots. The certified range is all signed
words in the stated diamond, with their actual rational coordinates.
Larger words and points outside the marked subgroups remain open.

## Exact controls

A separate exact check of eight short words on each band gives six
positive trials with eight distinct cube roots and nine distinct
positive values. The code checks all six sums after the Latin
permutation and tests the forced middle value for being a rational
cube. On the first band the word $P-Q$ has a reduced denominator
greater than 3 in the integral units of R79, and its forced middle
value is congruent to 16 modulo 61, outside the cube residues. Lean verifies the denominator, positivity,
distinctness, six sums and exact noncube test for this control.
[Exact scan and control values](../evidence/WitnessDriftMordellSearch.scan.jsonl) · [Lean control](../lean/WitnessDriftMordellControl.lean)

## Reproduce

From the shared compute directory in the original environment, with the
R79 checkpoint at the indicated path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessDriftMordellSearch.py "$1"' sh /path/to/WitnessSynchronizedBandShift.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessDriftMordellSearch WitnessDriftMordellBridge WitnessDriftMordellControl
~~~

[Pins, SHA-256 and axiom audit](../evidence/WitnessDriftMordellSearch.kernel.log)
