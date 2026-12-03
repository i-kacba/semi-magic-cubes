# R86 two sum-preserving switches at the hole

The 48 R84 seeds give 96 charts and 13,824 labelled pairs of
proposed moves. Only 60 pairs make both switched side cells cubes
with nonzero shifts.
For every one, the shifts cancel at the hole. The eight-root
support and its original ninth noncube are recovered.
[Exact scan and control](../evidence/WitnessPairedSwitches.scan.jsonl)

## The two parameters

Write an R84 seed in additive order with root rows
$(a,b,c),(d,e,f),(g,h,\_)$ and original hole value $N$.
Choose either this order or its transpose. The first two roots
of each row give three points on the same first-gap curve.
For the first move use the marks $(a,b),(g,h)$, and for the
second use $(d,e),(g,h)$. On each, take all twelve signed mixed
words with $ij\ne0$ and $|i|+|j|\le3$. If the new first roots
are $u,v$, respectively set

$$
\delta=a^3-u^3,\qquad \epsilon=d^3-v^3.
$$

The resulting table of values is

$$
\begin{pmatrix}
a^3-\delta & b^3-\delta & c^3+\epsilon\\
d^3-\epsilon & e^3-\epsilon & f^3+\delta\\
g^3 & h^3 & N+\delta+\epsilon
\end{pmatrix}.
$$

After the semi-magic permutation these are two signed rectangle
switches which meet only at the hole. Each switch preserves
every row and column sum, with both unchanged roots on the
third marked pair. The two opposite values $f^3+\delta$ and
$c^3+\epsilon$ can therefore be tested separately before forming
the product of the move lists.

R50 moved two arms of a fixed four-cube rectangle, and R70 chose
a new third column after moving two starts. R85 fixed crossed
arms and supplied a donor pair on a second gap. Here the two
switches change both pairs and the two opposite cells at the
original common sum, with their only shared change occurring
at the hole.
[R50](WitnessDoubleArm.md) · [R70](WitnessTwoMovingRows.md) · [R85](WitnessFourArmJoin.md)

## Complete finite test

For each chart test every one of the twelve labels on each side.
Of 2,304 individual labels, 1,800 fail positivity or the nonzero
shift condition, and 348 fail a cube residue test on the numerator
or denominator of the opposite value. The other 156 have an exact
rational root for their side value. Pair the successful labels
within each chart, test all nine values for positivity and
distinctness, and check all six sums and the exact ninth cube.
All 60 pairs return the original eight-root support.

The control from the transposed chart of a record-31 R84 trial
has words $(1,-1)$ and $(1,1)$, giving
$\delta=-317386944$, $\epsilon=317386944$. Both opposite values
are cubes, and the hole is unchanged.

Lean uses the R84 generator directly. It verifies all source
counts, proves that a rational side cube cannot fail its residue
filter, and checks that every pair of surviving labels has
$\delta+\epsilon=0$. The exclusion then applies the R84 theorem
for the original ninth value. The exact scan also checks
support equality for every surviving pair.
[Lean proof](../lean/WitnessPairedSwitches.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessPairedSwitches.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r75`,
`r79` and `r76` set to the absolute paths of the input checkpoints.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessPairedSwitches.py "$1" "$2" "$3"' sh "$r75" "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessPairedSwitches
~~~
