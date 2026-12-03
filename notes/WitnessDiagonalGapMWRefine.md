# Refining the R66 residue classes

Five good places exclude the complete marked subgroup on $h=85/101$.
On $h=9/11$, two further good places refine the full lattice. Two
additional tests then exclude all sixteen representatives of the
refined classes in the stated new box. Five representatives give
positive eight-root tables, with a positive rational ninth noncube.
[Exact scan, roots and sums](../evidence/WitnessDiagonalGapMWRefine.scan.jsonl)

## The 177 classes at \(h=85/101\)

Use the R66 generators $P,Q,T$ and work with
$nP+jQ+\epsilon T$. The R66 periods are $(43200,10800)$.
Center each coordinate residue in the half-open interval about zero.
The maximum absolute coefficient of this centered word is the
least possible within its residue class. The same holds for
each coordinate separately.

For $\epsilon=0$ the two least words are $(1107,-665,0)$ and
$(1107,775,0)$, both at height 1107. For $\epsilon=1$ the least
word is $(-118,1034,1)$ at height 1034. Each minimum is computed
over the complete respective reduction classes.

| Place | Orders of $P,Q$ | Survivors for $\epsilon=0,1$ |
| --- | --- | --- |
| 1759 | 450, 300 | 12, 9 |
| 1627 | 135, 135 | 4, 3 |
| 1447 | 40, 360 | 4, 0 |
| 1123 | 192, 144 | 2, 0 |
| 331 | 160, 160 | 0, 0 |

The first four order pairs divide the old coordinate periods.
The last doubles the period for $j$. Testing both lifts of the
two remaining classes eliminates the whole marked subgroup.
This exclusion applies before materializing any high rational
point. The scope is $\langle P,Q,T\rangle$ on this fiber.
A PARI `ellsaturation(E,[P,Q],23)` trial on the R66 integral
model returned the two original generators.
[Centering and completeness](../lean/WitnessDiagonalGapMWRefine.lean)
· [Periods, minima and subgroup exclusion](../lean/WitnessDiagonalGapMWRefineCertified.lean)
· [R66 initial states](WitnessDiagonalGapMWLattice.md)

## New small representatives at \(h=9/11\)

At 2281 the generator orders are $(128,6)$. Both divide the
old periods $(384,72)$. At 1951 the orders are $(6,144)$.
The second test doubles the period for $j$. The global
intersection retains 118 and 97 classes on the two torsion
labels modulo $(384,144)$.

Take the complete scope $9\le\max(|n|,|j|)\le36$, $|j|\ge3$.
Both coefficients have absolute value strictly below half of
their periods. Every compatible word in the box is consequently
the centered representative of its class. The two labels give
sixteen such words. Place 1459 leaves four of them. Place 1033
leaves zero. The resulting exclusion is for the stated box.
Sign reversal switches both coefficients and keeps the torsion
label, so the positive ordinate choice uses the same search scope.

All sixteen were evaluated in exact rational arithmetic. The
five positive eight-root cases are $(-35,29,1)$, $(-23,-31,0)$,
$(-3,-16,0)$, $(-3,20,0)$ and $(34,13,0)$. Their exact ninth
values all fail the rational cube test. In particular,
$-35P+29Q+T$ fails at 1459, while $-3P+20Q$ passes 1459 and
fails at 1033. Both pass the full R66 test and the two new
global places. The two controls exhibit different local failures
on the two torsion labels. Lean checks their eight positive
distinct roots, six equal sums, noncube ninth values and actual
reductions against the finite group computations.
[Complete finite scope](../lean/WitnessDiagonalGapMWRefineCertified.lean)
· [Two exact controls](../lean/WitnessDiagonalGapMWRefineControls.lean)

The general bridge to characteristic zero is the good-reduction
homomorphism in the monic Weierstrass model and the weighted R65
polynomial. The binary additions for the rational marks use the
same elliptic group law. These group-law facts are classical
inputs to the written argument. The finite masks, periods,
intersections and control checks are kernel certified.

## Reproduction in the original environment

Use the shared lease and slot from R66. The discovery pass
considers split primes below 12000 with local-period product
growth at most 12. The certificate uses the indicated places,
including the smaller-prime route on $h=85/101$.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessDiagonalGapMWRefine.py'
bin/slot /usr/bin/timeout -k 5s 210s bin/build-module WitnessDiagonalGapMWRefineControls
~~~

[Lean pin, SHA-256 and axiom audit](../evidence/WitnessDiagonalGapMWRefine.kernel.log)

