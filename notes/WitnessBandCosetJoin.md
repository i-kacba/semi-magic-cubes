# R82 a new coset on the left gap of an archived band

The second R76 band has a rational point $R$ with $2R=P+Q$ on its
left cube difference curve. The two marked rows give $P,Q$. Good
reduction at 23 proves $R\notin\langle P,Q\rangle$. The 25 words
$R+nP+jQ$ with $|n|+|j|\le3$ give seven positive, distinct nine-value
tables with six equal sums. Each requires a ninth value that fails the
exact rational cube test.
[Exact scan](../evidence/WitnessBandCosetJoin.scan.jsonl) · [Lean certificate](../lean/WitnessBandCosetJoin.lean)

## Division and the new coset

Use the three marked two-row bands from R52, the four R79 bands, and
the four R76 bands. On each of the 33 increasing gaps, take the
Mordell model $Y^2=X^3-432D^2$, where $D=b^3-a^3$.
For $d=2,3$ and $(i,j)\in\{0,\ldots,d-1\}^2\setminus\{(0,0)\}$,
factor the division equation for the affine target $iP+jQ$ over the
rationals. The script skips the identity target. It checks both
ordinates at every rational linear factor and multiplies the point
by $d$ to verify the target. It also checks the three additional
representations of the R52 gaps from R47.

The division scan finds one half, on the left gap of R76-1
(zero-based index). The three R47 marks have no distinguishing good
prime in the scan below 1000. R67's saturation check concerns the
marks of a different fixed-ratio curve. R80 and R81 use words in the
two given marks on R79 bands. This search uses a rational preimage on
an R76 band and checks its class by reduction.
[Discovery scan](../evidence/WitnessBandCosets.discovery.jsonl) · [R67](WitnessDiagonalGapMWRefine.md) · [R80](WitnessDriftMordellSearch.md) · [R81](WitnessAdjacentMordellJoin.md)

Clear the denominators of the four left gap roots for the exact join.
At 23 the reductions of $P,Q,R$ are $(5,12),(19,22),(8,5)$. The
kernel checks that $4\bar P=6\bar Q=0$ and that none of the 24 pairs
with coefficients $0\le i<4$ and $0\le j<6$ gives $\bar R$.
The reduction homomorphism therefore excludes every integer
combination of $P,Q$ as a representation of $R$.

## Exact completion and scope

Decode each affine word to $(a,b)$ with $b^3-a^3=D$. If $H$ is
the outer gap of the band, the other adjacent gap forces
$c^3=b^3+(H-D)=a^3+H$. This equality tests the second gap at any
rational root denominator. The two fixed rows and
$(a^3,b^3,a^3+H)$ give the six checked sums after the usual permutation.
The code tests nine positive, distinct values before checking the
last cube. For the word $(n,j)=(0,0)$, the left roots after rescaling are
$(4342482308862921490034664,5912671727410995033105138)$. The forced
value has denominator prime to 7 and residue 3.

Lean checks the marked equations, the exact half relation, and
nonmembership in the marked subgroup. It verifies the word
enumeration for every integer pair in the stated diamond, transports
each word calculation to the rational group, checks positivity,
distinctness and the six sums, and excludes completion for all
eligible words via the exact rational cube predicate. PARI supplies
the discovery data. The exclusion concerns one band and a finite
subset of its new coset.
[Arithmetic and reduction](../lean/WitnessBandCosetArithmetic.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessBandCosetJoin.kernel.log)

## Reproduce

Run in the original environment from the shared compute directory, with
`r79`, `r76` and `discovery` set to the absolute paths of the
two input checkpoints and the discovery stdout.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessBandCosets.py "$1" "$2"' sh "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessBandCosetJoin.py "$1" "$2" "$3"' sh "$r79" "$r76" "$discovery"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessBandCosetArithmetic WitnessBandCosetJoin
~~~
