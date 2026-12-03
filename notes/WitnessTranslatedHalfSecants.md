# R88 translated half configurations and transverse secants

The 12 saved R84 frames give 1,728 labels. Nine translations
move all three pairs to different positive pairs. The transverse
secants give 27 positive eight-root trials and six equal sums
in each. Twenty-three have support absent from the saved R84
tables and the 4,315-row archive under common root rescaling.
Every forced ninth value is a rational noncube.
[Scope counts and exact control](../evidence/WitnessTranslatedHalfSecants.scan.jsonl)

## The signed secant and moving gap

On $y^3-x^3=D$, the point at infinity $(1:1:0)$ is the
identity and negation takes $(x,y)$ to $(-y,-x)$. The transform
$(x:y:t)\mapsto(12Dt:-36D(x+y):y-x)$ is projectively linear
for $D\ne0$ and gives $Y^2Z=X^3-432D^2Z^3$. Thus the third
intersection of a line through $P_i,P_j$ is the negative of
their elliptic sum $P_k$. Affine collinearity gives

$$
(y_j-y_i)(y_k+x_i)=(x_j-x_i)(x_k+y_i).
$$

Use the exact group law on the Weierstrass curve for the
sum, then decode. The scan verifies this identity for each
finite output. The Lean control checks the actual first
secant, the three translated pairs, and the final transverse
secant with their signs.

Take the R84 half triples $(P,Q,R)$ for which at least one
stored column word produced an admissible eight-root table.
The first two columns of all tables with the same frame label
agree. Denote the three original marks on the frame's gap by
$M_0,M_1,M_2$. Try each $T=M_i-M_j$, $i\ne j$, and each
$2(M_i-M_j)$. Use $P+T,Q+T,R+T$ in the new frame. The half
relation $2(R+T)=(P+T)+(Q+T)$ is preserved. Require six positive
distinct roots and exclude each translated pair equal to an
original pair of its R84 frame.

Take any two of the three translated rows $(a,b),(d,e)$.
The transverse gap $G=d^3-a^3=e^3-b^3$ is determined by the
first move. Use the marks $(a,d),(b,e)$ on that gap curve
with all four choices of their signs. Decode their sum as
$(u,v)$. For the remaining row $(x,y)$ the ninth value is
$u^3+x^3-a^3$. This fixes eight roots before the final test.
The two secants are coupled through $G$.

R84 held the half point fixed and constructed its third column.
R79 used synchronized translation to produce two full rows.
Here the whole half triple moves before a new transverse
secant is evaluated, with each translated row available to
define the second gap.
[R79](WitnessSynchronizedBandShift.md) · [R84](WitnessMovingHalfBands.md)

## Complete scope and control

There are 12 shift labels and 12 transverse labels per frame.
The scan records 113 nonpositive translations and 22 that
repeat a root or a pair from the frame. The nine remaining
translations give 108 transverse trials, of which 81 fail
positivity or distinctness. The exact test on the 27 eligible
values gives zero ninth roots.

In the first orientation of archive record 36, the control
uses the shift $M_2-M_0$. Two of its translated rows have
first pairs $(2354,2946)$ and $(3812,4080)$. The transverse
sum with the second mark negated yields
$(10703283/409,10711707/409)$. The forced ninth value
fails the cube test modulo 37.

Lean uses the exact R84 generator to identify the frames,
checks the label coverage and verifies positivity, distinctness
and all six sums for the control. Every eligible trial in the
finite scope has six equal sums and a rational ninth noncube.
The comparison against the archived supports is an exact
scan check.
[Lean certificate](../lean/WitnessTranslatedHalfSecants.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessTranslatedHalfSecants.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r75`,
`r79` and `r76` set to the absolute paths of the input checkpoints.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessTranslatedHalfSecants.py "$1" "$2" "$3"' sh "$r75" "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessTranslatedHalfSecants
~~~
