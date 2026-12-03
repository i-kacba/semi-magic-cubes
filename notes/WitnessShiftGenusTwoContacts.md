# R76 third-row contacts on the two-gap curve

The 216 genus-two contacts give no rational residual point.
On the cyclic product quotient, sixteen tangent parabolas also
give no rational residual point. The search starts from four of
the rank-three R75 bands and seeks a third row on their exact
two-gap curves.

## Input bands

Read the saved R75 input manifest. In each orientation of the first
two sources, archive records 27 and 28, regenerate the band generator
only up to its first output passing the rank-three minor test.
This supplies four bands, each with two complete rows.
The R75 comparison of exact shape keys plays no role in the new
point generation. The four exact bands and the chart counts are
recorded in the scan.
[R75 checkpoint](../evidence/WitnessMovingBandCollisions.scan.jsonl) · [Selected bands and scan](../evidence/WitnessShiftGenusTwoContacts.scan.jsonl)

## Genus-two contacts

Choose any one of the three root coordinates as the denominator.
Write its cube as $t$, and let $\alpha,\beta$ be the signed shifts
to the other two cube values, taken in column order. If the
three roots are $(x,y,z)$ in this order, use

$$
u=yz/x,\qquad v=t-\alpha\beta/t,\qquad
v^2=(u^3-\alpha-\beta)^2-4\alpha\beta.
$$

The inverse has $t=(u^3-\alpha-\beta+v)/2$.
Retain only $u>0$ with $t,t+\alpha,t+\beta>0$.
Check the first two values for rational cubes. If their roots
are $x,y$, the third root is $ux/y$ by the quotient identity.
On a complete lift, reorder the columns and check for nine
distinct positive roots and six equal sums.
[Character formulas](WholeSquareGenusTenDemjanenko.md#character-decomposition)

The three marks on each quotient are the two known row images
and $(0,\beta-\alpha)$. For every unordered pair, use each sign
of the second ordinate and the contact orders $(2,2),(3,1),(1,3)$.
The first sign suffices because reversing both signs negates the
interpolating cubic and preserves its squared intersection equation.
The lift procedure uses both recovered ordinates. Each interpolation
has four linear conditions on its cubic. Subtract its square from
the sextic and divide by the quartic for the two contacts.
Every rational root of the residual quadratic or linear polynomial
is checked exactly. The scan found no rational root away from
the two contacts on any chart.

R52 used the elliptic projection that forgets the homogenizing
coordinate. R54's residual quadratic certificate applied to a
sextic in a moving diagonal family. Here that certificate is
applied to the three genus-two quotients of each fixed two-row lift,
with contact derivatives computed from its two exact rows.
[R52 projection](WitnessProjectiveShift.md) · [R54 residual certificate](../lean/WitnessNinthContacts.lean) · [Lean coverage](../lean/WitnessShiftGenusTwoContacts.lean)

## Parabolas on the cyclic product quotient

On the first two bands, use the outer shifts $0<H<K$ from their
first root. The cyclic product quotient is $v^3=t(t+H)(t+K)$.
The two known rows give the positive quotient marks.
For each known mark take the parabola tangent there and passing
through either the other known mark or one of $(0,0),(-H,0),(-K,0)$.
This gives sixteen parabolas. With $s$ measured from the tangency
and $d$ the difference to the second point, subtract the product
cubic from the cube of the parabola, then divide by $s^2(s-d)$.

Each residual cubic has a specified projective obstruction over a
finite field. Lean checks the contact and factorization identities
and excludes every rational residual root. The lift would test
$t$ and $t+H$ for rational cube roots and recover the third through
their product with $v$. R23 used affine lines for a product quotient
of a fixed common-sum crossing. This experiment uses tangent
parabolas and the exact shifts of the two-row bands.
[R23 construction](WitnessProductProjection.md) · [Obstruction primes](../evidence/WitnessShiftProductParabolas.scan.jsonl) · [Lean coverage](../lean/WitnessShiftProductParabolas.lean)

The exclusions cover all rational heights on the specified contact
curves away from the contact abscissae. Other rational points on the
fixed two-gap curves remain open.

## Reproduce

Run in the original environment from the shared compute directory.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessShiftGenusTwoContacts.py "$1"' sh /path/to/WitnessMovingBandCollisions.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessShiftProductParabolas.py "$1"' sh /path/to/WitnessShiftGenusTwoContacts.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessShiftGenusTwoContacts WitnessShiftProductParabolas
~~~

[Pins, hashes and axiom audit](../evidence/WitnessShiftGenusTwoContacts.kernel.log)
