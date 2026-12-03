# R87 adjacent secants of the transposition quotient

The 946 tested lines on eleven adjacent quotient fibres meet the
affine rational quotient only at its marked section point. That
point has a negative rectangle lift discriminant.
[Exact scan](../evidence/WitnessAdjacentQuotientSecants.scan.jsonl) · [Lean exclusion](../lean/WitnessAdjacentQuotientSecants.lean)

## Division on the old Jacobian

The archived search at $\mu=3/4$ exhausted the coefficient box
$[-12,12]^5$ on five marked generators. The quadratic-point pilot
used their images, inverses and pairwise contacts. Take the old
Jacobian $Y^2=X^3+30875270770694991653714997$ and test for rational
preimages under multiplication by $2$ or $3$ on new coefficient
classes. The targets have coefficients in $\{0,\ldots,n-1\}^5$ and
first nonzero coefficient one. This chooses a sign for each
nonzero direction when $n=3$. For $n=2$ there are 31 targets, and
for $n=3$ there are 121.

The good primes $5,7,11,19$ leave $15,3,1,0$ directions for
doubling. The primes $5,7,11,17,47$ leave $40,13,4,1,0$ for
tripling. The finite image of multiplication by $n$ gives each
test. Good reduction commutes with multiplication, including
points reducing to infinity. These are tests of the indicated
division targets on the Jacobian. Higher division and a
rank-independent sixth generator are outside this scope.
[Archive](../evidence/witness_search_quotient_lift.box12.jsonl) · [Quadratic pilot](WholeSquareLowDegreePoints.md) · [Division scan](../evidence/WitnessQuotientDivision.scan.jsonl) · [Lean preimage exclusion](../lean/WitnessQuotientDivision.lean)

## A fresh secant parameter

Use the branch form $M(a,b,e)$ for the corner construction.
Work in the frame $e=1$ and centre the quotient coordinate
at the rational section, writing

$$
a=\mu/2+x,\qquad b=\mu/2-x,\qquad
M(a,b,1)=z_0^3+c_1x+c_2x^2+c_3x^3.
$$

Here $z_0=-\mu(\mu^3-1)/2$. The centred identity is verified
as a polynomial in Lean. On the line $z=z_0+\ell x$, divide
the quotient equation by $x$ off the section. The remaining
equation has coefficients

$$
A=\ell^3-c_3,\qquad B=3z_0\ell^2-c_2,\qquad
C=3z_0^2\ell-c_1.
$$

For any rational residual point, $B^2-4AC=(2Ax+B)^2$.
A second square condition lifts a quotient point to a rectangle,
namely $r^2=3(\mu^3-1)+36\mu x^2$ in this frame.

Take every reduced $\mu=m/n$ with $9\le n\le20$ and
$7/10\le\mu\le4/5$. For each, use
$\ell=h c_1/(3z_0^2)$ at every reduced $h=i/j$ with
$|i|\le8$, $1\le j\le8$ and $h\ne1$. This searches explicitly
specified lines through the section in each quotient plane.
The archived Mordell–Weil search used coefficient boxes, and
the section sieve tested fixed multiples of the tangent point.
The tangent slope $h=1$ is omitted here. The archived
Jacobian search at $7/9$ timed out, so the secant computation
at that fibre has its own independent finite scope.

The 11 fibre labels and 86 slope labels give 489 negative
discriminants and 457 positive nonsquares. Each has $A\ne0$.
The control $\mu=7/9$, $h=1/2$ has a positive residual
discriminant, with an exact nonsquare certificate. On all the
tested lines the affine rational point must have $x=0$,
where $\mu<1$ excludes the rectangle lift.
[Label completeness and lift exclusion](../lean/WitnessAdjacentQuotientSecants.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessAdjacentQuotientSecants.kernel.log)

## Reproduce

Run in the original environment from the shared compute directory.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessQuotientDivision.py'
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessAdjacentQuotientSecants.py'
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessQuotientDivision WitnessAdjacentQuotientSecants
~~~
