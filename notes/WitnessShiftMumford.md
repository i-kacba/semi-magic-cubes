# R77 third starts from Jacobian words and cyclic quotient chords

The even-sextic search finds only known row abscissae. The cyclic
quotient supplies 25 positive new-start trials, all with a failed
cube test. Neither search supplies a nine-cube square.

## Even-sextic search

Use the first R76 rank-three band, archive record 27 in orientation
0. For each of its three denominator choices, put
$A=\alpha+\beta$, $B=\alpha\beta$ and
$F(u)=(u^3-A)^2-4B$. The two known rows give the marked points
$P,Q$ on $y^2=F(u)$. These sextics are smooth because
$\alpha\beta(\alpha-\beta)\ne 0$.
[Input and quotient formulas](WitnessShiftGenusTwoContacts.md)

Let $D_P=P-\infty_+$ and $D_Q=Q-\infty_-$. Test every word
$mD_P+nD_Q$ with $m>0$, $n\ne0$ and $m+|n|\le3$. The starting
polynomial $U$ is the product of the linear factors for the
marked abscissae with the indicated multiplicities. Interpolate
$V$ through $P$ and through $Q$ or its conjugate, using
$F'(u)/(2y)$ at a repeated mark.

Write a state $(U,V,N)$ for the divisor class
$D-\deg(U)\infty_-+N(\infty_+-\infty_-)$, where $D$ is the
affine divisor cut out by $U=0$, $y=V$. For $n<0$, the divisor
of $u-u(Q)$ replaces $-D_Q$ by $\bar Q-\infty_+$. Thus
$N=-m$ for $n>0$ and $N=-m-|n|$ for $n<0$.

For a cubic $W\equiv V\pmod U$ with leading coefficient $\pm1$,
factor $F-W^2=cUU'$. The signed pole order $e_+$ of $y-W$ at
$\infty_+$ is $\deg(F-W^2)-3$ for leading coefficient $+1$ and
3 for leading coefficient $-1$. This follows by multiplying
$y-W$ and $y+W$ and using the cubic pole of the other factor
in the first case. Taking the residual divisor of $y-W$ and
conjugating it gives
$V'\equiv-W\pmod{U'}$ and
$N'=N+e_+-\deg(U')$. At degree 3 use $W=V+U$.
At lower degrees subtract the appropriate signed $u^3-A$
from $V$, reduce the difference modulo $U$, and add back the
signed polynomial. Continue until $\deg(U)\le2$ and
$-1\le N\le1-\deg(U)$.
The identity for $u-u_0$ also shows simultaneous negation
preserves the affine abscissae and reverses the ordinates,
with $N$ replaced by $-N-\deg(U)$.

All 18 reductions terminate at degree 2 within three steps.
Each of the three $D_P+D_Q$ outputs recovers the two marked
abscissae. The other fifteen quadratics have no rational root.
Both ordinates are tested at each rational abscissa. Six give
the known starts, four fail positivity, and two give positive
reflected starts that fail the exact cube test. A new complete
row with those six fixed cubes is therefore excluded throughout
this word range.
[Exact coefficients and counts](../evidence/WitnessShiftMumford.scan.jsonl) · [Lean replay](../lean/WitnessShiftMumford.lean)

Lean checks the initial divisibility, coefficient identities,
monicity, the reduction choices and updates, termination, the
rational root exclusions and both signed lifts. The interpretation
of the states in the Jacobian uses the divisor argument above.
The computation uses these six marked words per quotient and
does not determine the rank or exhaust the rational points of
any of the curves.

## Cyclic product quotient

Use all four R76 bands. Write the two positive gaps from the
first column as $0<H<K$. On $v^3=t(t+H)(t+K)$ take the two
marked products as $P,Q$. For each of the flexes
$(0,0),(-H,0),(-K,0)$, take each order of the marks and the
four words $P+Q,P-Q,2P+Q,2P-Q$ based at that flex.
For a line $v=mt+c$ through two known points with abscissae
$x,y$, the residual abscissa is
$(3m^2c-H-K)/(1-m^3)-x-y$. Use the tangent when the input
marks coincide. The second chord, from the chosen flex,
implements reflection. This generates new quotient points even
when the genus-two Jacobian words have no new rational support.
R76 used residuals of parabolas on these bands. R23 used affine
chords on two different fixed-sum crossings.
[Previous scopes](WitnessShiftGenusTwoContacts.md) · [R23](WitnessProductProjection.md)

All 96 labels yield an affine point. The four bands give
10, 3, 6 and 6 positive new-start labels. All fail full lifting.
The exact scan finds six labels in which $(t+H)/t$ and
$(t+K)/t$ are already rational cubes. A cube root of $t$ would
then give all three positive roots by scaling.

For a compact numerical control, on the first band take
$2P-Q$ with origin $(0,0)$ and the marks in input order.
This gives a positive new start with both ratios cubical.
Its reduced numerator and denominator are 11 and 3 modulo
43, respectively. Thus $t\equiv18\pmod{43}$, whereas 18
is outside the cube residues. This supplies three compatible
root ratios but no rational common scale.
[Exact point and ratios](../evidence/WitnessShiftProductWords.scan.jsonl) · [Lean coverage and residue](../lean/WitnessShiftProductWords.lean)

## Reproduce

From the shared compute directory in the original environment, with the
R76 checkpoint accessible at the indicated path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessShiftMumford.py "$1"' sh /path/to/WitnessShiftGenusTwoContacts.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessShiftProductWords.py "$1"' sh /path/to/WitnessShiftGenusTwoContacts.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessShiftMumford
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessShiftProductWords
~~~

[Pins, SHA-256 and axiom audit](../evidence/WitnessShiftMumford.kernel.log)
