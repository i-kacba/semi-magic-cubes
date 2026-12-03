# Moving the R56 weight with steps 49 and 7

Use the R56 chart based at $3P$ with retained ordinary steps 49 and
7, and retain the two signed secants of its saved eight-cell example.
At both stages reflect the second mark before taking the chord,
then reflect the residual point. The first stage supplies a new
pair with the common cube difference. The second stage acts
perpendicularly on the two retained pairs and supplies a third
column at those two rows. The last row forces
$W=r^3+c^3-x^3$, with $x$ the shared corner root and $r,c$ the
starts of the new arms.
[R56 source and signs](WitnessRelaxedSteps.md)

## A smaller conic chart

The root sums $A,B$ of the two retained pairs satisfy
$B^2-7A^2=5586$. Parametrize from the integral catalogue point
$(287,763)$. With slope $m/n$, put $L=7n^2-m^2$ and
$J=2(763m-2009n)$. The sums are $287+nJ/L$ and $763+mJ/L$.
Subtract and add the appropriate ordinary step and divide by two
to get the four roots. Thus all four have denominator $2L$ in
these homogeneous coordinates.

Let $s_{\rm sec}$ denote the slope between the R55 endpoint sums
in the $3P$ chart and $s_{\rm tan}$ its tangent slope at $3P$.
The R56 weight is defined by the slope
$s=s_{\rm sec}+t(s_{\rm tan}-s_{\rm sec})$. If the $3P$ sums are
$(a_3,b_3)$, then the slope from $3P$ to the point above is
\[
  \frac{(b_3+763)m+7(a_3-287)n}{(a_3-287)m+(b_3+763)n}.
\]
Solving for $m/n$ gives the recorded projective linear map
from the numerator and denominator of $t$. Lean checks the
conic, both original cube differences and the cleared slope
identity against the R55 endpoints.
[Chart and secants](../lean/WitnessMovingWeight.lean)
· [Map and coefficients](../lean/WitnessMovingWeightData.lean)
· [Identity certificates](../lean/WitnessMovingWeightCertified.lean)

## Cube-factor removal and finite scope

Each chord in homogeneous root coordinates has a degree-six
leading coefficient. If $D$ is the product of those two
coefficients and $2L$, all eight roots can be expressed with
denominator $D$. Clearing $D^3$ gives a homogeneous degree-42
numerator for $W$. Three quadratic factors occur with
multiplicity three. Remove their cubes and the cube part of the
integer content. The resulting identity is
\[
  W(t)=F(m,n)\left(\frac{G(m,n)}{D(m,n)}\right)^3
\]
with $\deg F=24$ and $\deg G=6$. The kernel verifies this
polynomial identity. For $D\ne0$ and $W>0$, any rational ninth
root therefore requires the integer $F(m,n)$ to be a cube.
For a positive numerator and denominator of $t$, the two
negative coefficients in the second row of the parameter map
give $n\ne0$. Thus $L=7n^2-m^2\ne0$. Both signed chords
have the same direction in the cleared coordinates. Its two
components differ by $-84L$, so their cubes differ and both
leading coefficients are nonzero.

The search covers every reduced $t=a/b$ with
$0<a<b\le96$, except $1/2$ and $1/3$. The two weights used
from the opposite R56 endpoint have denominator greater than
96 in this chart. The degree-24 polynomial is tested at the
15 listed primes with invertible parameter map and squarefree
reduction of degree 24, as checked by the exact polynomial
calculations. Every one of the 2803 weights has a noncube
residue. The Lean proof uses complete residue masks and
exhausts the reduced denominator range. The exclusion holds
at every finite positive $W$ in this declared branch.
[Complete bounded exclusion](../lean/WitnessMovingWeightRange.lean)

The saved weight $43/69$ has eight different positive
rational roots and six equal sums. It passes the first
14 residue tests and fails at 199. The exact roots and
the forced ninth value are in the scan.
[Scan and example](../evidence/WitnessMovingWeight.scan.jsonl)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessMovingWeight.kernel.log)
