# Moving sums with a fixed diagonal-gap ratio

The eight R63 parabolas reach the positive real window. Their
residual cubics have no rational roots. Here the starting
parameter guarantees a rational rectangle lift throughout the
construction. Use the two positive R59–R60 controls and the six
R61 seed rectangles as exact starting points.
[R63 exclusions](WitnessQuadraticDiagonal.md) · [R61 rectangles](WitnessDiagonalRatios.md)

## Rational lift on an elliptic curve

Normalize the diagonal sums to $1,\mu$, with $t=v-x$ and
$b=u-y$. Keep $h=b/t$ fixed and let $\mu$ vary. Set
\[
 U=1/(\mu-1),\qquad C=(1-h^2)U-h^2,\qquad V=3CUt.
\]
Then the rectangle equation becomes
\[
 V^2=3C(3U^2+3U+1).
\]
For $UC\ne0$ an affine rational point gives
$\mu=1+1/U$, $t=|V/(3CU)|$ and $b=ht$. Lean checks
$3t^2-3\mu b^2=\mu^3-1$ directly. The two reflected
secants of R61 can then be applied in rational arithmetic.
The normalized positive window is $0<t<1$, $\mu>1$ and
$0<k<3t^2$ for $k=\mu^3-1$.
[Rational lift and chord formula](../lean/WitnessFixedDiagonalGapRatio.lean)

## The 2-torsion translate

For $0<h<1$ the marked point is $T=(h^2/(1-h^2),0)$.
The cubic is nonsingular since its quadratic factor has
discriminant $-3$. Put $a=h^2/(1-h^2)$. The abscissa of
the translate of a regular curve point is
\[
 U'=a+\frac{a^2+a+1/3}{U-a}.
\]
Writing $C'=(1-h^2)U'-h^2$ gives
\[
 CC'=h^2+\frac{(1-h^2)^2}{3}<1.
\]
In the positive window $U>0$ and
$3Ct^2=3+3/U+1/U^2>3$. Since $0<t<1$, this forces
$C>1$. The positive window and its 2-torsion translate
are therefore disjoint throughout $0<h<1$.
[Certified disjointness](../lean/WitnessFixedDiagonalGapRatioTorsion.lean)

## Exact sampled orbit

For each of the eight values of $h$ take its marked point $P$,
the multiples $nP$ for $1\le n\le5$, and the translates $nP+T$.
The 80 operations yield regular affine curve points. Of those,
47 lie outside the positive window. The other 33 give eight
different positive roots and a positive forced ninth value
different from their cubes. This includes the eight starting
points.

The modular test acts on $(2k)^3W$, where $W$ is the forced
ninth value. A rational cube has a cubical reduced numerator
and denominator, so any failed residue on either integer
excludes a rational ninth cube. Every one of the 33 trials
fails at least one of the listed moduli. Lean checks the
complete recurrence and every local rejection needed in
this finite orbit.
[Finite roster and completeness](../lean/WitnessFixedDiagonalGapRatioCertified.lean)
· [Scan and first obstructions](../evidence/WitnessFixedDiagonalGapRatio.scan.jsonl)

## Local cubeness along a single fiber

The comparison tests whether the fixed $h$ determines local
cubeness of the ninth value. At $h=17/25$, the starting $P$
has $\mu=49/43$ and $3P+T$ has $\mu=6471325/6178279$.
Both give eight different positive roots and six equal
rational sums. Their ninth values are 61-adic units with
residues $58=(-4)^3\pmod{61}$ and $48$, respectively.
The residue 48 is a noncube. Thus moving the diagonal sums
at fixed $h$ can change local cubeness. The new control's
exact roots and common sum are in the scan.
[Control and six sums](../lean/WitnessFixedDiagonalGapRatioCertified.lean)

## Reproduction

Run in the original environment with the R61–R62 files under the shared slot.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessFixedDiagonalGapRatio.kernel.log)
