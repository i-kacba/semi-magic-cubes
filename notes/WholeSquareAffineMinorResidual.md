# Width and the uncovered part of the affine mixed-minor factor

Let $m$ and $Z$ be the least and greatest roots of a sorted additive integer
cube grid, and put $W=Z-m$. Write $K$ for the mixed root minor, $\Delta$
for the product of the six axial cube gaps, $C$ for `capturedFactor`,
and $E=\Delta/C$.

## Height budget

Scale the root array by the positive integer $K$. Its mixed minor becomes
$K^3$. Apply the coefficient-one height estimate with common step $K$,
clearing factor $K^3$, and normalized width $W$. Cancelling the scale gives

$$
KZ^4<W^6,\qquad CZ^4<W^6,\qquad C<Z^2.
$$

The second inequality uses $C\mid K$. Combining it with $Z^{40}<\Delta^3$
gives

$$
Z^{52}<E^3W^{18},\qquad Z^{34}<E^3.
$$

These bounds apply at common step one and as $W/Z$ approaches one. A
uniform bound $E\le A Z^{11}$ would give the explicit cutoff $Z<A^3$.
More generally, any uniform power bound strictly below exponent $34/3$
would bound the height.

## Where the uncaptured exponents sit

The remainder uses exactly $v_p(\Delta)-v_p(C)$ at every prime.

- If $p$ divides any of the nine roots, the entire valuation of $\Delta$
  remains in $E$.
- For an inert prime at which all nine roots are units, the exponent in
  $E$ is zero.
- For a split prime at which all nine roots are units, the exponent in $E$
  is the sum of the cube-gap valuations of the conflicting parallel pairs.
  A pair is conflicting when the two root lines disagree modulo $p$ at
  any position.
- At three, when all roots are units, the exponent in $E$ is the number
  of colliding pairs on the two axes. It is at most six.

In particular, every full grid has a prime dividing $E$ that divides a
root or is split and has a positive conflict valuation. The unit
contribution at three, of size at most $729$, cannot supply the remainder
required by the height bound.

## Physical frames

Permuting the physical rows or columns permutes the corresponding
unordered pairs. By additivity, the cube gaps have the same values up to
sign whichever transverse line is used to measure them. Root-residue
agreement is a condition on the whole parallel pair. These observations
give the same exponent at every prime under every such permutation, and
the six-gap product has the same absolute value. At three, the ordinary
edge valuation on unit roots is the cube-gap valuation minus one, with
natural subtraction. Transposition exchanges the two axes.

Thus all nine complementary frames give the same $C$ and the same absolute
remainder. An affine change of the actual roots $g\mapsto ag+b$ with
$a\ne0$ preserves additive cubes only if $b=0$. A nonzero $b$ would make
the first and second mixed moment vectors proportional, contradicting
their established rank two. The argument concerns different coordinates
on the same physical grid and affine changes of its roots. A bound on
the size of the conflicting and nonunit prime powers remains necessary
for a uniform height cutoff by this route.

[Width and height](../lean/WholeSquareAffineMinorResidual.lean) ·
[Prime valuations](../lean/WholeSquareAffineMinorMissed.lean) ·
[Frame invariance](../lean/WholeSquareAffineMinorCaptureFrames.lean) ·
[Pinned kernel audit](../evidence/WholeSquareAffineMinorResidual.kernel.log)
