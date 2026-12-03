# Exact affine and local credit in the mixed minor

Write $K$ for the mixed root minor and $\Delta$ for the product of the
three axial cube gaps in each direction. All integer grids here have additive
cubes. The common-step result assumes the root grid is primitive.

## A common step

If $D$ divides all nine ordinary root differences from one fixed root, then
$D^6\mid K$. The earlier fifth-degree jet proves $D^6\mid 3^{12}K$. At
every prime other than three the factor $3^{12}$ can be cancelled. When
$3\mid D$, primitivity makes all nine roots units at three.
`ThreeGapDeterminant.root_interpolation` interpolates the roots to arbitrary
finite precision on the ordinary first-row and first-column nodes.
Their two Vandermondes contribute all six ordinary edge valuations to $K$.
In particular, they contribute $6v_3(D)$.

## The exact depth of each compatible pair

At a prime $p>3$ where all nine roots are units, two rows are compatible
if they agree as ordinary roots modulo $p$ in each column. Define compatible
columns by transposition. For every compatible pair, use the exact
valuation of its axial difference. The valuation can be computed on either
the ordinary difference or the cube gap, since the quotient
$x^2+xy+y^2$ is a unit for congruent units and $p\ne3$. The sum $e_p$
over all compatible pairs on both axes satisfies $p^{e_p}\mid \gcd(\Delta,K)$,
even when some of the other pairs have conflicting cube-root branches.

For the proof, group the rows by their vectors of root residues and label
each block by its first index. For original cube nodes $A_i$, replace them
by $A_i-A_{\rho(i)}+\rho(i)$, where $\rho$ is the block label. The new
nodes have distinct residues between blocks and preserve the original
differences within each block. Apply the same construction to the columns.
On each rectangular block the original unit branches admit polynomial
interpolation to arbitrary precision. A translation in the row variable
undoes the change of nodes in the cube sum on that block. Polynomial
indicators for the two labels assemble these approximations. The
Vandermondes of the new nodes then supply both compatible-pair factors
simultaneously.

The residue table $(1,1,2;1,1,2;2,2,4)$ modulo seven has all cubes equal
to one. One parallel pair agrees on each axis, while both axes also have
a conflicting branch. This is a local example of a pattern in which
the two partial factors are available together.

## Combining the divisors

At all-unit inert primes use the entire valuation of $\Delta$. At three,
when all nine roots are units, use the valuation of the product of ordinary
axial differences. At the other all-unit primes use $e_p$ above. The
resulting prime-power product $C$ divides $\gcd(\Delta,K)$. For every
common step $D$ of a primitive grid, $D^6\mid C$. At a prime dividing
$D$, the ordinary differences already contribute six copies of its step
valuation. All pairs at that prime qualify for the prime-power product.
The contribution beyond the common step is $C/|D|^6$, and for $D=1$ the
whole factor $C$ is retained. The bounds leave open the missing
depth on incompatible pairs and at primes with a nonunit cell.

[Common steps](../lean/WholeSquareAffineMinorExact.lean) ·
[Compatible pairs](../lean/WholeSquareAffineMinorBlocks.lean) ·
[Combined divisor](../lean/WholeSquareAffineMinorFactors.lean) ·
[Pinned kernel audit](../evidence/WholeSquareAffineMinorExact.kernel.log)
