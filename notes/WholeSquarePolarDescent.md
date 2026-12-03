# Parallel polar classes and positive descent

For a line \((x,y,z)\), write \(P(x,y,z)=(x^2-yz,y^2-xz,z^2-xy)\)
and \(J=x^3+y^3+z^3-3xyz\). The polar cube gaps are the original
cube gaps multiplied by \(J\). In a grid with nonzero horizontal gaps,
scaling row \(i\) of the rowwise polar array by a nonzero \(r_i\) restores
all nine additive identities exactly when \(r_i^3J_i\) is independent
of \(i\). Thus a common class of the three \(J_i\) in
\(\mathbb Q^\times/\mathbb Q^{\times 3}\) is the condition for
rowwise signed gluing. The argument applies to columns by transposition.
[Gap identities and pairwise criterion](../lean/WholeSquareReverseRowConjugateControl.lean)

## Exact local failure on both axes

Over \(\mathbb Z_7\) give the nine cells additive cube values congruent
to 1, for example \(1+7(3i+j)\) for \(0\le i,j\le2\). Choose the
cube-root residues independently as

\[
 \begin{pmatrix}2&1&1\\1&4&1\\1&1&2\end{pmatrix}.
\]

Every entry is a simple root of \(X^3-1\) modulo 7. Hensel lifting gives
nine exact integral roots of the prescribed values, and the sample
values are pairwise distinct. On both axes the three \(J\) reduce to
\(4,5,4\). The ratio \(5/4=3\bmod 7\) is outside the cube subgroup.
A cube root in \(\mathbb Q_7\) of a unit quotient would itself be a
unit, so it would give a cube root modulo 7. This construction works
for every additive value array congruent to 1 in the nine cells,
hence on an open set of 7-adic parameters. [Lean](../lean/WholeSquarePolarDescentLocal.lean)

This also gives positive algebraic controls using the following
written CRT and Kummer argument. Choose distinct primes \(\ell_{ij}>56\)
and use the Chinese remainder theorem to choose \(a>0\) with
\(a\equiv1\bmod 7\) and
\(a+7(3i+j)\equiv\ell_{ij}\bmod\ell_{ij}^2\).
At \(\ell_{ij}\) the marked radicand has valuation 1 and every other
radicand has valuation 0. Over \(\mathbb Q(\zeta_3)\) these valuations
remain unchanged since the selected primes are unramified. The nine
cube classes are therefore independent. By the Kummer degree formula,
adjoining their cube roots has degree \(3^9\) over
\(\mathbb Q(\zeta_3)\) and each root can be assigned independently
under an embedding into \(\mathbb Q_7\) extending a chosen embedding
of \(\mathbb Q(\zeta_3)\). Take the real positive roots in the
ordered field they generate. Their images under a suitable embedding
are the Hensel roots above, so neither axis has common \(J\)-class
in that ordered field. The positive integer or rational grid
implication remains open.

## A shared class yields signed gluing

For every \(0<x<y<z\) the first coordinate of \(P\) is negative
and its last is positive. No nonzero rational scale or permutation
makes the line positive. The shared target multiplier can be taken
positive, so the first column of the signed array is negative and
the last is positive. Taking absolute values in place would make
both the sum and the difference of the original first and last
cubed values constant across rows. The entries in the first
column would then be equal, and additivity would make the rows
coincide. Applying the same-axis operation twice
returns row \(i\) to a multiple of the original, since \(P^2=J\,\mathrm{id}\).
The second grid's additive identities make the multiples equal across
rows. Its positive primitive representative is the original grid.

A putative repair preserving the three ordinary slopes and the common
cube-gap ratio also gives the original primitive grid. The positive
branch for each row is determined projectively by these invariants.
The additive identities again fix all relative row scales. A different
positive grid with the polar gaps and changed ordinary slopes would
require a further rational-point argument. [Lean](../lean/WholeSquarePolarDescent.lean)

## Height estimate on actual parameters

Let \(q_i=E_i/G_i\), using the reduced ordinary step ratio of row \(i\)
and the reduced common cube-gap ratio. The full-grid theorem gives
\(0<Q=\prod_i q_i\) and \(Z^3<729Q^2\). With \(Q\le CZ\) on
either axis, cancellation of \(Z^2\) gives \(Z<729C^2\).
The estimate requires an upper cap on \(Q\), independent of the polar
class condition. [Grid theorem and cutoff](../lean/WholeSquareReverseRowConjugateGrid.lean)
