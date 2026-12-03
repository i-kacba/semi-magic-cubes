# Reconstructing balanced triples from six ordered projective marks

For two rational triples with common sum \(S\), common nonzero product \(P\), and different second elementary symmetric sums, there are at most four rational projective transformations up to overall output scaling that keep the transformed triples finite and balanced. The bound also applies to repeated entries. The four candidates consist of the identity and at most three explicit finite-pole functions indexed by rational roots of
\[
2p^3-Sp^2+P=0.
\]
Only poles outside the six marks are admissible. This gives a finite bound on the number of ordered **projective score profiles** within each fixed ordered configuration on the projective line. The number of primitive nine-root grids above one such configuration is finite by the earlier fibre results. The bound four counts score profiles, without bounding the heights or the number of such configurations.

## The pole equation

Write \(F_A(X)=\prod_i(X-A_i)=X^3-SX^2+aX-P\), and write \(F_B\) with \(b\ne a\). An affine transformation \(x\mapsto q+hx\) with \(h\ne0\) changes the difference of the two products to \(qh^2(a-b)\), so balance forces \(q=0\).

For a finite pole use \(f(x)=q+t/(p-x)\), with \(t\ne0\). The trace equations give \(F_A'(p)F_B(p)=F_B'(p)F_A(p)\), while the difference of the two sides equals \(-(a-b)(2p^3-Sp^2+P)\). In particular \(p\ne0\). For any triple \(A\) one has
\[
\prod_i f(A_i)\,F_A(p)=q^3F_A(p)+q^2tF'_A(p)+t^2\bigl(q(3p-S)+t\bigr).
\]
Using the trace relation in the difference of the two product equations gives
\[
t^2(F_B(p)-F_A(p))\bigl(q(3p-S)+t\bigr)=0.
\]
Here \(F_B(p)-F_A(p)=(b-a)p\ne0\), hence \(q\ne0\) and \(t=q(S-3p)\). Thus the representative up to scaling is
\[
x\longmapsto 1+\frac{S-3p}{p-x}.
\]

The rescaled representative \(x\mapsto p+p(S-3p)/(p-x)\) preserves both \(S\) and \(P\) exactly on every triple with those invariants that avoids the pole. Indeed \(pF_A'(p)=F_A(p)\) follows from the pole equation for every value of \(a\). The formulas for the trace and the product then give the result. A degenerate candidate may be discarded, since nonconstant transformations require \(t\ne0\).

## Primitive grids

Order the three even and the three odd transversal root products by the grid convention, and cube all six. They share the sum and the positive product, and the difference of their second elementary symmetric sums is the strictly positive axial gap product. These statements also hold when two entries within one triple coincide. Two ordered configurations are equivalent if one rational Möbius map sends each of the six marks of the first to the corresponding mark of the second, with all images finite. Any orbit meeting the physical locus has a physical representative to which the four-candidate bound applies.

On a fixed orbit this gives a list of at most four values for the first spectral parameter, since a common scaling leaves it invariant. A finite list of such orbits provides a uniform denominator bound for that parameter. The finite-small-denominator theorem then gives qualitative finiteness of the primitive grids using its spectral, rectangle and shift hypotheses. This transfer needs no genericity assumption or exception for a special configuration. [Physical equations](../lean/WholeSquareSpectralOneDirection.lean) · [Denominator theorem](../lean/WholeSquareSpectralDenominator.lean)

`finite_pole`, `affine_translation`, `four_frames`, `matrix_charts` and `frames_card` give the projective reconstruction and its numerical bound. `preserves_invariants` checks the explicit rescaling. `grid_balance`, `grid_orbit_card` and `finite_from_orbits` give the application to physical grids. The four-candidate bound and the stated algebra are formal; the final grid-finiteness transfer has the three explicit earlier finiteness inputs. [Lean](../lean/WholeSquareScoreFrames.lean) · [Kernel output](../evidence/WholeSquareScoreFrames.kernel.log)

