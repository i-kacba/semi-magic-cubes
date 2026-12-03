# Releasing one ordinary step in the 3P–5P pencil

The three R55 eight-cell grids at $3P$ share their first six roots.
The same is true of the three at $5P$. Their marked steps are
$(49,19,7)$ at both endpoints. Thus the nine ways to pair a $3P$
grid with a $5P$ grid give the same pencil on those six roots when
the marked steps are matched.
[Endpoint construction and eight-cell tests](WitnessFixedStepTriples.md)

For two marked pairs let $h,k$ be the ordinary steps and $(a,b)$,
$(u,v)$ be the two endpoint pairs of root sums. Write
\[
 F(h,k,a,b)=h(3a^2+h^2)-k(3b^2+k^2).
\]
Its vanishing says that the two cube differences agree. In
homogeneous pencil coordinates $s,t$ the steps are
$(s+t)h,(s+t)k$, and the root sums are $sa+tu,sb+tv$.
The resulting comparison is
\[
 (s+t)st\bigl(6(hau-kbv)+2(h^3-k^3)\bigr).
\]
For $h=49,k=19$ the parenthesized coefficient is nonzero.
A nondegenerate equal-gap pencil member is an endpoint.
The two gaps also have distinct rational cube classes, which
excludes identifying the two complete bands by a rational dilation
that matches their marked pair gaps.
[Homogeneous identity and endpoint certificate](../lean/WitnessRelaxedSteps.lean)

## Conic search with two fixed steps

Keep each of the three pairs of steps in turn. The two endpoint
sums are rational points of $F(h,k,a,b)=0$. Use either endpoint
as the origin of a line, and take its slope
$m=m_{\rm sec}+w(m_{\rm tan}-m_{\rm sec})$ at $w=1/2,1/3$.
For each of these twelve choices the other conic point has
parameter
\[
 d=-2(ha-kbm)/(h-km^2)
\]
on $(a+d,b+md)$. Both sums exceed their corresponding steps in
the tested scope. The two recovered root pairs have the same
positive cube difference. On that cube-difference curve take
the chord from the first point to each sign of the second, and
test both signs of the affine residual. A positive residual
with six distinct roots yields a new band. Normalize by its
least root to detect repetitions.

For each new band take the R55 perpendicular test for all three
choices of the missing row, both relative chord signs and both
signs of each affine result. The hole uses the same cube
translation as the other two rows. Positivity, distinctness
and all six sums are checked before the exact ninth cube test.
[Perpendicular equations](WitnessFixedStepTriples.md)
· [Finite residual and lift certificates](../lean/WitnessRelaxedStepsCertified.lean)

## Result

The twelve conic choices give sixteen distinct normalized bands.
Every band has a normalized ordinary step triple different from
the original $(49,19,7)$. The 96 perpendicular chords yield
48 positive eight-cell trials. All their forced ninth values
are rational noncubes.

The retained example starts at $3P$, uses weight $1/2$ and preserves
steps 49 and 7. It supplies an independent translation at two
rows with a changed middle ordinary step. The kernel checks the
eight roots, all six sums and the ninth noncube. The scan records
the exact roots and forced value. The exclusion is for the twelve
conic choices and the two stated chord stages.
[Exact scan and example](../evidence/WitnessRelaxedSteps.scan.jsonl)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessRelaxedSteps.kernel.log)
