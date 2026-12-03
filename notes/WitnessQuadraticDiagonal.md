# Quadratic contacts in the positive diagonal window

Use the R62 quotient $z^3=F(t,k)$, where the diagonal sums are
$1,\mu$, $k=\mu^3-1$, $t=v-x$ and $b=u-y$. Keep the
repeated-row family $\mu=q^2$ as a source of exact marks on the
quotient. Change the contact curve from a line to a parabola.
[Moving-ratio quotient and marks](WitnessMovingDiagonalSections.md)

## Open real window

For $\mu>1$ and $0<t<1$, require $0<k<3t^2$ and take
$b=\sqrt{(3t^2-k)/(3\mu)}$. These strict inequalities give
$x,v>0$ and $0<b<\mu$, hence $y,u>0$. Put $U=\mu^3$.
The differences of squares for the two small reflected roots
factor as
\[
\begin{aligned}
3\mu\bigl((3\mu t)^2-((2U+1)b)^2\bigr)
  &=k\bigl(4k^2+3(4U-1)(1-t^2)\bigr),\\
((2+U)t)^2-(3\mu^2b)^2
  &=k\bigl(4k+(4-U)(1-t^2)\bigr).
\end{aligned}
\]
Both are positive since $U<4$ in this window. The other
two reflected roots are positive sums. The larger of the
two corner arm roots satisfies $c>x$ because $3\mu t>k$.
Thus $r^3+c^3-x^3>0$. Delete the coincidences among the
nine reconstructed roots to obtain the open region with
distinct positive roots. Conversely, $r+c>0$ forces $t>0$
and $x>0$ forces $t<1$. Distinct $y,u$ force $b^2>0$.
Transposition permits the choice $b>0$.

The concrete real certificates use closed rational brackets
strictly inside that region. A sign change of the residual
cubic gives a real intersection. Square-root bounds enclose
$b$, and interval evaluation of the parabola encloses $z$.
The nine resulting root intervals are positive and pairwise
disjoint. Lean verifies a real intersection and the strict
root inequalities for every retained bracket.
[Interval bounds and real existence](../lean/WitnessQuadraticDiagonalReal.lean)

## Contact and residual equation

Take smooth marked points $P=(t_0,z_0)$ and $Q=(t_1,z_1)$
on the quotient cubic at fixed $q$. For $X=t-t_0$ and
$d=t_1-t_0$, take the unique parabola
\[
H(X)=z_0+\eta X+\lambda X^2,\qquad
\eta=\frac{F_t(t_0,k)}{3z_0^2},\qquad
\lambda=\frac{z_1-z_0-\eta d}{d^2}.
\]
It is tangent at $P$ and passes through $Q$. The residual is
the cubic $C$ in
\[
 H(X)^3-F(t_0+X,k)=X^2(X-d)C(X).
\]
All rational section points away from the two marks must
therefore give rational roots of $C$. The factorization
also holds over the reals.
[Contact factorization](../lean/WitnessQuadraticDiagonal.lean)

## Survey and exact rational scope

At each $q\in\{11/10,9/8,8/7,7/6,6/5,5/4\}$, use the three
marks of R62 and their three tangent residuals. The ordered
pairs number 180. Of these, 18 give lines. Exact real root
isolation followed by interval tests supplies eight positive
brackets on eight parabolas. Indices 0 through 2 denote the
diagonal, repeated-row and signed mark. Indices 3 through 5
denote their tangent residuals.

| $q$ | Ordered mark indices | Residual exclusion modulus |
|---|---:|---:|
| $9/8$ | $(3,1)$ | 13 |
| $9/8$ | $(4,0)$ | 5 |
| $8/7$ | $(3,1)$ | 17 |
| $8/7$ | $(4,0)$ | 17 |
| $7/6$ | $(3,1)$ | 5 |
| $7/6$ | $(4,3)$ | 23 |
| $7/6$ | $(4,5)$ | 19 |
| $6/5$ | $(4,5)$ | 19 |

The Lean rational search scope is these eight sections, at
arbitrary rational coordinates. Clear the denominators of
each cubic and homogenize it. A rational root gives a
primitive numerator–denominator pair, whose reduction is
nonzero in projective coordinates. The full residue table
at the recorded modulus excludes all such pairs. The
remaining rational points are precisely the two marks of
each section. Each fails the test for nine different
positive rational roots.
[Projective residue proof](../lean/WitnessQuadraticDiagonalResidue.lean)
· [Complete eight-section certificate](../lean/WitnessQuadraticDiagonalCertified.lean)
· [Real survey and exact bracket data](../evidence/WitnessQuadraticDiagonal.scan.jsonl)

## Reproduction

Run in the original environment with the R62 files under the shared slot.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessQuadraticDiagonal.kernel.log)
