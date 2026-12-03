# The cross resultant of two common-sum factorizations

Take the intersection layout of the two partitions of the nine distinct
positive roots. Both partitions factor the same monic degree-nine support
polynomial into three split cubics. Their third power sums are \(S\).
At a shared root \(r\), remove \(T-r\) from the two line factors. The
remaining quadratics have roots \((a,b)\) and \((c,d)\) and satisfy
\(D=a^3+b^3=c^3+d^3=S-r^3\).

## The exact integral factor at one intersection

Put \(U=a+b,\ V=c+d,\ G=\gcd(U,V),\ u=U/G,\ v=V/G\).
Since \(D=U(U^2-3ab)=V(V^2-3cd)\), the integer
\(k=D/(Guv)\) satisfies
\(vk=U^2-3ab,\ uk=V^2-3cd\). Thus
\[
 3(ab-cd)=(u-v)(GU+GV+k).
\]
For the quadratic resultant \(R=(a-c)(a-d)(b-c)(b-d)\), subtracting
the two monic quadratics and evaluating at \(a,b\) gives
\[
 R=(ab-cd)^2-U(U-V)(ab-cd)+ab(U-V)^2.
\]
Substitution yields
\[
 R=(u-v)^2 (X^2-XY+Y^2),\qquad
 X=\frac{GU-k}{3},\quad Y=\frac{GV-k}{3}.
\]
The two coordinates are integers, including at the ramified prime.
Indeed \(vk\equiv G^2u^2,\ uk\equiv G^2v^2\bmod3\), and the
coprime pair \(u,v\) is not simultaneously zero modulo 3. These
congruences give \(GU\equiv GV\equiv k\bmod3\).
[Integral resultant factorization](../lean/WholeSquareSupportResultant.lean)

## Coupling all nine intersections

Let \(V_\times\) be the signed product of the 18 support differences
between roots in different rows and different columns, taking one
orientation per pair. Its square is the discriminant of the support
polynomial divided by the product of the six line discriminants.
Each such pair occurs in opposite directions in exactly two of the
nine resultants, and \((-1)^{18}=1\). Consequently
\[
 \prod_{i,j}R_{ij}=V_\times^2,\qquad
 \prod_{i,j}(u_{ij}-v_{ij})\mid V_\times,\qquad
 \prod_{i,j}(X_{ij}^2-X_{ij}Y_{ij}+Y_{ij}^2)=
 \left(\frac{V_\times}{\prod_{i,j}(u_{ij}-v_{ij})}\right)^2 .
\]
This constrains the product of the nine residual norms to be an integer
square. Distinctness makes every resultant nonzero and the factors
in the denominator nonzero. The polynomial identity is homogeneous
in the roots, and its divisibility statement does not by itself
control the size of the cross discriminant on primitive supports.
[Product and square](../lean/WholeSquareSupportResultant.lean)

## Why the common sum cannot supply the divisor locally

For \(S=101^{e+1}\) use the positive integer value array
\[
 \begin{pmatrix}
 1&S-13&12\\
 14&2&S-16\\
 S-15&11&4
 \end{pmatrix}.
\]
The entries are distinct, and the six sums are exactly \(S\).
Modulo 101 the nine cube roots can be taken as
\[
 \begin{pmatrix}1&24&74\\6&26&49\\67&12&70\end{pmatrix}.
\]
All are distinct units. Hensel gives integral roots in \(\mathbb Z_{101}\),
keeping the marked rational root \(1\). In this exact local grid every
cross resultant is a unit. The two ordinary pair sums and their
difference at every intersection are also units. Hence the normalized
factors give no 101-adic credit, regardless of the depth of \(S\).
[Local certificate](../lean/WholeSquareSupportResultantLocal.lean)

The same obstruction works at every inert prime \(p>30\) by a written
argument. Replace \(101^{e+1}\) by \(p^{e+1}\). The nine residue values
\(1,-13,12,14,2,-16,-15,11,4\) are nonzero and distinct modulo \(p\),
and cubing is bijective there. The common remaining cube sum at \(r\)
is \(-r^3\ne0\), so neither ordinary pair sum vanishes. If the two
ordinary sums agreed, equal cube sums would force equal products
since \(3U\) is a unit. The remaining quadratics would then coincide,
contrary to distinct residues. Each root lifts by its unit derivative.
Thus discarding a fixed finite set of primes cannot produce a
common-sum divisor estimate from these identities locally.

This obstruction concerns local root lifts, with positive integer
cube **values**. It leaves simultaneous positive rational roots
unresolved. A global bound would need an estimate for the primitive
cross factor or its quotient beyond the common-sum divisibility and
the square identity. Neither finiteness of primitive supports nor a
height descent follows from the present factorization.
