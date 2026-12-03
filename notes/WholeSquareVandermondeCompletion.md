# Finite exceptional levels and one Vandermonde factor

Let \(V_e,V_o\) be the Vandermonde products of the even and odd cubed
score triples, with the index order in `roots`. Write \(R=V_o/V_e\)
when the denominator is nonzero. Supply a finite menu of injective
ordered affine directions. Each full primitive grid may use any
direction in the menu on either parity.

## One theorem for all levels

Outside \(V_eV_o=0\) and \(R^2=1\), bounded prime support of
\(\operatorname{num}(R^2-1)\) and the given directions imply
finiteness by the already checked cubic-digit transfer. The
exceptional levels are finite with the direction menu alone.
If one Vandermonde vanishes, use the other parity as reference and
put the oriented ratio equal to zero. A supplied injective direction
already forces its reference Vandermonde to be nonzero. If \(R=\pm1\),
inversion leaves the same level. Thus the only oriented ratios
needed for the exceptional part are \(0,1,-1\). The physical
double-tie exclusion guarantees that a distinct parity is available.
[Cubic-digit support transfer](../lean/WholeSquareSpectralOneDirectionSupport.lean) · [Double-tie exclusion](../lean/WholeSquareBalancedTrace.lean)

The Lean geometric inputs for these exceptional levels are the
finite sets of affine rational points on the following explicit
covers, with all displayed cubic values nonzero. Write
\(s=\sum\beta_i\) and \(f(t)=\prod_i(t-\beta_i)\).

- For a level \(c\ne0\), use
  \(V(t_0,t_1,s-t_0-t_1)=c\) and \(y^3 f(t_1)=f(t_0)\).
  Projection recovers the first two coordinates and the trace
  recovers the third. For the two nonzero exceptional ratios
  the smooth covers have genus thirteen.
- For level zero, two coordinates agree. Each of the three choices
  uses the cover \(y^3 f(s-2u)=f(u)\) with repeated coordinate
  \(u\) and isolated coordinate \(s-2u\). The same affine curve
  serves all three choices. Its smooth completion has genus two or
  four.

The `locus` used by the earlier theorem gives a cube ratio for any
two coordinates. The new module maps each point of that locus into
one of the indicated finite point sets, then maps back by the trace.
It proves finiteness of the locus by finite images and a union of
three images at zero. The geometric inputs thus concern rational
points on the explicit curves. Faltings and the written genus
calculation supply them. The old spectral, rectangle, shift,
constant-coordinate and fixed-fibre inputs remain explicit for the
support branch.
[Curve genera and original transfer](WholeSquareVandermondeDirection.md) · [Finite image and union in Lean](../lean/WholeSquareVandermondeCompletion.lean)

## One factor suffices given cubic classes

Write \(R=a/b\) in lowest terms with \(b>0\). Subtraction of an integer
preserves the reduced denominator of a rational number, so
\[
 \operatorname{num}(R^2-1)=(a-b)(a+b).
\]
Any common prime of the two factors is 2. A finite prime support for
the product supplies the same support for each nonzero factor.
There is a stronger sufficient criterion when the cubic class of
\(K_o/K_e\) ranges over a finite menu. With the conventions above
\(K_o/K_e=-R\), and the minus sign is a cube. Thus write
\(R=q(u/v)^3\) with \(q\) in this menu, \(u,v\) coprime integers and
\(v>0\). For \(q=m/n\) reduced, the two factors before reducing are
\[
                  m u^3-nv^3,\qquad m u^3+nv^3 .
\]
The binary sextic for the product is \(m^2u^6-n^2v^6\). For a single
signed factor the reduced numerator of \(R\pm1\) differs from its
binary cubic value only by the common cancellation of \(m u^3\) and
\(n v^3\). Outside the primes of \(mn\), a prime dividing the
denominator \(n v^3\) and the raw factor would divide both \(u\) and
\(v\), contrary to primitivity. Consequently a prescribed support
for one reduced factor bounds the support of the corresponding
binary cubic by adjoining the fixed primes of \(mn\).
[Exact numerator and primitive pair transfer in Lean](../lean/WholeSquareVandermondeCompletion.lean)

For each fixed nonzero \(q\) and sign, the resulting Thue–Mahler
finiteness follows even if the form factors over \(\mathbb Q\).
Over its splitting field write the binary cubic as
\(m\prod_{i=1}^3(u-\theta_i v)\). The three roots are distinct.
Enlarge the specified places by the primes of the fixed coefficients
and of their denominators. Each linear factor is integral away from
these places and their product is a unit there, so they are all
units. The three linear forms have a linear relation whose three
coefficients are nonzero. Dividing by the third term gives a
two-term unit equation. The finitely many unit ratios determine
finitely many projective pairs \([u:v]\). Each has a unique primitive
integer representative with \(v>0\). The Lean Thue–Mahler input is
the finiteness of exactly these primitive pairs with nonzero binary
cubic value and the enlarged prime support.
[Two-term unit equation](https://arxiv.org/abs/math/0409604)

It therefore suffices to control the support of *one* nonzero
factor among \(a-b,a+b\), and its choice can vary between grids.
Supports indexed by the fixed class and the chosen sign are also
allowed, since their union is finite.
The actual rational \(R\) ranges over a finite set. For either
reference parity add the reciprocals of this set to the oriented
levels and adjoin \(0,1,-1\). Lean composes these finite ratios with
the explicit curve covers. This route uses finite menus for the
direction and the Mordell class, and one bounded factor support.
It eliminates the moving exact ratio
from the remaining curve problem. With the direction fixed on one
side, its Vandermonde class is fixed. The Mordell class condition is
therefore a menu for the cubic class of the other Vandermonde. The
other direction itself can vary.
[Finite actual ratios and full-grid transfer in Lean](../lean/WholeSquareVandermondeCompletion.lean)

## Signed prime balances

At a fresh prime with nonzero \(\Delta\)-digit outside the chosen
direction support, let \(j\) be the invariant depth and \(h\) the
common resolved gap depth after removing the shared score scale.
There are two distinct normalized triples with identical entries
up to permutation, so both signed Vandermondes are units after
the same extraction. At an odd prime the sign of that permutation
determines which factor receives the depth. For a required prime
with even matching permutation, \(p\mid a-b\), and for an odd
matching permutation, \(p\mid a+b\). Each factor receives the
full lower bound \(j-3h\) at the corresponding primes, because the
other factor is a unit. In particular with \(\mathcal F_+\) and
\(\mathcal F_-\) the two collections of fresh odd primes,
\[
 \sum_{p\in\mathcal F_+}(j_p-3h_p)\log p\le\log|a-b|,\qquad
 \sum_{p\in\mathcal F_-}(j_p-3h_p)\log p\le\log|a+b|.
\]
These are separate budgets. Uniformly controlling either right
prime support supplies the preceding Thue–Mahler criterion. The
equalities at a single axis collision give a mechanism for both
signs to appear.
[Depth comparison](WholeSquareSpectralEscape.md#the-vandermonde-ratio)

A collision of two rows sends a transversal to its composition with
the corresponding transposition on the row side. In the fixed
orders the resulting parity matching is even. A collision of two
columns gives an odd matching. Equivalently, transposing fixes the
three odd products in order and interchanges the two nonidentity
even products, so \(R\mapsto -R\) while its cubic class is unchanged.
This excludes a class-only sign allocation for any required odd
prime that is to be covered on both a grid and its transpose.
[Signs on raw products and physical transpose in Lean](../lean/WholeSquareVandermondeCompletion.lean)

The signs can occur simultaneously at arbitrarily many places in
one local control. Choose disjoint fresh sets of primes
\(p\equiv2\pmod3\) with \(p>11\). At a prime of the first set
prescribe vertical gaps \(p,1\), horizontal gaps \(4,5\), and base
value 1 modulo \(p^2\). At a prime of the second set prescribe the
transposed data. Use CRT on the four gaps. Positive representatives
can have both vertical adjacent gaps larger than the horizontal
span, so the nine integer values are distinct. At each indicated
prime there are nine local cube roots since all cells are units.
The three residue score gaps are units by the earlier
single-axis calculation, while \(v_p(\Delta)=1\). The first set
contributes to \(a-b\) and the second to \(a+b\). Both noncube
conditions hold on these tables. With both sets nonempty the ratio is
different from \(1\) and \(-1\), and inverting or negating the whole
ratio cannot put both sets into a single factor. For any prescribed
nonzero \(q\), the fresh primes can avoid its numerator and denominator.
The local condition \(R/q\in\mathbb Q_p^{\times3}\) then holds at all of
them, since both \(R\) and \(q\) are units and p-adic units are cubes at
these primes. The construction leaves both the global cubic-class
constraint and the rational nine-root problem open.
[Residue calculation and its scope](WholeSquareSpectralEscape.md#the-two-noncube-conditions)

At 2 the congruence sign has no meaning in the residue field. If
\(R\) is a unit, \(a,b\) are odd, both factors are even, and
exactly one is a multiple of four. Away from the exceptional zeros
one factor has depth one and the other has all the remaining
depth. Also, 2 belongs to every available direction support, since
among the reduced direction numerator, denominator and their
difference one is even. At 3 the odd-prime split remains valid. Distinct normalized
cubes fill \(\mathbb F_3\), and parity still distinguishes the two
signs. For a class representative \(q\) that is a 3-adic unit
after removing a cube power of 3, the cube multiplier has residue
\(\pm1\bmod9\). A congruence \(R^2\equiv1\bmod9\) therefore requires the
unit part of \(q\) to be \(\pm1\bmod9\), and this condition is
unchanged by negating \(R\). In the special single-axis argument
with unit cells, the other axis cannot have all three residues
distinct at 3, since one of those cells would be zero. The general
normalized score argument works there and accounts for 3 by a
single prime in the support.
[Dyadic split and unit cubes modulo nine in Lean](../lean/WholeSquareVandermondeCompletion.lean)
