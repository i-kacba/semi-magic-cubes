# Line contents and start windows at the nine crossings

Let \(g\) be a sorted positive integral root array with additive cubes.
Write \(Z=g_{22}\), \(d_i=\gcd_j g_{ij}\), \(e_j=\gcd_i g_{ij}\), and
\(C=\gcd_{i,j}g_{ij}\). For each \(i\), let \(i^\ast\) be the larger of
the two indices other than \(i\). Use the intersection cell as the base
of a frame. Thus at \((i,j)\) the two shifted row starts are
\(g_{kj}^3/d_i^3\) for \(k\ne i\), and the two shifted column starts
are \(g_{i\ell}^3/e_j^3\) for \(\ell\ne j\). The root of the largest
crossed product of cube starts is the positive integer
\[
 M_{ij}=
 \frac{g_{i,j^\ast}}{d_i}\frac{g_{i^\ast,j}}{e_j}.
\]
In every primitive full grid and at **every** crossing,
\[
 Z^4<8 M_{ij}^9 .
\]
An absolute bound on the height of the product of the two larger starts,
at any adaptively chosen crossing, would therefore give an effective bound
on \(Z\). This includes crosses with the last row or last column marked.
The existing eight-cube ellipse makes all nine products arbitrarily large
simultaneously. [Exact transfers and cutoff](../lean/WholeSquareLineContentWindows.lean)

## Exact common content and widths

The following GCD identities hold with arbitrary common content:
\[
 \gcd_i d_i=\gcd_j e_j=C,\qquad
 \gcd(d_i,e_j)=C,\qquad
 \gcd(d_i,g_{kj})=\gcd(d_i,d_k).
\]
The last formula transposes. For the crossed equality, any common divisor
of a row and a column has its cube dividing all five values on their
cross. Additivity gives this divisibility on all nine values, and taking
prime exponents gives divisibility of every root. For the same-axis
equality, start with the whole marked row and one root of the comparison
row. The same rectangle identity propagates the cube divisibility to all
three cells of that comparison row. These arguments preserve every prime
power. In particular \(\operatorname{lcm}(d_i,e_j)\mid g_{ij}\) on the
original grid. In the primitive grid \(d_i e_j\mid g_{ij}\).
[Crossed and parallel GCDs](../lean/WholeSquareLineContentWindows.lean)

The reduced root denominator in comparison row \(k\) is
\[
 w_{ik}=\frac{d_i}{\gcd(d_i,d_k)}.
\]
It is independent of the start column, and the denominator of its cube is
\(w_{ik}^3\). For the two unmarked rows \(k,l\),
\(\operatorname{lcm}(w_{ik},w_{il})=d_i/C\). This follows prime by prime
by taking the larger exponent of the two reduced denominators. The
corresponding column identities use \(e_j\). The lcm of all the \(d_i^3\)
divides every nonzero horizontal cube gap, and the lcm of the \(e_j^3\)
divides every nonzero vertical cube gap. Each individual scale divides the
gap on its own line at the indicated cube power, and additivity transports
that gap to the other two lines.
[Exact widths and gap divisor](../lean/WholeSquareLineContentWindows.lean) · [Primitive width reconstruction](../lean/WholeSquareSingleLineHeight.lean)

On a primitive grid set \(r_{ij}=g_{ij}/d_i\), \(s_{ij}=g_{ij}/e_j\).
For \(c_{ij}=\gcd(r_{ij},s_{ij})\),
\[
 g_{ij}=d_i e_j c_{ij}=\operatorname{lcm}(r_{ij},s_{ij}),\qquad
 r_{ij}=e_j c_{ij},\quad s_{ij}=d_i c_{ij}.
\]
With common content \(C\), the same formulas apply after replacing
\(g,d_i,e_j\) by \(g/C,d_i/C,e_j/C\). The normalized roots \(r,s\)
and their products are invariant under this division, and the original
root is \(g_{ij}=(d_i e_j/C)c_{ij}\).
The GCD of each row of \(r\) and each column of \(s\) is one. The GCD of
column \(j\) in \(r\) is \(e_j/C\), and that of row \(i\) in \(s\) is \(d_i/C\).
At a common base the cancellation is exact:
\[
 \frac{g_{kj}}{d_i}\frac{g_{i\ell}}{e_j}=r_{i\ell}s_{kj}.
\]
The product has no denominator even when both individual root starts
have large denominators. Consequently the logarithmic height of the
largest **cube** start product on this frame is \(3\log M_{ij}\).
[Cell GCDs and recovered contents](../lean/WholeSquarePhysicalScale.lean) · [Crossed start identity](../lean/WholeSquareLineContentWindows.lean)

If the starts are all measured from the first coordinate as in the
one-line chart, moving the base to the intersection adds
\((g_{ij}^3-g_{i0}^3)/d_i^3\) to each row start and
\((g_{ij}^3-g_{0j}^3)/e_j^3\) to each column start. The corresponding
real upper bounds transfer when these normalized gaps are bounded.
The integer product formula uses the common base.
[One-line chart](../lean/WholeSquareTwoShiftEffectivity.lean)

## Archimedean bounds on every crossing

Write \(a=r_{i,j^\ast}\), \(b=s_{i^\ast,j}\), \(D=d_i\), \(E=e_j\).
Then \(M_{ij}=ab\) and the two larger physical starts in roots are
\(Da,Eb\). Positivity at the opposite cell gives
\[
 (DE)^3\le g_{ij}^3 < (Da)^3+(Eb)^3.
\]
Thus at least one of \((Da)^3,(Eb)^3\) is at most \(2(ab)^3\).
Indeed the contrary would give \(D^3>2b^3\) and \(E^3>2a^3\), and then
the two terms on the right would each be smaller than half the left
side. This works even when both marked lines are last.
[Small-arm inequality](../lean/WholeSquareLineContentWindows.lean)

If \(g_{kj}\) bounds two physical roots in column \(j\), with \(k\)
the larger index, their positive vertical cube gap \(V<g_{kj}^3\)
gives \(g_{k2}^2<V\). The horizontal span on row \(k\) is less than
\(g_{k2}^3\), and that same span on the last row exceeds \(Z^2\).
Consequently \(Z^4<V^3<g_{kj}^9\). The row version follows by
transposition. Apply this to the smaller of the two physical arms above,
each arm being the larger of two physical roots. This gives
\(Z^4<8M_{ij}^9\). If neither marked index is last there is the
stronger \(Zc_{ij}\le M_{ij}\), from the positive product identity
of the rectangle reaching the far corner.
[Checked all-position inequalities](../lean/WholeSquareLineContentWindows.lean)

For real upper bounds \(R_{ij},S_{ij}\) on the two pairs of *root*
starts in a frame, this gives \(Z^4<8(R_{ij}S_{ij})^9\).
If all primitive grids had some frame with \(M_{ij}\le B\),
their heights would be bounded by \(8^{1/4}B^{9/4}\).
Conversely, an upper bound on the primitive height bounds all nine
products since \(M_{ij}\le Z^2/(DE)\le Z^2\).
Thus the adaptive absolute product bound is equivalent to bounded
primitive height, with an explicit elementary transfer in both directions.
A power-saving sufficient condition is \(M_{ij}\le BZ^\alpha\) for
\(\alpha<4/9\), which gives \(Z^{4-9\alpha}<8B^9\). In the four
frames with neither mark last, \(Zc_{ij}\le M_{ij}\) allows
\(\alpha<1\).

### A bound on just one pair of starts

A bound on one selected product, including two smaller starts, is also
enough with effective Thue as an explicit input. Set
\(M=r_{i\ell}s_{kj}\) with \(k\ne i\), \(\ell\ne j\), and assume
\(M\le B\). The rectangle argument bounds one arm in roots by \(2B\).
Suppose it is \(x=g_{i\ell}\), with the other case obtained by
transposition. When \(j<\ell\) the marked cell is smaller than \(x\).
When \(j>\ell\) and \(k<i\) the opposite cell is smaller than \(x\).
Either gives two bounded cells on a physical line. The remaining
order is \(j>\ell,\ k>i\). With \(E=e_j\),
\(a=g_{ij}/E,\ b=g_{kj}/E\), \(y=g_{k\ell}\), one then has
\[
 1\le a<b\le B,\qquad
 y^3-E^3(b^3-a^3)=x^3,\qquad 1\le x\le 2B .
\]
This is a finite list of fixed binomial cubic equations indexed by
\(a,b,x\). For \(b^3-a^3\) a noncube, effective Thue supplies a bound
on \(E\). If it is a cube \(q^3\), then \(y>qE\) and
\(y^2<y^3-(qE)^3=x^3\), which also bounds \(E\).
Writing \(U\) for the resulting bound at budget \(2B\), the checked
conclusion is \(Z^4<\max(2B,2BU)^9\). The theorem `single_start_cutoff`
takes this finite-list estimate as the explicit premise `BinomialBound`.
[Checked reduction](../lean/WholeSquareLineContentWindows.lean) · [Effective Thue solving](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thue)

## Products across the two axes

Write \(D_\Pi=\prod_i d_i\), \(E_\Pi=\prod_j e_j\) and let \(P_i,Q_j\)
be the products of the raw roots on the marked lines. Then
\[
 P_i=d_i^3 E_\Pi\prod_j c_{ij},\qquad
 Q_j=e_j^3 D_\Pi\prod_i c_{ij}.
\]
The GCD of the three normalized row products is
\(E_\Pi\gcd_i(\prod_j c_{ij})\), and the column formula transposes.
The product of all three \(P_i\) equals the product of all three \(Q_j\),
with common value \((D_\Pi E_\Pi)^3\prod_{i,j}c_{ij}\). Across all nine
windows there is the different exact identity
\[
 \prod_{i,j} M_{ij}
 =\left(\prod_i r_{i1}r_{i2}^{\,2}\right)
  \left(\prod_j s_{1j}s_{2j}^{\,2}\right).
\]
The square exponents count the two marks whose larger unmarked index is
2. These factorizations give divisibility and the exact product available
to geometric averaging. The common-content condition does not give an
absolute upper bound for that product. The example below has bounded
contents and all normalized products large, even after imposing exact
additivity on the nine integer values.
[Line and window product identities](../lean/WholeSquareLineContentWindows.lean)

## One missing cube and nine unbounded windows

Use the eight quadratic integer roots \(f_0,\dots,f_7\) of the existing
ellipse, in physical order
\[
 \begin{pmatrix}
 f_0 & f_3 & f_4\\
 f_2 & f_1 & f_5\\
 f_6 & f_7 & *
 \end{pmatrix}.
\]
For \(n\ge100\) with \(n\equiv-1\pmod{31}\) the positive additive
completion is \(W=f_4^3+f_6^3-f_0^3\) at the missing cell.
It is not a rational cube. All nine values are at least \(n^6\).
The first two known cells on each physical line have a bounded GCD:
quadratic elimination gives six explicit nonzero constants, of magnitude
at most \(10^{40}\), divisible by the corresponding GCDs.
Every compatible positive line content is thus at most \(10^{40}\).
Even allowing the positive real cube root at the missing cell, every
product of two normalized cube readings exceeds any prescribed bound
for sufficiently large \(n\), on all nine frames on the same ellipse point.
This includes the first-coordinate chart. Quantitatively every root
window product is at least \(n^4/10^{80}\). The checked upper bound
\(W\le10^{18}n^6\) on the largest value makes this at least
\(Z^2/10^{92}\). The nine products need not vary independently for
this conclusion.
[Polynomial, GCD and noncube certificates](../lean/WholeSquareLineContentWindows.lean) · [Additive ellipse and residue obstruction](../lean/WholeSquarePivotDenominatorEscape.lean)

To supply exact contents in this relaxation, define each one as the largest
integer whose cube divides the three values on the line. On the first
two known cells it divides the two ordinary roots, so the same bound
applies. Define the common content as the cube root of the largest cube divisor
of the GCD of all nine values. It equals the GCD of the eight known roots,
because its cube divides the value at the hole by the rectangle identity.
Dividing by this common content preserves all normalized windows. The
crossed and parallel GCD proofs apply to these cube contents directly
at the level of integer values.

The exact extra condition on this family is \(W=z^3\) with a rational
\(z>0\), equivalently an integer \(z>0\) in the unscaled model.
The cubed product of the last row is \((f_6f_7)^3W\);
the last column gives \((f_4f_5)^3W\).
Requiring either of these integers to be a cube is equivalent to the
missing condition. The other four line products are already cubes.
Equality of the two *products of cubed line products* holds identically
on the value array. Of the nine root window products, precisely four
contain the missing root once. Their combined product contains its fourth
power times a nonzero rational factor. Rationality of the combined
product is also equivalent to the missing cube, since \(z^4/W=z\).
The same reasoning applies to each of those four windows alone.
[Exact recovery from products](../lean/WholeSquareLineContentWindows.lean)

This control rules out selecting a bounded crossing from the content
identities, product sizes and real additivity alone. Establishing
selection on full grids requires an arithmetic upper bound using the
exact cube condition. The cutoff here supplies the effective
reconstruction once such a bound is known.
