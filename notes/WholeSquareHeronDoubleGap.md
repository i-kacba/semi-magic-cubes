# Signed double-gap exclusion for Heron packets

Let \(g\) be a positive distinct-root semi-magic square in the original
order. Write \(V_{ij}=g_{ij}^3\) and \(S\) for the common line sum.
For each fixed pair of columns there are at least two nonzero
cubed product gaps among the three row pairs, with one gap of each
sign. The proof uses both line sums and works over the positive
reals. A separate two-column argument uses rational Fermat at
exponent three. The new inequalities give joint lower spacing
bounds on the incident gaps.
[Existing single-gap estimates](WholeSquareHeronTraceGapHeight.md) · [Earlier linked trace transfer](WholeSquareHeronLinkedTraces.md)

## Two columns and both axes

Fix distinct columns \(j,k\), with remaining column \(\ell\).
Write
\[
 L_{ia}=V_{ij}V_{aj}-V_{ik}V_{ak},\qquad
 d_i=V_{ij}-V_{ik},\qquad w_i=d_iV_{i\ell}.
\]
For the other two rows \(a,b\), the common column sum gives
\[
                L_{ia}+L_{ib}=d_i(S-V_{ij}-V_{ik}).
\]
With just the two columns, suppose their two products at the
shared row both tie. Then
\[
       0=d_i(S-V_{ij}-V_{ik}).
\]
Since \(d_i\ne0\), the cube of the root at \(ik\) is the sum of
the cubes at \(aj,bj\). Positive rational roots contradict FLT3.
Equivalently the two-column root ratios are
\((\lambda,\lambda^{-1},\lambda^{-1})\) in the ordering with the
shared row first. This implication uses no third-column root.

For the whole square the row sum is available too, giving the
cleared identity
\[
                     L_{ia}+L_{ib}=w_i=d_iV_{i\ell}.
\]
It excludes two simultaneous ties by positivity and distinctness,
because any two distinct edges of the three-row triangle share a
row. Transposition gives the same result for a pair of rows.
The column sums also give \(\sum_i d_i=0\). As all \(d_i\ne0\),
some \(w_i\) is positive and some negative. Their incident signed
sums therefore contain respectively a positive and a negative gap.
These sharpen the earlier guarantee of one nonzero gap for the
same prescribed column pair.
[Existing nonzero-gap certificate](../lean/WholeSquareHeronTraceGapHeight.lean)

There is an exact inverse to the incident sums.
For each choice of distinct rows \(i,a,b\),
\[
                     2 L_{ia}=w_i+w_a-w_b .
\]
Thus all three magnitudes are at most
\(\frac12\sum_i |d_i|V_{i\ell}\) for the prescribed columns.
The inverse exhibits the data that must be small for this upper
bound to save a power. It still has degree six on a general
positive value shape.

## Near equality with both signs retained

Put \(x=g_{ij}\), \(y=g_{ik}\), \(t=g_{i\ell}\).
For one incident edge write
\(A=g_{ij}g_{aj}\), \(B=g_{ik}g_{ak}\) and \(u=A-B\).
For the other write \(C=g_{ij}g_{bj}\), \(E=g_{ik}g_{bk}\) and
\(v=C-E\). Factoring the cube gaps gives
\[
 u(A^2+AB+B^2)+v(C^2+CE+E^2)
       =(x-y)(x^2+xy+y^2)t^3 .
\]
This identity also treats opposite signed root-product gaps.
For integers, \(t^3\) divides \(L_{ia}+L_{ib}\) with exact quotient
\(d_i\). When the two signs are opposite, the absolute difference of the
two magnitudes is therefore \(|d_i|t^3\). For all signs one has
\[
                  2\max(|L_{ia}|,|L_{ib}|)\ge |d_i|t^3 .
\]
For example, simultaneous cubed gaps bounded in absolute value
by \(K\) force \(t^3\le 2K/|d_i|\). This is a local exclusion
near a proposed tie and applies even when one gap is zero.

For integral roots at least \(m>0\), their distinctness gives
\(|d_i|\ge(m+1)^3-m^3=3m^2+3m+1\). Put
\(T=m^3(3m^2+3m+1)\). Any two distinct edges have at least one
cubed gap of magnitude at least \(T/2\). Hence for every pair
of columns at least two gaps have magnitude at least \(T/2\).
They may be chosen with opposite signs: apply the signed sum
at a row with \(d_i>0\) and at a row with \(d_i<0\).
If all roots are at most \(Z\), the factor multiplying each
ordinary product gap is at most \(3Z^4\). The corresponding
two ordinary product gaps have magnitude at least
\(T/(6Z^4)\). In the comparable region \(m\ge cZ\) these floors
are at least \(3c^5Z^5/2\) and \(c^5Z/2\), respectively.
Unconditionally choose a maximum root as \(t=Z\) and compare
its row's other two columns. Their nonzero integral cube
difference has magnitude at least seven. This gives
\(\max_{i,a,j,k}|L_{ia}|\ge7Z^3/2\) for each physical grid.
Using the maximum root in the column pair instead gives the
additional floor \(m^3(3Z^2-3Z+1)/2\) for that same global maximum.

The floor on the largest gap gives a cubic height bound if an
independent argument caps the entire cubed-gap array. The earlier
quadratic height cutoff needs only a cap on one *nonzero* gap.
The present identities supply neither cap on their own. Their
real scaling limitation is concrete. The classical semi-magic
value table
\[
                  \begin{pmatrix}8&1&6\\3&5&7\\4&9&2\end{pmatrix}
\]
has distinct positive entries and all nine cubed product gaps
nonzero. Scaling its real cube roots by any positive factor
makes each nonzero cubed gap grow proportionally to \(Z^6\).
This concerns the exact real identities. A primitive integral
upper saving must use arithmetic in addition to those identities.
[Single-gap cutoff and its converse](WholeSquareHeronTraceGapHeight.md)

## A truly constant packet

For a fixed row pair, a constant packet means its three paired
root products equal some \(a>0\). This is equivalent to equality
of its three trace ordinates, since the trace differences are
twice the corresponding cubed product differences. The other
two parallel packets then have pairwise distinct products across
their three columns by the double-tie exclusion. If a perpendicular
packet were constant too, its intersection rectangle would satisfy
\(pr=qs\) and \(pq=rs\) for the four positive roots
\(\begin{pmatrix}p&q\\r&s\end{pmatrix}\).
Multiplication and cancellation give \(q=r\), contrary to
distinctness. Thus the two-axis statements allow at most one
constant packet among all six.

The common raw value then equals \(D=-3a^6\).
The earlier pinned constant-packet gcd theorem already computes
this value inside its single-packet argument. The separate
unconditional exclusion of the whole signed sextic class
\([-3]\) appears as a written proof in the Physics report. It
uses the scalene sorted transversal, the Eisenstein unit classes
and the 3-isogeny rank step. I located no pinned Lean proof of
that full class exclusion. On importing that written result,
constant packets are excluded in both axes. The arithmetic
claim pinned here is the exact class reduction and the incidence
of a hypothetical constant packet.
[Earlier pinned gcd theorem](../lean/WholeSquareHeronLinkedTraces.lean) · [Written class exclusion](<../reviewed/vectors/physics/REPORT.md>)

Lean checks the two-column FLT exclusion, the two-axis signed
identities, both signs and the two-nonzero corollary, both spacing
bounds, the maximum-gap lower floor, and the constant-packet
consequences. The real scaling comparison and the import of
the written sextic class exclusion are outside the kernel proof.
[Lean](../lean/WholeSquareHeronDoubleGap.lean) · [Pinned audit](../evidence/WholeSquareHeronDoubleGap.kernel.log)
