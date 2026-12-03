# Free anchors over an exact residual rectangle

An exact residual rectangle fixes two independent positive cube-gap lists. Their
Cartesian product gives the eight-root candidates, and an integer test on one
sum selects the grids. The mixed root difference excludes thin rectangles of
four such candidates completing on the same fibre. A spectral estimate at a
stated scale would give a height cutoff and would also constrain candidates
with nonzero integer errors. The estimate across varying fibres remains open.

## Reconstruction with two short divisor lists

In the chart whose missing corner is \(A\), write the values
\[
 \begin{pmatrix}
 A^3&D^3&E^3\\
 B^3&X&Y\\
 C^3&Z&W
 \end{pmatrix}.
\]
Fix positive integer-cube labels \(X,Y,Z,W\) with \(X+W=Y+Z\). Then the
three remaining cube conditions on free roots \(A,B\) can be rewritten as
\[
 C^3-B^3=Z-X,\qquad E^3-D^3=Y-X,\qquad
 A^3=m:=B^3+D^3-X.
\]
Conversely these three equations and the rectangle identity recover all
four additive equations. Take the two pair lists for \(Z-X\) and \(Y-X\)
and choose one pair from each. This gives exactly the eight roots, for
which the untested value is the integer \(m\). Keep positivity, true
monotone ordering of the completed **values**, and distinctness. A prime
dividing the eight supplied roots divides \(m\) to third-power order,
so requiring their gcd to be 1 is the exact primitive filter whenever
\(m\) is a cube. Multiplicity is retained when two candidates have the
same \(m\).

For a nonzero signed gap \(g\), order each root pair increasingly and
write it as \(r,r+t\). The identity
\[
 |g|=t(3r^2+3rt+t^2)
\]
makes \(t\) a positive divisor of \(|g|\), and a given \(t\) determines at
most one positive \(r\). The physical lists exclude the two pairs in the
residual rectangle itself for each gap. Thus there are at most
\[
 \bigl(\tau(|Z-X|)-2\bigr)\bigl(\tau(|Y-X|)-2\bigr)
\]
eight-root candidates on a distinct residual rectangle, before the
other filters. Each factor is nonnegative, since two different positive
pairs with a given absolute gap have distinct steps. One proof is that
the gap is strictly increasing with the start at a fixed positive step.
For all roots less than \(2H\), the displayed product is
\(O_\eta(H^\eta)\) for every \(\eta>0\). These lists bound per-fibre
multiplicity across varying rectangles.

For comparison, \(\binom{t}{2}(t-2)\) in the third-start model weights
pairs of complete parallel lines on one genus-ten shift curve. The split
lists here condition on an exact \(2\times2\) rectangle and retain an
explicit last value. The affine genus-ten count \(O(H^{1/9}\log H)\)
is weaker than the subpower divisor count on an integral gap list.
The uniform genus-ten rank method controls an entire rational line key,
including rescaling, and the two-core catalogue restricts which keys
occur. The fixed-core results give qualitative cutoffs for finite menus.
These results place bounds on multiplicity or restrict the catalogue.
A bound on the distribution of \(m\) modulo the moving cube lattice
across the remaining catalogue is a separate estimate. [Third starts](WholeSquareThirdStarts.md) · [Fixed cores](WholeSquareFixedCoreEnumeration.md) · [Genus-ten count](WholeSquareGenusTenUniformCount.md)

## Two-variable divided differences

Take \(X=U^3\), \(R=B+D-U\), and
\[
 P=3(B-U)(D-U)(B+D).
\]
Then the exact error with respect to the affine prediction is
\(m=R^3-P\). For any integer \(k\) and \(n=R-k\),
\[
 m-n^3=k(3R^2-3Rk+k^2)-P.
\]
These expressions permit an integer test at nonzero errors as well as
at zero. In the orientation where \(A\) is the maximum, \(B,D>U\), so
\(P>0\). When \(m=A^3\), integrality forces \(R\ge A+1\), hence
\[
 3A^2+3A+1\le 3(B-U)(D-U)(B+D).
\]
At \(A\ge H\), \(B,D<2H\), it follows that \((B-U)(D-U)>H/4\).
This gives a direct exclusion when both incident inner directions are
too short. In a six-cell cusp one such direction can already have
length comparable to \(H\), so this inequality alone gives no cusp
cutoff.

There is also a subrectangle constraint on the completion relation.
Choose \(B_0<B_1\) and \(D_0<D_1\) in the two gap lists of one residual
rectangle. Suppose all four completions have roots in \([H,2H)\),
and denote their roots by \(a,b,c,d\) at \((B_0,D_0),(B_1,D_0),
(B_0,D_1),(B_1,D_1)\). Their horizontal cube gap is
\(u=B_1^3-B_0^3\) and their vertical gap is \(v=D_1^3-D_0^3\). With
\(Q(s,t)=s^2+st+t^2\), the mixed divided difference is
\[
 (b-a)-(d-c)
 =\frac{u\bigl(Q(c,d)-Q(a,b)\bigr)}{Q(a,b)Q(c,d)}>0 .
\]
Indeed \(c>a,d>b\). Both vertical root increments are at most
\(v/(3H^2)\). The identity
\[
 Q(c,d)-Q(a,b)=(d-b)(d+b+c)+(c-a)(b+c+a)
\]
bounds this difference by \(4v/H\), and the denominator is at least
\(9H^4\). Using \(u\le12H^2(B_1-B_0)\), \(v\le12H^2(D_1-D_0)\) shows
\[
 0<(b-a)-(d-c)\le
 \frac{64(B_1-B_0)(D_1-D_0)}{H}.
\]
Consequently any product of root intervals of widths with product
less than \(H/64\) induces a \(K_{2,2}\)-free completion graph.
For \(s,t\) candidate roots on its two sides, this gives at most
\(\min(st,\ s+t\sqrt{s},\ t+s\sqrt{t})\) completions, with zero when
either side is empty. In fact if \(e_i\) are the degrees on the first
side, \(\sum_i\binom{e_i}{2}\le\binom{t}{2}\) since each pair of right
vertices has at most one common left neighbour. Cauchy–Schwarz bounds
the square of the edge count by \(s\sum_i e_i^2\). This estimate
improves the local product when both lists have enough points in the
same small block. The number of occupied blocks across varying
rectangles and the incidences in blocks with only one completion
remain uncontrolled at a scale that would give exclusion.

## A uniform target using nonzero integer errors

Reflect both axes of a sorted table so that \(A\) always denotes the
largest root. Label the shell by \(H^3\le m<(2H)^3\). This orientation
keeps the phase root \(x_m=m^{1/3}\) in \([H,2H)\) regardless of how
small the shortest anchor is. In the original ordering the candidate
set is exactly the eight-root set obtained by leaving the bottom
right entry untested. The surviving upper-left rectangle and its two
gap divisor choices give \(M_H=O_\eta(H^{4/3+\eta})\), using the
off-line Fermat cubic estimate from the counting note. In a critical
cusp where the first two rows, or the first two columns, have all six
roots at most \(T\), the same anchor lies in that small block. The
divisor reconstruction then gives
\(M_{H,T}=O_\eta(T^{4/3+\eta})\) for the eight-root candidates. In the
comparable region use the whole-box bound. These statements also hold
on arbitrary subsets of the candidate set. [Eight-root count](WholeSquareRarityCount.md) · [Critical cusp strata](WholeSquareRarityCuspCount.md)

Let \(S\) be any one of these geometric strata, \(M=|S|\), and
\(K\ge1\) an integer. With \(e(x)=\exp(2\pi i x)\), put
\[
 \mathcal E_S(K)=
 \left[2\sum_{j=1}^{K-1}(K-j)\operatorname{Re}
       \sum_{s\in S}e(j x_{m_s})\right]_+ .
\]
The unnormalised Fejér kernel \(\bigl|\sum_{j=0}^{K-1} e(jx_m)\bigr|^2\)
is nonnegative and equals \(K^2\) at a cube. Its diagonal is \(K\).
Therefore the exact completion count satisfies
\[
 N_S\le \frac{M}{K}+\frac{\mathcal E_S(K)}{K^2}.
\]
The identity retains all multiplicities and all off-diagonal frequencies.
For example choose \(K=\lceil H^{3/2}\rceil\). A sufficient quantitative
input is \(\mathcal E_S(K)=O_\eta(M K H^\eta)\), with constants uniform
over the height shells and, if used, the cusp strata. The resulting
whole-shell bound is \(O_\eta(H^{-1/6+\eta})\) after absorbing the
arbitrarily small losses. The same proof works for
\(K=\lceil H^\beta\rceil\) with \(4/3<\beta<2\). With a cap \(T\le H^\theta\)
in either cusp it suffices to take \(\beta>4\theta/3\) with \(0<\beta<2\).
A disjoint dyadic stratification within either cusp can use the same
\(K=\lceil H^{3/2}\rceil\). The bounds \(T^{4/3+\eta}\) sum geometrically
as \(T\) decreases. Integer counts below one on sufficiently large
shells give a height cutoff for primitive grids. This conclusion requires
uniform constants and a starting height in the spectral input.

The discrepancy tests nonzero errors at the same scale in every stratum.
If \(n\in[H,2H)\) is an integer and
\[
 0<|m_s-n^3|\le H^2/(2K),
\]
then factorising the difference of the cubes gives
\(|x_{m_s}-n|\le 1/(6K)\). Every cosine in the kernel after subtracting
the integer \(n\) is then at least \(1/2\). Each such candidate spends at
least \(K^2/4\) of the budget, so their number together with the exact
hits is at most \(4(M/K+\mathcal E_S(K)/K^2)\). At \(\beta=3/2\) the
integer error window has width of order \(H^{1/2}\) even in the cusp.
As a controlled model, one copy of each \(m=n^3+1\) for
\(n=H,\ldots,2H-1\) gives no exact cube and has \(M=H\), but forces
\(\mathcal E_S(K)\ge H(K^2/4-K)\). These model values
illustrate the size of the required error estimate. The arithmetic
problem is to control the phases on the actual divisor lists.
Unlike the existing cubic-character moment over split primes, this
input uses the real cube-root phases and detects a specified window of
integer value errors without taking a cube class or detecting exact
cubes first. [Modular moment](WholeSquareRarityCount.md)

## Stability of the interval obstruction under a nonzero error

The local graph estimate also controls the close candidates just described.
Use unrounded roots \(f(B,D)=(B^3+D^3-X)^{1/3}\). If all four corners
are in the maximum shell then their enclosing rectangle has
\(H\le f<2H\), by monotonicity. The exact mixed derivative is
\(-2B^2D^2/f^5\). For the mixed difference
\(\delta=(b-a)-(d-c)\), integrating twice gives
\[
 \frac{2B_0^2D_0^2}{(2H)^5}\,\Delta B\,\Delta D
 \le\delta\le
 \frac{2B_1^2D_1^2}{H^5}\,\Delta B\,\Delta D.
\]
If all four corners have integer value errors at most \(H^2/(2K)\)
against integers in \([H,2H)\), rounding changes their mixed difference
by at most \(2/(3K)\). Whenever
\(2/(3K)<\delta<1-2/(3K)\), the rounded mixed difference cannot be
an integer.

- If \(B,D\ge\lambda H\) for fixed \(\lambda>0\), the lower bound is
  at least \(\lambda^4/(16H)\) because the free roots are distinct
  integers in each list. The upper bound is at most \(1/2\) if the
  widths have product at most \(H/64\). Thus these blocks have no
  four close corners for \(K=\lceil H^{3/2}\rceil\) and sufficiently
  large \(H\).
- In a small-two-row cusp take the dyadic cap \(T/2\le B\le T\le H/2\).
  In the reflected orientation \(B\) is the largest root of the small
  two rows. The additive equations imply \(D^3\ge H^3-T^3\) and
  \(E^3\ge H^3-2T^3\), where \(g=D^3-E^3=X-Y>0\) is fixed on the
  residual rectangle and satisfies \(g\le T^3\). On the second divisor
  list \(t(D)=D-(D^3-g)^{1/3}\) is a positive integer step. It is
  strictly decreasing, and on an interval between two choices
  \(D,E\ge H/2\). There,
  \[
   |t'(D)|=\frac{(D-E)(D+E)}{E^2}\le\frac{64g}{3H^3}.
  \]
  The steps differ by at least one, so \(\Delta D\ge 3H^3/(64T^3)\).
  Substitution in the mixed lower bound gives
  \(\delta\ge3/(16384T)\). The upper bound is at most
  \(8T^2\Delta B\Delta D/H^3\). Width product at most \(H^3/(16T^2)\)
  makes it at most \(1/2\). Again \(K=\lceil H^{3/2}\rceil\) excludes
  four close corners for sufficiently large \(H\), uniformly in \(T\).
  Transposition gives the small-two-column bound.

The split at \(\lambda=1/2\) covers every candidate because a small
\(B\) bounds the two rows and a small \(D\) bounds the two columns.
Both cannot be below \(H/2\) since \(m=B^3+D^3-X\ge H^3\).
The same graph bound applies to each of the indicated blocks with
close candidates as edges. It does not bound the contribution of
single-edge blocks across varying residual rectangles or the kernel
scores outside the close window. These are parts of the global
discrepancy estimate.

## Verification

Lean checks the reconstruction, the divisor parametrization identities,
the exact mixed error, the single-corner and four-completion spacings,
the perturbative exclusion after rounding, the value-to-root error bound,
the Fejér expansion and its diagonal, the phase credit and the finite
counting implication. The derivative estimates, graph counts, application
of the existing sparse candidate count and power asymptotics are written
deductions. The spectral estimate on the actual candidate set is the
outstanding input.
[Lean](../lean/WholeSquareRarityFreeAnchors.lean) · [Pinned audit](../evidence/WholeSquareRarityFreeAnchors.kernel.log)
