# Escape through directions and numerator primes

For a full sorted primitive grid let \(A\) be the gcd of the absolute
reduced numerators of the two physical negative spectral cards. A
parity is available when its three cubed scores \(A_i\) are distinct.
In their existing order set
\[
 r_e=\frac{A_2-A_0}{A_1-A_0}=\frac{a_e}{b_e},\quad
 H_e=\max(|a_e|,b_e),\quad
 M_e=|a_e|b_e|a_e-b_e|.
\]
Write the fraction in lowest terms with \(b_e>0\). Let \(P_e\) be the
largest prime of \(A\) outside the primes of that direction, and use
\(P_e=0\) if the remaining support is empty. The primes of the
direction are the prime divisors of \(M_e\). Define
\[
 E(g)=\min_{e\text{ available}}\max(H_e,P_e).
\]
On either tie the opposite parity supplies this value. The exclusion of
the double tie, and the identification of both single ties in this
definition, are checked on actual candidates.
[Lean](../lean/WholeSquareSpectralEscape.lean) · [Double-tie input](../lean/WholeSquareBalancedTrace.lean)

## Exact escape criterion and explicit class height

For separate fixed thresholds \(H,P\), there are finitely many
primitive grids with an available parity satisfying \(H_e\le H\) and
\(P_e\le P\). Enumerate the fractions of height at most \(H\), retaining
only \(r\ne0,1\), and use the triples \((0,1,r)\). A prime in \(A\) lies
in the support of the chosen direction or among the primes at most
\(P\). The union across this finite direction menu is a common prime
set for the one-direction support theorem.

Consequently, a family of candidate grids is finite exactly when
\(E(g)\) is bounded on the family. It is infinite exactly when for every
\(N\) a member has \(E(g)>N\). A sequence of candidates leaves every
finite subfamily eventually exactly when \(E(g)\to+\infty\). This
applies in particular to sequences of mutually distinct grids.
The formal equivalences use the previously stated geometric inputs
of the one-direction theorem. The reverse implication from finiteness
to boundedness uses only the finiteness of the image in \(\mathbb N\).
[Full-grid support theorem](../lean/WholeSquareSpectralOneDirectionSupport.lean) · [Geometric inputs](WholeSquareSpectralOneDirection.md)

For a chosen available side and thresholds \(H,P\), put
\(P\#=\prod_{p\le P,\ p\text{ prime}}p\). There is a positive integer
\(d\) with \(\Delta=d t^3\), \(t\in\mathbb Q^\times\), and
\[
                     d\le (2H^3 P\#)^2.
\]
Indeed a prime in the representative is at most \(P\) or divides
\(M_e\). The representative divides \((M_eP\#)^2\), and
\(M_e\le H^2(2H)\). This bounds the positive representative of the
class, equivalently its multiplicative rational height. The root
height of a full grid remains outside this estimate.
[Representative construction and bound](../lean/WholeSquareSpectralEscape.lean)

## A balance across both parities

For a finite set \(S\), write \(\ell_S(n)=\sum_{p\mid n,\ p\notin S}\log p\)
for a positive integer \(n\). Let \(M_*=\gcd(M_+,M_-)\) when both
parities are available, and take \(M_*\) from the unique available
side on a tie. Every prime of nonzero cubic digit of \(\Delta\) outside
the support of \(A\) divides \(M_e\) for **each** available side. This
follows by applying the same physical prime theorem to each side.
Thus, for \(d\) the positive cube-free representative of \(\Delta\),
\[
 \sum_{p\notin S}v_p(d)\log p
 \le 2\ell_S(A)+2\!!
       \sum_{\substack{p\notin S,\ p\mid M_*\\p\nmid A}}\log p .
\]
In particular it is the intersection of the directional supports that
can contribute outside the common numerator.
[Physical prime theorem](../lean/WholeSquareSpectralOneDirectionSupport.lean)

### The Vandermonde ratio

When both Vandermondes are nonzero put \(R=V_{\rm odd}/V_{\rm even}\).
For a prime of nonzero cubic digit of \(\Delta\) outside a chosen
distinct direction, the deep collision theorem gives common gap
depth \(h\) and invariant depth \(j>3h\), after removing the shared
score content at \(p\). After translating by one reference cube and
dividing by \(p^h\), the triples are integral and have the same three
distinct residues. Their Vandermondes are units with equal squares
modulo \(p\). Both common scaling factors cancel in \(R\). Hence
\[
                  p\mid \operatorname{num}(R^2-1).
\]
This implication and its composition with the full-grid
one-direction theorem are checked in Lean. In the case \(R^2\ne1\),
a finite support for this numerator replaces the support for \(A\)
in that theorem. The joint support of
\(\gcd(A,|\operatorname{num}(R^2-1)|)\) also suffices, since the local
argument puts every required prime in both factors. On either tie
there is no nonzero cubic digit outside the available direction,
because the deep conclusion would make both Vandermondes nonzero.
[Physical reduction and transfer](../lean/WholeSquareSpectralOneDirectionSupport.lean)

The monic polynomials of the two translated and scaled triples
differ by \(J(A_0+p^hT)/p^{3h}\), up to interchanging sides. All its
coefficients are divisible by \(p^{j-3h}\). Their discriminants are
polynomials with integer coefficients in the monic coefficients, so
the congruence lifts to that full depth. Thus
\(v_p(R^2-1)\ge j-3h\) when the left side is defined and nonzero.
For any collection \(\mathcal F\) of such fresh primes this gives the
weighted bound
\[
 \sum_{p\in\mathcal F}(j_p-3h_p)\log p
 \le \log\left|\operatorname{num}(R^2-1)\right|.
\]
This bound depends on the numerator of the Vandermonde ratio.
The kernel transfer uses the first residue level. The exact equality
\(R^2=1\) calls for the separate equal-Vandermonde fibre result.

### The two noncube conditions

On an available side the signed Vandermonde \(V_e\) has cubic class
\([r_e(1-r_e)]_3\), since the factor from the affine scale is a cube.
The noncubeness of \(K_e=4\Delta V_e\) excludes one cubic class of
\(\Delta\) per available side. At primes outside 2 and both directional
supports, the two noncubeness tests read the same cubic digit of
\(\Delta\). They therefore supply no separate constraint at these
shared primes. [Two physical noncube tests](WholeSquareParityMordell.md)

The following simultaneous local family tests whether these
conditions alone bound the sum of fresh numerator primes. Take any
fixed finite set \(S\) and put \(L=\prod_{q\in S}q^3\). Select any nonempty
finite collection of fresh primes \(p>10L+1\) congruent to \(2\bmod3\),
and let \(M\) be their product. Use the positive additive table of
integer cube values with base 1, vertical adjacent gaps \(LM,L\), and
horizontal gaps \(4L,5L\). The values are distinct since \(M>9\).
At old primes every entry is \(1\bmod q^3\), so all nine roots exist
locally by Hensel at 1, including at 3. At each fresh prime the first
two rows coincide and the six possible residues lie in the integers
from 1 through \(10L+1\). They are units, and cubing is bijective on
the residue field, so all nine local cube roots exist there as well.

At any of the fresh primes the cubed odd scores reduce to
\[
 x=(1+4L)(1+10L),\quad
 y=(1+9L)(1+5L),\quad
 z=(1+9L)(1+4L)(1+L).
\]
The even triple is a permutation of this triple because the first two
rows coincide. The three differences \(z-x,z-y,y-x\) are
\(9L^2(1+4L),4L^2(1+9L),5L^2\), all units. The axial product is
\(180L^6M(M+1)\). Hence \(v_p(\Delta)=v_p(A)=1\), while the two
Vandermondes are units. Both \(K_e\) have digit one there, and both
direction supports omit the prime. The sum of fresh numerator
logarithms is at least \(\log M\) and is unbounded on these
simultaneous local controls. The construction imposes local cube roots
at a prescribed finite set of places. A global bound for rational
nine-root grids requires an additional argument.
[Specializations checked in Lean](../lean/WholeSquareSpectralEscape.lean)
