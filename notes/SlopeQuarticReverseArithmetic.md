# Arithmetic of the marked invariant for cube grids

For a compatible pair of ordinary slopes \(q,r\), let \(J=jMark(q,r)\) as in
[SlopeQuarticReverseModuli.md](SlopeQuarticReverseModuli.md). Write the slopes
in coordinates \([M:N]\) and \([U:V]\). For example take
\(M=x_1-x_0,\ N=x_2-x_0\) for the first row of roots. Define
\[
\begin{aligned}
 C(M,N)&=MN(2M^2-3MN+2N^2),\\
 D(M,N)&=4[MN(N-M)]^2(M^2-MN+N^2),\\
 F(M,N,U,V)&=(MV)^4+(UN)^4-2C(M,N)C(U,V).
\end{aligned}
\]
Then \(J=F^2/(4D(M,N)D(U,V))\). Each coordinate pair can be scaled
independently. Simultaneously reflecting or inverting both slopes also leaves
\(J\) unchanged. [Homogeneous identities](../lean/SlopeQuarticReverseArithmetic.lean)

## The real window

On \(0<q<r<1,\ r^3<q\), one has \(0<J<1\). This written argument uses the
kernel-checked identities `pair_resultant` and `inverse_disc` and the
collision exclusion `common_branch`. In the reciprocal coordinate
\(\ell=1/k\) the quadratic is \(P_q(\ell)=(\ell-m_q)^2-d_q\). Its two roots
\(L_q<U_q\) are positive because \(P_q(q)<0\) and their product is \(q^4\).
The identities \(P_q(q)=-3q^2(1-q)^2\) and
\(P_q(q^3)=-3q^4(1-q)^2\) give \(L_q<q^3<q<U_q\).
Both endpoint functions are continuous, positive and extend to zero at \(q=0\).
Two lower endpoints cannot coincide since their common reciprocal would be
greater than \(1/q^3\) and could not be less than \(1/q\) as required by
`common_branch` for the smaller slope \(q\). Two upper endpoints cannot coincide
since their common reciprocal would be less than \(1/r\) and could not exceed
\(1/r^3\) for the larger slope \(r\). Continuous injective functions on an
interval are strictly monotone. The window now gives
\(L_q<L_r<r^3<q<U_q<U_r\), and hence \(P_r(L_q)P_r(U_q)<0\).
By `pair_resultant`, this means \(J<1\). Positivity follows from the
denominator being positive and `compatible_j` excluding zero. Thus
\(\max(|\operatorname{num}(J)|,\operatorname{den}(J))\) is the reduced
denominator on every positive grid pair.
[Quadratic identities](../lean/SlopeQuarticReverseModuli.lean) · [Branch exclusion](../lean/SlopeQuarticReverseBranches.lean)

## The same split prime on all six pairs

Fix a prime \(p\equiv1\bmod3\) and \(s>0\). Set
\[
 Y_{ij}=1+p^s(A_i+B_j),\qquad A=(0,16,64),\qquad B=(0,1,4).
\]
These nine positive, distinct integers obey the four additive rectangle
equations. Both digit sets have no nonconstant three-term arithmetic
progression. Indeed an arithmetic progression in \(A_i+B_j\) first gives
one in \(B_j\) by reducing its relation modulo \(16\), since the absolute
value of the low-digit combination is at most \(8\). It then gives one in
\(A_i\). All six axial cube gaps have valuation \(s\). The first-gap to
outer-gap ratio is \(1/4\) on both axes, so the normalized cube-gap marks
\(0,1/4,1,\infty\) have distinct reductions at every one of these primes.
For \(3\mid s\), scaling the roots by \(p^{-s/3}\) even fixes the absolute
cube gaps. The rescaled cubes are \(p^{-s}+A_i+B_j\), so the bad invariant
can also be seen at points approaching infinity in those fixed shift
models.

Choose roots in \(\mathbb Z_p^\times\) by Hensel with residue array
\[
 \begin{pmatrix}1&1&\zeta\\ \zeta&1&1\\1&\zeta&1\end{pmatrix},
 \qquad\zeta^3=1,\quad \zeta\ne1 .
\]
Each prescribed cube is \(1\bmod p\) and each derivative \(3x^2\) is a unit.
On each row or column the unique agreeing pair of roots has residue \(1\), so
its difference has order \(s\) by factoring the cube difference. The other
two root differences are units. In row order the slopes reduce to \(0,1,\infty\),
and in column order to \(\infty,0,1\).

At each mark the binary norm in \(D\) reduces to the nonzero amplitude
squared. For two distinct marks the reduction of \(F\) equals the product
of the two amplitudes to the fourth powers. Both factors \(D\) have valuation
\(2s\) and all six invariants have \(v_p(J)=-4s\).
For a pair with different marked reductions and contact orders \(s,t\),
the formula is \(v_p(J)=-2(s+t)\).
`split_grid`, `valuation_of_distinct_contacts` and
`split_all_pair_denominators` check the local construction and the valuation.
`rational_order_of_distinct_contacts` identifies the same order for slopes
from integer root differences satisfying the phase conditions.
[Local proofs](../lean/SlopeQuarticReverseArithmeticLocal.lean)

In the written CRT extension, prescribe any finite set of split primes
with independent contact orders. At each one keep the construction modulo
\(p^{s+1}\). At any other finite place preserve a prescribed integral local
nine-cube point with nonzero values to sufficiently high precision. For
example take the pivot \(1\) and the four gaps \(0\bmod \ell\) for
\(\ell\ne3,p\), and use modulus \(27\) at \(3\). A \(3\)-adic unit congruent
to \(1\bmod27\) is a cube by Hensel at \(1\). Cube roots of nonzero values
persist under sufficiently small perturbations.

Apply CRT to the pivot and four gaps. Increase the four gaps by a common
multiple of the modulus times \((1,4,16,64)\) in axis order. The leading
coefficients of the nine cube values are the digits \(A_i+B_j\), so for a
sufficiently large multiple all values are sorted on each axis, positive,
distinct and free of nonconstant three-term arithmetic progressions. The
prescribed local phase patterns and contact orders persist.

Each of the six local denominator exponents can therefore be arbitrarily
large at one prescribed split prime, even when the additive values pass
the extra finite local tests above. Selecting the best pair or taking a
gcd across both axes does not cap that contribution. The construction is
local. Global rational cube roots would require a further argument.

## A nonsplit bound for rational cube grids

The two slopes of any pair of positive rows with the same cube gaps have
synchronized \(p\)-adic directions at every nonsplit prime.
`SlopeNonsplitDenominators.row_bounds` applies even when some roots are
nonunits. For each of \(q\) and \(1-q\), the valuation of its associated
cube-gap ratio has the same sign as the valuation of the slope or its
complement, and its magnitude is between one and three times as large.
The same cube-gap ratios apply to \(r\). Thus a marked direction is shared
and, after one simultaneous reflection or inversion, its two contact orders
\(s,t\) satisfy \(s\le3t,\ t\le3s\). Both complements are units in that chart.
If there is no marked direction, take \(s=t=0\).

In that chart the three terms of \(F(q,1,r,1)\) have orders at least
\(4s,4t,s+t\). The binary norm at an integral slope is a unit at inert
primes, by the irreducibility of the Eisenstein norm on primitive
coordinates. At \(3\) it has order at most one since
\(4(q^2-q+1)=(2q-1)^2+3\) and the two terms have different orders unless the
first vanishes. The theorem `nonsplit_grid_order` then gives
\[
 v_p(J)\ge -3v_p(4)-2\mathbf1_{p=3}\quad (p\not\equiv1\bmod3).
\]
The nonsplit part of the denominator divides \(2^6 3^2\).
This bound holds on either axis for all pairs. The factor supported on
split primes, including their full exponents, is the remaining quantity to
bound for at least one pair of every primitive rational grid.
[Same-gap order bounds](../lean/SlopeNonsplitDenominators.lean) · [Marked invariant order](../lean/SlopeQuarticReverseArithmeticNonsplit.lean)

If every primitive grid has some pair on either axis whose split part
is at most \(B\), its denominator is at most \(576B\). Then
`finite_of_den_cap` uses that one denominator cap, the written real
argument `MarkedWindow`, and the three geometric inputs
`LevelFiniteness`, `PairFiniteness` and `ShiftFiniteness`. The external
proofs of those inputs use Faltings, so this implication is ineffective.
[Denominator criterion](../lean/SlopeQuarticReverseArithmeticMenu.lean) · [Geometry](SlopeQuarticReverseModuli.md)

The four Lean modules were checked in the original environment with Lean 4.33.1 and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The transcript records source hashes and axiom dependencies.
[Kernel transcript](../evidence/SlopeQuarticReverseArithmetic.kernel.log)
