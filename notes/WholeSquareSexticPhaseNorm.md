# A common Eisenstein norm for all three-phase primes

Let \(g\) be a sorted primitive positive integer root grid,
and \(Z=g_{22}\). Write \(d_i,e_j\) for the full contents of
its rows and columns. Put \(C_\Pi=\prod_i d_i\prod_j e_j\).
The cell factorization is
\[
                        g_{ij}=d_i e_j x_{ij},\qquad x_{ij}\in\mathbb Z_{>0}.
\]
It uses the coprimality of intersecting line contents, which
follows from primitivity and the nine cube equations.
[Cell factorization](../lean/WholeSquarePhysicalScale.lean)

## One fixed form for both axes

For a grid \(x\), let \(E(x)\) and \(F(x)\) be the sums of
the three even and the three odd permutation products.
Take a primitive cube root of unity \(\zeta\). The exponents
\(\sum_i i\sigma(i)\), modulo three, are two on the even
permutations and one on the odd permutations. Thus
\[
\begin{aligned}
 P_\zeta(x)&=\det(\zeta^{ij}x_{ij})=\zeta^2 E(x)-\zeta F(x),\\
 H(x)&=P_\zeta(x)P_{\zeta^2}(x)=E(x)^2+E(x)F(x)+F(x)^2.
\end{aligned}
\]
The product is a nonzero positive integer on a positive
grid. Its degree is six in the physical roots. Each
monomial in \(E(g)\) and \(F(g)\) uses every row content
and every column content once. Therefore
\[
                    H(g)=C_\Pi^2 H(x),\qquad
                    0<H(g)\le27Z^6 .
\]
This gives the content saving before any estimates for
the signed Runge minors.
[Conjugate determinant, factorization and height](../lean/WholeSquareSexticPhaseNorm.lean)

Fix \(p^k\) in the shared overlap of an active horizontal line.
For its two complementary rows \(u,v\), the three ratios
\(\rho_j=x_{vj}/x_{uj}\) are units whose cubes are equal
modulo \(p^{3k}\). To see this, first clear their physical
depths \(0,f\) in the complementary rows. The common raw
cube steps are divisible by \(p^{3(k+f)}\), since that is
the depth of the marked row's cubed scale. Thus the
normalized cubes are separately constant modulo \(p^{3k}\).
Passing from the depth-normalized roots to the integer
cores removes column factors and row factors that are
units at \(p\). Column factors cancel in each ratio and
each row factor is constant in \(j\).

If the three relative phases differ modulo \(p\), all the
differences \(\rho_j-\rho_l\) are units modulo \(p^{3k}\).
Factoring their equal cubes and subtracting the quadratic
factors gives
\[
       \rho_0+\rho_1+\rho_2=0,\qquad
       \rho_j=c\zeta^j \pmod{p^{3k}}
\]
for a unit \(c\) and a primitive cube root \(\zeta\) in that
residue ring. In fact \(\zeta=\rho_1/\rho_0\) has cube one
and \(\zeta-1\) is a unit. The quadratic relation for
\(\zeta\) then gives the formula at \(j=2\).

Since \(u\ne v\) in \(\{0,1,2\}\), one of \(s=1,2\)
satisfies \(1+s(v-u)\equiv0\bmod3\). The two complementary
rows of \((\zeta^{sij}x_{ij})\) are proportional at the
full cube depth. This gives
\(p^{3k}\mid H(x)\). The same fixed twist handles a
vertical prime because \(ij=ji\). The full three-phase
part \(J\), including the part credited by the ordinary
mixed minor, therefore satisfies
\[
                           J^3 C_\Pi^2\mid H(g).
\]
The degree counts the conjugate product once for both
axes, even when the primes are assigned to different
marked lines.
[Core congruences and local credit](../lean/WholeSquareSexticCorePhase.lean) · [Global three-phase part](../lean/WholeSquareSexticMatchParts.lean)

## What the degree supplies to the averaged inequality

Let \(J=J_BJ_0\), with \(J_B\) the part also credited
by the weighted mixed minor. Use the other notation of
the nine-crossing bound, including
\(R=O^4(B/J_B)WW_O\). Then
\[
 16(A_*R)^2 Z^{32}<3^{20}K_\Pi^2 S_\Pi J_0^2,\qquad
 J_0^3 C_\Pi^2\le27Z^6 .
\]
Cubing the first inequality and squaring the second
eliminates \(J_0\) with integer exponents:
\[
          4096(A_*R)^6 C_\Pi^4 Z^{84}<3^{66}K_\Pi^6S_\Pi^3 .
\]
A cap \(K_\Pi^6 S_\Pi^3\le C (A_*R)^6 C_\Pi^4 Z^{83}\)
would give \(4096Z<3^{66}C\). The full norm estimate
also permits the factor \(J_B^6\) on the left.
[Nine-crossing argument](WholeSquareSexticPrivateCredit.md#quantifiers-for-the-choice-of-marking) · [Weighted bound](WholeSquareSexticMixedCredit.md) · [Exponent calculation](../lean/WholeSquareSexticPhaseNorm.lean)

If the same full norm estimate is used before the mixed-minor
substitution, the inequality
\(A_*^2 Z^{36}<3^{18}K_\Pi^2 S_\Pi J^2\)
gives \(A_*^6 C_\Pi^4 Z^{96}<3^{60}K_\Pi^6 S_\Pi^3\).
For this norm alone the latter implies the combined
inequality with \(J_B^6\), since \(4RJ_B<3Z^2\).
A further use of the mixed minor would need a joint
saving beyond applying the two size estimates separately.

The grade of the norm suffices to remove the phase
factor from the inequality. The size of the reduced
gap and signed-minor scores is the remaining issue. If
all roots are at least \(cZ\) for a fixed \(c>0\), then
\(H(g)\ge27c^6 Z^6\). The sixth power is therefore exact
for this norm in that range. The magnitude of its
divisor \(J^3C_\Pi^2\) can be smaller.
For example \(S_\ell=K_\ell^9 R_\ell(D)^3R_\ell(V)\),
where each residual ratio is at most \(d_\ell^3\).
Writing \(H_h,H_v\) for the raw outer cube gaps gives
\(K_\Pi=(H_hH_v)^3/C_\Pi^3\). The resulting elementary
upper bound on \(K_\Pi^6S_\Pi^3\) is
\((H_hH_v)^{99}/C_\Pi^{63}\), which gives no uniform
cap of the required degree. This comparison concerns
the available estimates and leaves the integer-grid
inequality open.

The earlier face norms have a different role.
After canceling the pivot, their common gcd satisfies
\(\det(g)\,\mathrm{normCommon}=\Delta\,\mathrm{minorCommon}\).
The corresponding full remainder identity recovers the
ordinary root determinant credit. The twist above evaluates
one fixed pair of conjugate determinants to carry a
different specified set of prime powers. The literature
reports on truncated heights, generalized Fermat covers and
fixed-sum incidences supply no uniform bound on the actual
Runge score product in this comparison.
[Face norm cancellation](../lean/WholeSquareFaceNormJoint.lean) · [Exact remainder identity](../lean/WholeSquareFaceNormJointResidual.lean) · [Literature audit](WholeSquareLiterature.md)

The local divisibility, phase count, and both averaged bounds
were checked in the original environment with Lean 4.33.1 through the shared
slot. The transcript includes the source hashes and axiom
output for the seven modules.
[Pinned kernel audit](../evidence/WholeSquareSexticWeightedAverage.kernel.log)
