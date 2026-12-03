# Coupled determinant digits at a complete unit collision

Let \(g\) be a positive, strictly sorted integer \(3\times3\) grid of nine distinct roots with additive cubes. Write \(D=\det g\), let \(\Delta\) be the product of its six positive axial cube gaps, and let \(K=m_{00}m_{11}-m_{01}m_{10}\), where \(m_{ij}=g_{i,j+1}+g_{i+1,j}-g_{ij}-g_{i+1,j+1}\) for \(0\le i,j<2\).

For every prime \(p\ne3\), every integer \(r\) prime to \(p\), every \(k\ge1\) such that \(g_{ij}\equiv r\bmod p^k\) for all nine entries, and every \(n\ge0\) with \(p^n\mid\Delta\), the theorem `common_residue_powers` gives
\[
  27r^{15}D\equiv\Delta,\qquad
  243r^{16}K\equiv5\Delta,\qquad
  5D-9rK\equiv0 \pmod{p^{n+k}}.
\]
At \(k=1,\ n=v_p(\Delta)\), `minor_exact` gives \(v_p(K)=v_p(\Delta)+v_p(5)\). This includes \(p=2\) and split primes under the stated common-root hypothesis. [Grid theorems](../lean/WholeSquareCoupledDigit.lean)

**The extra digit at five.** A unit collision modulo 5 already gives the second and third congruences modulo \(5^{n+2}\). The second congruence determines \(v_5(K)=n+1\) at \(n=v_5(\Delta)\), since \(243r^{16}\) is a unit. On a primitive grid, divisibility of each of the six gaps by five suffices. Additivity makes all cubes congruent, primitivity forces a unit at the base, and cubing is injective modulo five. The declarations are `five_second_digit`, `five_coupled_second_digit` and `five_complete`. [Proof](../lean/WholeSquareCoupledDigit.lean)

The proof evaluates a power \((1+x+y)^e\) on the scaled axial cube offsets in the Newton basis. Both Vandermonde factors split off exactly. The mixed-minor quotient \(q\) is the determinant of the lower-right \(2\times2\) Newton coefficient matrix. At zero offsets it satisfies \(4q=-e^2(e-1)^2(e-2)\) over the integers. Taking \(3e=1+2L\) with sufficiently divisible \(L\) gives \(243q\equiv5\bmod p^k\), including at two. At five the proof computes the Newton coefficients modulo 25 at arbitrary offsets \(5a_i,5b_j\). Quadratic offset terms vanish. In the \((2,2)\) entry the linear coefficient includes \(5\binom{5}{2}=50\), and the other linear contributions to the cofactor vanish at \(e\equiv17\bmod25\). This yields \(243q\equiv5\bmod25\). [Newton calculation](../lean/WholeSquareCoupledDigitJet.lean)

The local congruences apply wherever the common unit root hypothesis holds. An absolute bound on primitive height would also require control over grids outside these collisions or a global argument forcing enough such local factors. The pinned build, source hashes and axiom checks are recorded in the [kernel log](../evidence/WholeSquareCoupledDigit_kernel.log).
