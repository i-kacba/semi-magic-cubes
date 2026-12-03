# The six axial phase kernels and their endpoint contents

Work with a sorted positive additive cube grid. For each of its six gaps \(D\), read its three parallel pairs \((a_i,b_i)\). Put \(c_i=\gcd(a_i,b_i)\), \(s_i=b_i-a_i\), and \(Q_i=a_i^2+a_ib_i+b_i^2=D/s_i\). The gcd of the three physical norms is exactly
\[
 G=\gcd_i Q_i=\frac{D}{\operatorname{lcm}_i s_i}.
\]
This follows by taking the minimum norm depth or equivalently the maximum step depth. It is the same gap-wise norm gcd used by the earlier numerator budget. The lcm identity for the three line **gap contents** in the reversed norm chart concerns a different set of divisors. [Exact gap-wise identity](../lean/WholeSquareBiaxialPhaseDefect.lean) · [Earlier numerator bookkeeping](WholeSquareNumeratorNormMedian.md) · [Reversed line contents](WholeSquareNormGapLcm.md)

## Reading actual valuation rows

At a split prime, fix one root of \(z^2+z+1\) in \(\mathbb Z_p\). Write \(e=v_p(D)\) and \(m_i=v_p(c_i)\). Divide the \(i\)-th pair by \(p^{m_i}\) before comparing the two endpoints modulo \(p\). If its normalized cube gap has positive depth, one of the three linear factors carries the whole depth \(e-3m_i\). Define \(\sigma_i=1,-1,0\) according as this is the \(z\)-factor, the \(z^2\)-factor or the ordinary factor. If there is no nontrivial residue match, use zero. Thus
\[
 v_\pi(\phi_i)=(e-3m_i)\sigma_i,\qquad
 v_p(Q_i)=\begin{cases} e-m_i&\sigma_i\ne0,\\2m_i&\sigma_i=0.\end{cases}
\]
The p-adic Lean proof identifies the valuation of the actual quotient and the parity of the normalized entry with the vanishing of the normalized quadratic norm. Restoring the content cancels it out of the phase and adds \(3m_i\) to the cube-gap valuation. At inert primes \(v_p(Q_i)=2m_i\), and at \(3\) it is \(2m_i+\epsilon_i\), with \(\epsilon_i\in\{0,1\}\). [Actual p-adic readout and scale transfer](../lean/WholeSquareBiaxialPhaseDefect.lean) · [Inert and ramified factor allocation](WholeSquareBiaxialLinearIndex.md#from-physical-gaps-to-linear-factors)

When every \(c_i=1\), the common row scale is the single depth \(e\). Reduction of the normalized row modulo \(2\) is the binary support row for the unramified parts of the three norms. The earlier arithmetic test excludes a zero column, equal columns and a zero sum of all three columns. The extended Lean rank proof chooses three rows giving an odd determinant, transfers that determinant to \(\mathbb Q\), and uses nonzero row scales to conclude injectivity for the original valuation matrix. The older integral-twist support result gives the underlying three-prime incidence. [Arithmetic support and phase examples](WholeSquareParallelPhaseRank.md) · [Three-prime support in the integral-twist chart](WholeSquareIntegralTwist.md#what-integrality-forces) · [Binary minor and rational rank](../lean/WholeSquareBiaxialPhaseDefect.lean)

For arbitrary individual contents the phase values themselves are unchanged by division. The normalized depths \(e-3m_i\) can be different in the same row. Dividing by those numbers entry by entry can change its kernel. A rank-three block is guaranteed whenever its three contents agree. Dividing by their common value makes all three pairs individually primitive and preserves one shared reduced gap and all three phases. A rank defect in **every** block forces variation in the three pair contents for each of the six gaps. In particular every gap then has a cube divisor. Testing at a single prime cannot establish that all six gaps are covered this way. In the root-divisibility mask, two incident marked pairs on one axis complete the triangle by additivity of the cube values. Each axis thus has zero, one or three marked gaps. Both axes cannot have three at the same prime, since all nine cube values would then vanish modulo that prime. A single prime marks at most four of the six gaps. [Triangle completion and the single-prime obstruction](../lean/WholeSquareBiaxialPhaseDefect.lean)

At each positive prime-power threshold the zero mask also closes any three corners to the fourth. It is a union of disjoint complete rectangles in the graph on the three rows and columns. In a proper mask a rectangle with \(r\) rows and \(s\) columns has \(rs\) cells and \(rs(r+s-2)/2\) axial pairs. Since \(r+s\le5\), twice the number of marked pairs is at most three times the number of marked cells. Summing this certified inequality over the thresholds \(p^j\) gives the simultaneous content estimate
\[
 \left(\prod_{\text{18 axial pairs}} c_i\right)^2
 \ \mid\ 
 \left(\prod_{\text{9 cells}} g_{ij}\right)^3 .
\]
The Lean declaration sums the full prime depths, converts them to factorization orders of the two products, and applies to the standard primitive sorted-grid type. This accounts for both axes even at primes occurring on them simultaneously. The mask with two full parallel lines attains the density \(3/2\). [Global divisibility and grid wrapper](../lean/WholeSquareBiaxialPhaseDefect.lean)

## What a deficient block must pay

Let \(w=(w_0,w_1,w_2)\) be a primitive integral vector in the kernel of the three phase columns. Put
\[
 U_w=3\prod_i c_i^{\,3(|w_i|+1)}.
\]
At a split prime the exact row equality reads
\[
 e\,\sum_i\sigma_iw_i=3\sum_i m_i\sigma_iw_i .
\]
If the signed sum on the left is nonzero, its absolute value is at least one. Hence \(e\le3\sum_i|w_i|m_i\). This estimate uses the original depths. [Signed gap payment](../lean/WholeSquareBiaxialPhaseDefect.lean)

- If the number of odd \(w_i\) is odd, every split prime with all three \(\sigma_i\ne0\) has a nonzero signed sum. If one phase is inactive, that norm depth is \(2m_i\). Thus the minimum norm depth is bounded by the depth of \(U_w\) in either case. The inert and ramified formulas give the same assertion, with the factor \(3\) supplying the extra ramified digit. This gives
  \[
  G\mid U_w,\qquad D\le U_w s_0s_1s_2.
  \]
- If exactly two coefficients, say \(w_i,w_j\), are odd, a split prime present in precisely one of their normalized norms has a nonzero signed sum. When both are active, the norm-depth difference is \(m_j-m_i\). When both are inactive it is \(2(m_i-m_j)\). At the inert and ramified primes use the same formulas as above. Taking absolute differences gives
  \[
  \frac{s_i s_j}{\gcd(s_i,s_j)^2}
  =\frac{Q_i Q_j}{\gcd(Q_i,Q_j)^2}\ \mid\ U_w .
  \]
 
These are all parity cases for a primitive kernel vector. If all six gaps are deficient, let \(A_D\) be the charged gcd or reduced step product in the respective case. Then
\[
 \prod_{D\text{ on both axes}} A_D
 \ \mid\ 3^6\prod_{D,i}c_{D,i}^{\,3(|w_{D,i}|+1)} .
\] The products \(U_w\) depend on the exact integer kernel vectors. The elementary cofactor bound on their coefficients grows quadratically with the largest valuation depth. Even the exact common-endpoint mask bound on unweighted contents leaves that dependence. Neither the odd branch nor the even branch compares the charged quantity to the other axis in the direction required for a power cutoff. A proposed relation can be rejected by exhibiting a prime or a real size mismatch in its relevant divisibility test. [Odd and even depth bounds](../lean/WholeSquareBiaxialPhaseDefect.lean)

## Both axes can exhibit the defect on the entire gap support

Use the positive integer value table
\[
 X_{ij}=t+\delta(0,13,104)_i+\gamma(0,7,56)_j.
\]
Take \(223,373\) as the horizontal split primes and \(421,661\) as the vertical split primes. The constants 7 and 13 are unit cubes at all four places, as are 49 and 91. The corresponding cube classes of the six gaps are the existing control which meets the individual and cross-product positive-rank twist tests. Their cube classes stay fixed under independent cube scalings \(\gamma,\delta\). [Exact differences and residue certificate](../lean/WholeSquareBiaxialPhaseDefect.lean) · [Earlier twist tests](gap_product_ranks.md#a-rank-zero-subgroup-rules-out-an-index-three-extension)

Choose independently \(K_H,K_V>2\), each congruent to \(2\bmod3\). For the first prime on either axis prescribe gap depth \(e=Kn\), with \(n>0\) a multiple of \(3\), and set \(m=(K-2)n/3>0\). For the second prescribe \(e=3Kn'\), \(n'>0\), and set \(m=(K-1)n'\). Make \(\gamma\) and \(\delta\) from their own two prime powers at these prescribed depths, multiplied by a common cube \(M^3\). The prime divisors of \(M\) are the primes dividing the gap constants and any additional finite set where local cubeness is to be tested, with the four designated primes excluded. In particular \(\gamma,\delta\) are integral cubes, and each scale is a unit at the other axis's two primes.

At a horizontal prime impose \(t\equiv -13\delta+p^{3m}\pmod{p^{e+1}}\). This makes the three middle-row cube values equal to \(p^{3m}\) times units congruent to \(1\), while the top and bottom values reduce to \(-13\delta\) and \(91\delta\). These are unit cubes. The same prescription with \(-7\gamma\) at a vertical prime gives the transposed situation. Simple-root Hensel on the normalized units supplies the prescribed local roots after removing the content. The middle line uses the residue label progression \((1,\zeta,\zeta^2)\). A selected unit line takes its inverse progression. An unselected line takes constant labels. Set \(t\) close to \(1\) at the prime divisors of \(M\), making all nine cells unit cubes with ordinary residue labels. At \(3\), taking \(t\equiv1\bmod27\) and \(M\) divisible by \(3\) suffices. [Hensel lift with individual contents](../lean/WholeSquareBiaxialPhaseDefect.lean)

Use the order of parallel pairs (middle line, first line, last line).

- At the first prime on an axis select both unit lines. Up to the sign of the individual gap, its three exact phase valuations are \(n(2,-K,-K)\). All three unscaled norm exponents are positive. Their minimum is \(e-m=(2K+2)n/3\), which grows with \(n\).
- At the second select only the first unit line. The three valuations are \(3n'(1,-K,0)\), with the same gap sign convention. All perpendicular gaps at either prime are units, giving zero perpendicular phase valuations.
- Transposition supplies the other three matrices. Every gap has rank two over \(\mathbb Q\) at the four designated places. Its kernel is the line generated by \((K,1,1)\) for its axis. Choosing either parity of each \(K\) gives the two parity types independently. [Exact depth and kernel calculation](../lean/WholeSquareBiaxialPhaseDefect.lean)

All congruences are on the single integer \(t\), and CRT makes them simultaneous. The prime supports of the six exact gaps are wholly contained in the four designated places and the divisors of \(M\). At the latter the phase valuations vanish. At every outside prime the gaps are units, so any integral local root lift there has zero phase valuations as well. In this precise sense the six rank defects cannot be repaired by assigning further split valuations outside the tested support. The middle line at each designated prime supplies a nontrivial pair content for all three gaps of its axis. Distinct horizontal and vertical gap lengths cannot coincide, as a designated horizontal prime divides every horizontal gap and no vertical gap. Thus any sufficiently large positive choice of \(t\) gives ordered, distinct values. The value table is primitive because any common divisor would divide both axes' differences and would therefore be a prime divisor of \(M\), where \(t\) is a unit.

This is a commuting set of local lift conditions, including all places at which a valuation row can be nonzero and any prescribed finite set of further places. It leaves local solubility at the other places and a single global rational root lift open. In particular it leaves open a theorem forcing rank three on actual rational grids. A power-height or core cutoff still needs a global arithmetic input, such as a bound comparing the weighted content with the actual step lcm and ratios. Arbitrarily large \(K_H,K_V\) and common norm depths are compatible with the joint local data.

## The archimedean test on both axes

Choose \(\operatorname{Im}\zeta>0\). For \(0<a<b\), write
\[
 q=\log(b/a),\qquad \phi(a,b)=\exp(-i\theta),\qquad
 \alpha=\pi/3-\theta
        =F(q),\qquad
 F(q)=2\arctan\!\left(\frac{\tanh(q/2)}{\sqrt3}\right).
\]
Indeed \(\tan(\theta/2)=\sqrt3a/(2b+a)\), and subtracting the half angle from \(\pi/6\) gives \(\tan(\alpha/2)=(b-a)/(\sqrt3(b+a))\). In particular \(0<\alpha<\pi/3\), \(F'(q)=\sqrt3/(1+2\cosh q)>0\), and \(-1<F''(q)/F'(q)<0\) for \(q>0\). Along either axis the logarithmic endpoint ratios add exactly. Thus the outer angle deficit is strictly greater than either adjacent deficit and strictly less than their sum. The two paths across a rectangle likewise give the same total \(q\). These identities and inequalities hold throughout the real additive chamber. [Earlier exact rectangle coordinates](WholeSquareNonneutral.md)

For a fixed cube gap \(D\) with lower cube value \(x\), the same deficit is
\[
 \alpha_D(x)=F\!\left(\tfrac13\log(1+D/x)\right).
\]
It strictly decreases and is strictly convex in \(x>0\). For the inner logarithm \(q_D(x)\), one has \(q_D''/(q_D')^2=3(2x+D)/D>3\), which dominates \(-F''/F'\). The deficit strictly increases with \(D\) at fixed \(x\). Let \(x_0<x_1<x_2\) be the three lower cube values of a parallel block, with \(A=x_1-x_0\), \(B=x_2-x_1\), \(W=A+B\), and set
\[
 R=\frac{x_2(x_2+D)}{x_0(x_0+D)}.
\]
Strict convexity and the derivative formula give
\[
 \frac AB<
 \frac{\alpha_D(x_0)-\alpha_D(x_1)}
      {\alpha_D(x_1)-\alpha_D(x_2)}
 <\frac AB R.
\]
For the lower bound, compare the two mean derivatives. For the upper bound, their ratio is at most \(|\alpha_D'(x_0)|/|\alpha_D'(x_2)|\), which is \(R\) times \((1+2\cosh q_D(x_2))/(1+2\cosh q_D(x_0))<1\). This gives an explicit interval in either orientation.

Every integral phase relation modulo torsion gives \(\sum_i w_i\alpha_D(x_i)\in(\pi/3)\mathbb Z\). Let \(L=\sum_i|w_i|\). Since \(F(q)\le q/\sqrt3\), the strict inequality \(LD<\pi\sqrt3\,x_0\) forces that multiple to be zero. Concavity gives \(F'(q)q\le F(q)\), and \(0<-q_D'(x)\le q_D(x)/x\). Hence \(\alpha_D(x_0)-\alpha_D(x_2)\le\alpha_D(x_0)W/x_0\). If also \(LW<x_0\), comparing against the first deficit forces \(\sum_i w_i=0\). A nonzero relation then requires \(w_0\ne0\) and
\[
 \frac{w_2}{w_0}
 =\frac{\alpha_D(x_0)-\alpha_D(x_1)}
        {\alpha_D(x_1)-\alpha_D(x_2)} .
\]
This excludes any candidate outside the open interval and any vector of a single sign under the first inequality. A denominator bound by \(L\) alone would guarantee an empty interval by the Farey comparison only if \(AL(R-1)\le1\). That sufficient test is vacuous on the integral roots. Writing \(x_0=a^3\) gives \(A\ge(a+1)^3-a^3>3a^2\) and \(R-1>W/x_0\ge A/x_0\), so \(A(R-1)>9a\). [Exact cancellation ratio in Lean](../lean/WholeSquareBiaxialPhaseDefect.lean)

A rank-deficient block with valuation magnitudes at most \(E\ge1\) has a primitive relation with \(L\le6E^2\) by choosing two independent rows and taking cofactors, or a two-entry relation in rank at most one. For an actual integer grid \(E\le 3\log_2 Z\), where \(Z\) is the largest root. Substitution gives conditional thin-range tests, with no bound on general ratios \(D/x_0,W/x_0\) and no exclusion of the complement. The content divisibility has no phase-rank hypothesis.

There is also a full-rank obstruction to making this an exhaustive real ordering argument. Fix any strictly ordered offset table \(c_{ij}=u_i+v_j\) with nine distinct entries, and vary the common real translate \(t\), using the positive real branches of \(g_{ij}^3=t+c_{ij}\). For every nonzero integral vector on the 18 phases and integer multiple of \(\pi/3\), the corresponding real analytic equation has a discrete zero set. Otherwise it would give a constant phase monomial identity in the fixed-shape function field by equality of the analytic germs. The earlier Kummer independence excludes that identity after dividing the common power of 3 out of the coefficients. Outside the union of these countably many discrete sets all 18 arguments are independent modulo \((\pi/3)\mathbb Q\). This includes arbitrarily large translates with strict coupled monotonicity and with all six parallel triples of full angular rank. The family supplies real branches. A cutoff for integer or rational grids would require an arithmetic restriction on the simultaneous rational lift or on the exact integer contents beyond the proved product divisibility. [Geometric independence](WholeSquareNonneutral.md#independence-with-all-nine-roots-present)

The Lean module checks the exact p-adic phase bridge, odd-minor transfer, the gap-wise lcm identity, prime-wise multiplication for both parity bounds, the common endpoint masks, the global product divisibility, exact local row arithmetic, the Hensel step and the zero-sum angle cancellation. The CRT step and the real angle estimates above are written arguments. [Pinned audit](../evidence/WholeSquareBiaxialPhaseDefect.kernel.log)
