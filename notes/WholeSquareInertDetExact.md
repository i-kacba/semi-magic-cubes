# Exact determinant valuation at complete inert collisions

Let \(D=\det(g_{ij})\), and let \(\Delta\) be the product of the three row and three column cube gaps in a positive, strictly sorted additive cube grid over \(\mathbb Z\). If the grid is primitive, \(p\) is prime, \(p\equiv2\pmod3\), and \(p\) divides each of the six gaps, then
\[
                            v_p(D)=v_p(\Delta).
\]
This includes \(p=2\). The theorem `inert_complete` uses the project's definitions of primitivity and of the six gaps. [Lean proof](../lean/WholeSquareInertDetExact.lean) · [Primitive grids](../lean/PrimitiveRootGrid.lean) · [Gap product](../lean/SixGapProduct.lean)

A stronger congruence identifies the leading unit. Suppose \(p\ne3\) and all nine roots are congruent modulo \(p\) to an integer \(r\) prime to \(p\). For every \(n\ge0\) such that \(p^n\mid\Delta\),
\[
                       27r^{15}D\equiv\Delta\pmod{p^{n+1}}.
\]
At \(n=v_p(\Delta)\), the right-hand side is nonzero modulo \(p^{n+1}\) and \(27r^{15}\) is a unit. The equality of valuations follows. The common-residue version also covers split primes satisfying its explicit root hypothesis. At an inert prime dividing all six gaps, additivity makes all nine cubes congruent. Primitivity makes every root a unit, and cubing is injective on the nonzero residues, so the common-root hypothesis follows. [Leading-unit congruence and exact valuation](../lean/WholeSquareInertDetExact.lean) · [Injectivity of cubing at inert primes](../lean/RationalGapDenominator.lean)

## The dyadic calculation

For a triple of nodes \(a\), put \(V(a)=(a_1-a_0)(a_2-a_0)(a_2-a_1)\). Evaluation in the Newton basis \(1,x-a_0,(x-a_0)(x-a_1)\) has determinant \(V(a)\). Multiplication by \(x\) on the three nodes is represented by a lower bidiagonal matrix with diagonal \(a_0,a_1,a_2\) and subdiagonal \(1,1\). Applying this in both variables gives an integer coefficient matrix \(J_e(a,b)\) satisfying
\[
     \det\big((1+a_i+b_j)^e\big)=V(a)V(b)\det J_e(a,b).
\]
This construction commutes with reduction modulo \(p\). At zero nodes \(q_e=\det J_e(0,0)\) satisfies the integer identity \(2q_e=-e^2(e-1)\). At a nonzero integer base \(T\) and \(e\ge2\), the corresponding coefficient is \(-e^2(e-1)T^{3e-6}/2\). Both Vandermondes use increasing node order. [Power-grid factorization and constant term](../lean/WholeSquareInertDetExact.lean)

To avoid division by two in the residue field, choose \(3e=1+2L\) with \(p^{n+1}\mid L\). Such an exponent exists because \(3\) is coprime to \(2p^{n+1}\). The integer identity gives
\[
                         27q_e-1=L(3-4L^2).
\]
In particular \(27q_e\equiv1\pmod p\), including at \(p=2\).

Choose \(t\) with \(tr\equiv1\pmod p\) and scale the roots by \(t\). Their residues are all one. Set \(a_i=t^3g_{i0}^3-1\) and \(b_j=t^3(g_{0j}^3-g_{00}^3)\). All nodes vanish modulo \(p\), and \(1+a_i+b_j=(tg_{ij})^3\). On principal units the chosen power \(e\) takes these cubes back to the scaled roots modulo \(p^{n+2}\). The two Vandermondes multiply to \(t^{18}\Delta\), while scaling the root determinant contributes \(t^3\). Cancelling this unit factor and using \(tr\equiv1\pmod p\) yields the stated \(27r^{15}\) congruence. [Principal-unit cube-root lift and determinant congruence](../lean/CompatibleGapDeterminant.lean)

## Scope of the residual conclusion

For \(R=\Delta/\gcd(D,\Delta)\), the theorem `inert_not_dvd_residual` gives \(p\nmid R\) for every inert prime that divides none of the nine roots, for every collision pattern. This adapter uses the existing lower bound \(v_p(D)\ge v_p(\Delta)\). Equality supplies the reverse bound at complete collisions. Partial collisions, primes dividing a root, and the ramified prime \(3\) are outside that equality statement. An absolute bound on \(R\) or on primitive heights remains open. [Earlier inert credit](../lean/CompatibleGapDeterminant.lean) · [Residual estimates](../lean/ResidualGapProduct.lean)

The pinned Lean kernel and axiom declarations are recorded in the [verification log](../evidence/WholeSquareInertDetExact_kernel.log).
