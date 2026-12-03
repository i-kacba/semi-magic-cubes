# The cofactor step budget and a split-phase upper bound

Let $g$ be a sorted positive primitive grid, $Z=g_{22}$, and $S$ any eligible split-prime set. Write $\Delta$ for the product of the six axial cube gaps, $D$ for the ordinary determinant, $K$ for the mixed determinant, $E$ for the after-inert cofactor, and $J$ for the removed inert part. Let $G=\gcd(\Delta,K\cdot\mathrm{multiplier})$. The exact gap factorization gives $\Delta=EGJ$.

With $I,B,P$ the incidence, rectangle and eligible split credits, set $X=IBPJ$. The existing joint step theorem gives $X^4\mid\mathrm{rootSteps}(g)^2$ by lowering just the incidence exponent from seven to four. Also $GJ\mid KDX$. Squaring in the positive integer order gives
$$
 \Delta^2\le E^2(KD)^2\mathrm{rootSteps}(g).
$$
The proof uses the full joint credit, including the inert extraction. [Lean step_budget](../lean/WholeSquareCofactorStepBudget.lean) · [Pinned audit](../evidence/WholeSquareCofactorStepBudget.kernel.log)

## Upper estimate at one fixed split phase

Suppose a split prime $p\ne3$ has common gap depth $s>0$ and the root phases, relative to the unit anchor $a=g_{00}$, are
$$
 \begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix}
 \pmod {p^s}.
$$
Here $\omega$ is a root of $w^2+w+1$ at that precision. The simple root lifts to precision $p^{2s}$ by one Newton correction. Writing $\theta_{ij}$ for the lifted phases and $g_{ij}=\theta_{ij}a+\epsilon_{ij}$, the square of each error vanishes modulo $p^{2s}$. The cube formula in that ring is
$$
 (3a^2)g_{ij}=\theta_{ij}\bigl(3a^3+g_{ij}^3-a^3\bigr).
$$
The coefficient array with entries 1 off $(0,0)$ and $-2$ at $(0,0)$ has phase-weighted sum zero on every row and every column. If the eight anchored readings away from $(2,2)$ satisfy additivity, the exact surviving term is
$$
 3a^2\left(\sum_{ij}g_{ij}-3a\right)
 =\omega\,\bigl(g_{22}^3+a^3-g_{20}^3-g_{02}^3\bigr)
 \pmod {p^{2s}} .
$$
The full ninth relation kills this term. Since $3a^2$ is a unit, $p^{2s}\mid L$ for $L=\sum g_{ij}-3g_{00}$.

On the sorted grid $0<L\le9Z$. If all six gaps have exactly depth $s$, then $v_p(E)\le6s$ because $E\mid\Delta$. Hence the complete selected part of $E$ for any prime set with this same center divides $L^3$ and is at most $(9Z)^3$. This applies to the Fourier phase used in the earlier full local example, where both determinants are units. [Phase cancellation and selected part](../lean/WholeSquareCofactorStepPhase.lean) · [Earlier local model](WholeSquareFaceNormChartMinimum.md#local-checks-at-full-depth)

The fixed phase hypothesis matters. For the phase matrix with rows $(1,1,\omega)$, $(1,\omega,\omega)$ and $(\omega,1,\omega)$, the determinants are $-\omega(\omega-1)^2$ and $-(\omega-1)^2$. They are units at split primes with $\omega\ne1$, and the rational coefficient space that annihilates both row and column first-order profiles is zero. Indeed each row or column condition is linear in $\omega$ over $\mathbb Q$ and hence requires its constant and linear coefficients to vanish. Other phase patterns, different centers across primes and additional depth in just some gaps remain outside the cubic packet estimate. An upper bound for the full $E$ remains open. [Phase counterexample](../lean/WholeSquareCofactorStepPhase.lean)
