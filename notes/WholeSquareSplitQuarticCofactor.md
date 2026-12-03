# The quartic floor after removing the ramified factor

Let $Q=\mathrm{splitCofactor}(g,S)$ on a sorted primitive grid, $U=3^{v_3(E)}$, and $E=\mathrm{afterInert}(g,S)$. The exact gap factorization is $\Delta=QGJU$, where $G=\gcd(\Delta,K\,\mathrm{multiplier})$ and $J$ is the inert part. With $X=IBPJU$ in the notation of the step budget, $GJU\mid KDX$. The joint step theorem after removal of three gives $X^4\mid(3^{18}\mathrm{rootSteps}(g))^2$. Thus

$$
\Delta^2\le (3^9Q)^2(KD)^2\mathrm{rootSteps}(g).
$$

The real spacing and determinant bounds yield $4Z^4<3^9Q$. Consequently $Q\le CZ^3$ implies $4Z<3^9 C$. These are lower bounds on the actual cofactor and a conditional height cutoff. [Lean](../lean/WholeSquareSplitQuarticCofactor.lean) · [Pinned audit](../evidence/WholeSquareSplitQuarticCofactor.kernel.log)

## The exact fixed-center remainder

Let $L=\sum_{ij}g_{ij}-3g_{00}$ and let $P$ be the product of the actual powers of $E$ at a chosen finite set $T$ of primes other than three. These powers are the same in $Q$. The quotient $Q/\gcd(Q,P)$ is the product of the actual powers of $Q$ at its prime divisors outside $T$. For the fixed-center Fourier phase, $p^{2s}\mid L$. Whenever the chosen exponent in $Q$ is at most $6s$, this gives $P\mid L^3$.

Write $R=Q/\gcd(Q,L^3)$. It divides the exact quotient outside $T$, and the quartic floor gives $4Z<3^9\cdot729 R$ because $0<L\le9Z$. The marker can also remove prime powers outside $T$. [Lean](../lean/WholeSquareSplitCofactorPhase.lean) · [Pinned audit](../evidence/WholeSquareSplitCofactorPhase.kernel.log)

## The overlap with two phase values

At a split prime with a unit anchor, suppose the nine roots reduce modulo $p^s$ to the values $a$ and $wa$, where $a=g_{00}$ and $w^2+w+1=0$ at the same precision. If $k$ counts the entries labeled $wa$, then $0\le k\le8$ and $L\equiv a(6-k+kw)$. Its coefficient has norm

$$
(6-k)^2-(6-k)k+k^2=3((k-3)^2+3)\mid 4788=36\cdot7\cdot19 .
$$

Every common digit of the marker and the phase precision divides this norm bound. The marker is therefore a unit away from $7$ and $19$ at positive binary precision, including when the six gap depths are unequal. Let $B$ be the product of the actual powers of $Q$ at any set of binary primes with $v_p(Q)\le6s$. For each of these primes, if $s$ is at most the order of $133$, the cofactor depth is at most six times that order. If $s$ is higher, the marker depth is at most the order of $133$. Thus

$$
\gcd(B,L^3)\mid133^6,\qquad B\mid133^6R .
$$

The masks may vary over the binary primes, and the same grid may have any other phases at primes outside the selected set. The bound controls the overlap with the marker. A uniform upper bound for the surviving binary mass or for $Q/Z^3$ remains open. [Lean](../lean/WholeSquareSplitCofactorBinary.lean) · [Pinned audit](../evidence/WholeSquareSplitCofactorBinary.kernel.log)
