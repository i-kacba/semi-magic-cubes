# Finite-place controls for adaptive line contents

Given independently specified finite sets of tested primes and proposed support primes, take (B\ge2) above their maxima and any stipulated lower bound. One primitive additive (3\times3) table of distinct positive integers then has integral (p)-adic cube roots in every cell for every prime (p\le B). Six further, distinct primes lie above (B), one assigned to each line. Each assigned prime occurs to exponent exactly one in the cube content of its line. It divides no value off that line. Every row cube content is coprime to every column cube content. [Statements](../lean/WholeSquareAdaptivePrimeControl.lean)

The cube content of a line is its greatest positive integer (d) such that (d^3) divides all three values. Equivalently, (n\mid d) exactly when (n^3) divides all three values. This definition uses integer **values** and agrees with the gcd of the integer roots when those roots exist. A shared prime of perpendicular contents would propagate across every additive rectangle anchored at their intersection and contradict primitivity.

## Construction

Bertrand's postulate gives
\[
B<p_0\le2B,quad 2B<p_1\le4B,quad 64B^3<p_2\le128B^3.
\]
Write (U=p_1^3-p_0^3), (u=(p_0,p_1,p_2U)) and (H=2^{13}B^6). Choose (q_0,q_1,q_2) in the intervals ((H,2H],(2H,4H],(4H,8H]), and set (v=(q_0,q_1,q_2)). Each (q_j) exceeds every (u_i). Take
\[
 C=(u_0u_1u_2)^2,qquad
 T=\prod_{\substack{p\le B\\ p\text{ prime},\,p\nmid C}}p,qquad
 R=T(Cv_2+1)(v_0v_1v_2)^2,qquad
 W_{ij}=(Ru_i)^3+(Cv_j)^3.
\]
The factors of (R) are coprime to (C). Since (R>Cv_2), the entire (i)-th row precedes the next row in value order, and the values in each row increase. To check primitivity, a common prime divisor of all cells that divides (R) would divide all three (v_j). A common divisor prime away from (R) would divide both (U) and (u_2^3-u_0^3). It would then divide (u_2,u_0,u_1) and contradict the distinct primes (p_0,p_1).

At a prime of (C), (R) is a unit. The inequality (v_p(C)>v_p(u_i)) follows from (u_i^2\mid C) together with (v_p(C)>0). Thus the first summand dominates in every cell. Each (p_i) has valuation one in (u_i) and zero in the other two (u_k), since (p_0,p_1\nmid U) and (p_2>U). At each (q_j), use (v_k^2\mid R) and swap the two summands. This gives valuation three on the marked line and zero off it. At a tested prime away from (C), (T) ensures (p\mid R), while (Cv_j) is a unit. In every case the unequal valuations give a cube root of the sum in (ℚ_p) with the dominant norm, which puts it in (ℤ_p). The domination lemma includes (p=2,3). [Local domination](../lean/WholeSquareAdaptiveLineRadical.lean)

## Adaptive cutoff

The same choice satisfies (C\le 2^{32}B^{16}), ((v_0v_1v_2)^2\le2^{96}B^{36}), (Cv_2+1\le 2^{49}B^{22}), and (T\le4^B) by the primorial bound. Consequently
\[
 Ru_2\le2^{158}B^{64}4^B,qquad
 B<W_{22}\le 2^{475}B^{192}4^{3B}\le2^{440B}.
\]
In the last inequality use (B\le2^B) and (475+198B\le440B) for (B\ge2). Hence every prime up to `Nat.log 2 (W 2 2) / 440` is certified on the same table. In terms of the real root scale (Z=W_{22}^{1/3}), the cutoff is (lfloor 3\log_2 Z/440
floor). The construction gives arbitrarily large heights and certifies this explicit constant. [Logarithmic cutoff](../lean/WholeSquareAdaptivePrimeControl.lean)

A procedure can choose its primes after inspecting the table, or after receiving answers at earlier places. If it rejects only for failure of simultaneous local cubeness at the certified primes, each of these tables passes. The same holds for any test of those cube congruences at finite powers of the certified primes. The result leaves open larger prime cutoffs and other local conditions. It also leaves open implications that use actual integer perimeter roots.

Every cell here is a sum of two positive integer cubes. Fermat's Last Theorem for exponent three excludes a positive integer cube in every cell, including the centre. Thus the local model cannot be used as an eight-cube perimeter. For each cell, at least one exponent in its prime factorization is not a multiple of three. A prime exhibiting that failure lies above (B) and away from the assigned places for that table. Inspecting all prime factors of a cell would detect it. [Fermat statement and finite-place control](../lean/WholeSquareAdaptivePrimeControl.lean)

Lean 4.33.1 in the original environment checked the finite-set quantifier, exact cube contents, perpendicular coprimality and the integer logarithmic cutoff. The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. [Pinned kernel log](../evidence/WholeSquareAdaptivePrimeControl.kernel.log)
