# Root spacing at the two-small-row cusp

## Tail of the smooth model

Suppose the assigned mass of dyadic shell \(n\), starting at height \(B\), is \((A+Ln)8^{-n}\). Its total mass is \(8A/7+8L/49\). The choice \(A=c/B^3,\ L=0\) gives the proposed \(8c/(7B^3)\); a factor logarithmic in height gives a nonzero \(L\). The declaration \(\texttt{dyadic_model_tail}\) proves the exact sum. Assigning these masses to integral grids, or bounding their counts by those masses, is an additional open step. [Kernel proof](../lean/WholeSquareRarityCusp.lean)

## The integral grid

Use the sorted additive cube chart, write \(g_{ij}\) for its positive integer roots and put \(Z=g_{22}\). Let \(D\) be any positive integer whose prime factors are all \(2\bmod3\) and which divides all six roots of the first two rows. For a primitive grid,
\[
  2D^3 Z^2 < g_{02}^3-g_{00}^3 .
\]
This holds with \(D=1\) for any sorted integral grid, even before primitive normalization. The transposed statement follows by applying the same result to the transposed chart. The cutoff applies in every height window. [Grid hypotheses](../lean/ResearchClaims.lean) · [Lean proof](../lean/WholeSquareRarityCusp.lean) · [Kernel audit](../evidence/WholeSquareRarityCusp.kernel.log)

For \(p^k\mid D\) with \(k>0\), the last three roots are units at \(p\). Otherwise one entire column and an entire row would vanish modulo \(p\), forcing every root to vanish modulo \(p\). Differences of cubes in the last row equal those on the first row and are divisible by \(p^{3k}\). For units \(u,v\) at an inert prime the quadratic factor \(u^2+uv+v^2\) is a unit. Thus every last-row root difference is divisible by \(p^{3k}\). Combining the prime powers makes the span \(Z-g_{20}\) at least \(2D^3\), since it contains two positive gaps. Factoring \(Z^3-g_{20}^3\) and using additivity gives the displayed strict inequality. The declaration \(\texttt{joint_cutoff}\) uses a finite set of primes with their exponents. The other checked declarations are \(\texttt{outer_units}\), \(\texttt{inert_spacing}\), \(\texttt{spacing_cutoff}\) and \(\texttt{real_cutoff}\). [Source and statements](../lean/WholeSquareRarityCusp.lean)

If the six roots are at most \(T\), then \(2D^3Z^2<T^3\). A continuous model may place the entire small block arbitrarily close to zero at fixed normalized largest value. On the integral grids the real scale and the shared inert-prime content of that block must satisfy the same inequality. It still permits \(D=1\) and growing \(T,Z\). Obtaining a bound on the number of grids in every surviving shell requires information on their simultaneous cube conditions.
