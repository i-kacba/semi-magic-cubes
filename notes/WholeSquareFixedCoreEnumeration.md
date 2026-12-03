# Finite enumeration from one content ratio

Given a table of cores \(c\) and a numerator bound \(B\), `generate c B` returns exactly the positive sorted primitive grids with those cores and reduced numerator at most \(B\) for at least one of the six line pairs. The algorithm uses \(C=\max c_{ij}\) for a supplied table. `boundedCores B C` enumerates all matching grids whose cores are bounded by \(C\). These are conditional enumerations in the supplied bounds. The membership theorems impose no rank or additional denominator condition. [Lean](../lean/WholeSquareFixedCoreEnumeration.lean)

## Reconstruction on a row pair

Choose \(i<k\), and write \(g_{rj}=d_r e_j c_{rj}\), \(t=\gcd(d_i,d_k)\), \(u=d_k/t\), \(v=d_i/t\). At column zero, row ordering gives \(v c_{i0}<u c_{k0}\). Since \(c_{i0}\ge1\) and \(c_{k0}\le C\), the scan uses \(1\le u\le B\) and \(1\le v<uC\). Set
\[
 F_j=(uc_{kj})^3-(vc_{ij})^3,\qquad
 \rho_j=F_0/F_j.
\]
For a valid grid the \(F_j\) are positive. The constant vertical cube gap gives \(e_j^3F_j=e_0^3F_0\), hence \(\rho_j=(e_j/e_0)^3\).

Define \(W_r=\rho_1c_{r1}^3-c_{r0}^3\). The cube gap from columns zero to one is the same in every row, and it is positive in the ordered chamber. Thus \(W_r>0\) on a valid grid and \((d_r/t)^3=v^3W_i/W_r\). The formula works for all three rows and in particular recovers the third row from the same transverse gap.

The algorithm takes positive rational cube roots of the three row and three column values by testing the reduced numerator and denominator with `Nat.nthRoot`. It forms the root array on the core table, clears all denominators by their least common multiple, and divides by the gcd of the integer entries. On input from a valid grid the rational table is \(g/(t e_0)\), and primitivity makes the normalized result \(g\). A failed positive cube test yields zero, which the checker rejects. The checker verifies distinctness, positivity, strict row and column order, every additive cube equation, primitive content, the actual core matrix, and the exact reduced parameter pair. [Existing cube test](../lean/WholeSquarePlaneFibreEffectivity.lean) · [Existing fixed-core inverse](../lean/WholeSquareFixedCoreFibre.lean)

The \(u\)-loop has \(B\) values and each \(v\)-loop has at most \(BC\) values. Each chart attempts at most \(B^2C\) pairs and returns at most one grid per pair. Transposition gives the three column charts, and the union of the six charts uses at most \(6B^2C\) attempts per supplied table. The outer loop in `boundedCores` has \((C+1)^9\) core tables. These counts measure attempts, including those rejected by arithmetic checks. The root-box theorem also applies to every emitted grid, and its root box is never scanned by this generator. [Root height bound](../lean/WholeSquareRelativeContentHeight.lean) · [Pinned audit](../evidence/WholeSquareFixedCoreEnumeration.kernel.log)
