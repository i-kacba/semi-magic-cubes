# The smallest repeated difference is invariant under reassembly

For a sorted additive grid \(g\) of nine distinct positive integer cubes, let \(S\) be its set of cube values and \(m(g)\) the minimum of the four adjacent axial gaps. The two outer gaps are sums of adjacent gaps. The invariant is
\[
 m(g)=\min\{D>0:\lvert\{s\in S:s+D\in S\}\rvert\ge3\}.
\]
It follows that any full additive reassembly using the same nine values has exactly the same \(m(g)\). The one-sided form holds whenever the proposed new support is contained in the old support. Thus exchanging endpoints of two representations and rearranging further old values, with either axis allowed to change, cannot produce a smaller minimum gap. [Lean minimum theorem and support transfer](../lean/WholeSquareGapSwapDescent.lean)

## Complete test for reusing the nine values

Subtract the bottom value and write each cell as \(r_i+c_j\) with \(r=(0,A,A+B)\), \(c=(0,C,C+E)\) and \(m=\min(A,B,C,E)\). Every axial gap has at least three representations on the support. A comparable pair of grid positions has either zero difference or absolute difference at least \(m\). Hence for \(0<D<m\) only the nine incomparable pairs can be used.

A family of distinct oriented edges of length \(D\) on this support is a matching. Two such edges with the same initial or terminal vertex are identical by injectivity. If an endpoint of one is the start of another, the three values form a nonconstant arithmetic progression of positive cubes. That is excluded by the cubic progression theorem. [Lean use of the positive cube progression obstruction](../lean/WholeSquareGapSwapDescent.lean) · [Darmon–Merel theorem](https://doi.org/10.1515/crll.1997.490.81)

Index the nine incomparable edges lexicographically by the row pair and column pair, with pair order \(01,02,12\). The three-edge matchings are exactly
\[
(0,2,7),\ (0,2,8),\ (0,4,8),\ (0,5,6),\ (0,5,7),\
(0,6,8),\ (1,3,8),\ (1,6,8),\ (2,3,8).
\]
For each matching fix the sign of the first edge difference. Equality of absolute lengths gives four relative sign choices for the other two. In all 36 choices the two signed equalities force either equal values at distinct cells or an arithmetic progression on three distinct cells. For example, on \((0,2,7)\) with both relative signs positive, just the first equality says \(A-C=A-E\), so \(C=E\) and the top row is a progression. The kernel checks the exact matching list and every linear implication. This proves the claimed minimum, with no bound on roots or gaps and without any assumption of primitivity. [Finite matching and linear certificates](../lean/WholeSquareGapSwapDescent.lean)

## Exact cyclic and divisor test

For \(D>0\), let \(T(D)=\{a^3:(a+h)^3-a^3=D,\ a,h>0\}\). The complete step test is \(h\mid D,\ h^3<D\), and
\[
 3(2a+h)^2+h^2=4(D/h).
\]
It accounts for all positive representations, including pairs with a common root factor. For adjacent gaps \(D,E\), the common starts are exactly \(T(D)\cap T(D+E)\). At a common start \(s\) the middle cube is \(s+D\) and the final cube is \(s+D+E\), so the shifted membership \(s+D\in T(E)\) is forced. Consequently accepting all three lists at the actual shared starts is equivalent to checking the two anchored lists, with their starts matched. If one instead chooses three unrelated representations from each list, the shared endpoints still need to be established. This applies on either axis. The minimum invariant rules out reassembly descent even if the new offsets and both axes of the putative child can change. [Exact divisor and cyclic equivalences in Lean](../lean/WholeSquareGapSwapDescent.lean) · [Earlier complete fixed-gap tests](README.md#exact-completion-from-two-bounded-triples)

A strict descent would therefore need a new cube among the six endpoints of the three representations of the child's minimum gap. It would also need a theorem that the substituted values close up into a positive, distinct full grid with both axes. The list algorithm checks a specified gap and imposes exact compatibility once the offsets are fixed. It gives no existence guarantee for such compatible substitutions at smaller gaps. An unconditional decreasing step above a checked cutoff would suffice to find an instance in the terminal range if any grid exists, by well-ordering. The support invariant supplies no upper bound for \(m(g)\) and excludes no new height of a full grid.

## Scope of current arithmetic results

- The Fouvry–Koymans value-set series classifies equality of the entire sets of integer values of two forms through automorphisms and lattice coverings. Fouvry–Waldschmidt's 2026 fewnomial paper counts distinct represented values up to an input cutoff. Our single binary cubic \(Y^3-X^3=(Y-X)(Y^2+XY+X^2)\) already supplies each of the lists. The missing information is about the specific starting cubes within its fibres and their joint shift differences across the lists. Equality of value sets, or an asymptotic count of common values, loses that information. [Value sets I](https://arxiv.org/abs/2404.11231) · [Value sets III](https://doi.org/10.1016/j.aim.2025.110326) · [Fewnomials](https://doi.org/10.1007/s10476-026-00192-y)
- Pheidas–Vidaux's general integer formulation asks for decidability of systems linear in \(k\)-th powers, and separates that question from their cube theorem over polynomial rings. The latter uses at least 92 cubes with constant third difference six and a nonconstant polynomial. The grid consists of three aligned translates of arbitrary spacing. The cubic arithmetic-progression theorem gives the unconditional input actually used here, by excluding shared endpoints and the progressions forced by the complete matching test. [Integer formulation](https://doi.org/10.4064/fm185-2-4) · [Polynomial cube theorem](https://doi.org/10.2140/pjm.2008.238.349)
- The 2024 work on generalized taxicab numbers varies the number of summands and studies the minimum target for prescribed multiplicity. Recent work on explicit cube-representation families, including Raghava's November 2026 version, controls polynomial representations for one sextic and denominators along one Mordell–Weil orbit. The already indexed positive taxicab constructions and signed three-cube searches also deal with different incidence requirements. The existing single-gap argument already gives arbitrarily large individual sets of positive integer starts within a fixed cubic twist class, by collecting rational pairs and clearing denominators together. A saving in a count of collisions or a bound on a single list therefore leaves the cyclic join on both axes unresolved. [End behavior of taxicab numbers](https://doi.org/10.1007/s11139-024-00968-6) · [Raghava v4](https://arxiv.org/html/2607.11925v4) · [Single-gap multiplicity](single_gap_limits.md) · [Existing source audit](WholeSquareLiterature.md)

Lean 4.33.1 checked the module in the original environment through the shared slot. The audit records its SHA-256, the FormalConjectures and Mathlib pins, and eight `#print axioms` outputs. Each uses a subset of `propext`, `Classical.choice` and `Quot.sound`. [Pinned kernel audit](../evidence/WholeSquareGapSwapDescent.kernel.log)
