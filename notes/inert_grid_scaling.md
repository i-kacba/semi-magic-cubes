# Inert-prime descent for integer cube grids

Let \(g\) be a sorted positive integer root grid with additive cubes. For a fixed column pair \(q\) and row pair \(r\), write \(H_q\) and \(V_r\) for their cube differences. Each pair can be \(01,02,\) or \(12\). Let \(p\) be prime with \(p\equiv 2\pmod 3\), including \(2\). The other gaps, the starting root and the fourth-power classes of all face products are unrestricted throughout. [Definitions and proofs](../lean/InertGridScaling.lean)

## Two perpendicular gaps

For every \(k\ge0\) and \(0<h,v\le p^6\), scaling every root by \(p^k\) gives a bijection between the grids with gaps \(H_q=h,V_r=v\) and the grids with \(H_q=h p^{3k},V_r=v p^{3k}\), at those same pairs. The inverse is coordinatewise integer division by \(p^k\). If the grid is primitive, even the combination \(H_q=h p^{3k},V_r=v p^{3\ell}\) for *different* positive \(k,\ell\) is impossible. [Unique descent, simultaneous realizability and primitive exclusion](../lean/InertGridScaling.lean) · [Primitivity and division](../lean/PrimitiveRootGrid.lean)

Indeed the pair descent for \(h\) makes all six roots of the selected two columns multiples of \(p^k\). The same argument for \(v\) covers the selected two rows. In general, if \(d\) divides all roots in one column, \(d^3\) divides every vertical difference of cubes in every column by additivity. If \(d\) also divides every root in one row, \(d^3\) divides every cube, so \(d\) divides all nine roots. For unequal exponents this applies with \(d=p\). [Pair descent](../lean/InertGridParity.lean) · [Propagation across a grid](../lean/InertGridScaling.lean)

## One gap and a height bound

Suppose \(H_q=h p^{3k}\), \(0<h\le p^6\), \(k>0\), and some root is a unit modulo \(p\). The selected two columns have roots divisible by \(p^k\). Cubes in each remaining column are congruent modulo \(p^{3k}\) by the preceding argument, so the third column consists entirely of units. On that column, the factor \(y^2+xy+x^2\) in each cube difference is a unit at \(p\). Thus \(p^{3k}\mid y-x\), and every perpendicular cube gap satisfies \(V_r>(y-x)^3\ge p^{9k}\). [Column pattern and perpendicular growth](../lean/InertGridScaling.lean)

In the higher of the two selected columns every root has the form \(p^k b\), where \(b^3-a^3=h\) for positive \(a<b\). Hence \(b^2<h\). If also \(h\le p^{4k}\), every such root is strictly less than \(p^{3k}\), so its column has all perpendicular cube gaps strictly below \(p^{9k}\). This contradiction proves that **one gap forces \(p\) into all nine roots**. In a primitive grid such a gap is excluded on either axis whenever \(k\ge2\), or whenever \(k\ge1\) and \(h\le p^4\). [Single-gap divisibility and exclusion](../lean/InertGridScaling.lean)

More precisely, for all integers \(s,k\ge0\), if \(0<h\le \min(p^6,p^{4(s+1)})\), every grid with the single gap \(h p^{3(s+k)}\) is \(p^k\) times a grid with gap \(h p^{3s}\). Conversely every grid with the latter gap scales to one with the former. Taking \(s=0\) removes all powers when \(h\le p^4\). Taking \(s=1\) removes all but the first level for every \(h\le p^6\). The formal single-gap equivalence uses columns, and transposition gives the row version. [Single-gap descent and equivalence](../lean/InertGridScaling.lean)

## An excluded family with three genuine pairs at every level

The existing bound of \(10^7\) on each axial gap now excludes \(h p^{3(s+k)}\) on either axis, in every grid, whenever \(0<h\le \min(p^6,p^{4(s+1)})\) and \(h p^{3s}<10^7\). In particular, for every \(k\ge0\), the gap \(1\,147\,627\cdot41^{3k}\) never occurs on either axis. It nevertheless has three positive representations at every level. The base pairs are \((72,115),(165,178),(618,619)\), and multiplication of all roots by \(41^k\) preserves them. [Lifted bound and explicit control](../lean/InertGridScaling.lean) · [Base pairs and the third-column obstruction](../lean/ThirdColumnCompletion.lean) · [Ten-million bound](../lean/SparseGapCompletion.lean)

The results restrict specified axial gaps. Existence of a full grid with other gaps remains open.

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, checked the module against formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each of its 17 public theorems has a separate `#print axioms` report. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. The check rebuilt the ten-million certificate and its third-column dependency from their current sources.
