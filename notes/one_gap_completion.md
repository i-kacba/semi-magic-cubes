# One axial gap and unrestricted nonsplit denominators

Let \(x_{ij}\) be the positive rational roots of a sorted additive cube grid. Call a denominator allowed here if none of its prime divisors is congruent to 1 modulo 3. There is no restriction on the number of its primes or their exponents.

For any fixed positive rational cube gap \(h\) between two specified columns, there are finitely many grids with allowed denominators at all nine cells. The other five gaps and the starting cube are free. Transposing gives the same conclusion for two rows. The proof gives a finite set of rational cube values one can compute from \(h\). [Grid reconstruction](../lean/OneGapFiniteness.lean) · [Effective one-gap theorem](../lean/NonSplitGapFiniteness.lean)

For an integer gap \(H\), the pair search lists all possible positive lower roots \(u\) of \(v^3-u^3=H\) with allowed denominator. For a rational gap \(h\), multiply both roots by its denominator \(d\). Their new gap is the integer \(d^3h\) and their denominators still qualify. Dividing the resulting candidates by \(d\) gives `rationalStarts h`. This list may include extra candidates. [Integer pair search](../lean/OneGapDenominator.lean)

To use the list twice, let \(a<b\) be the first two roots in the lower of the two selected columns. Both occur in the list for \(h\). Every other column starts at a lower root \(u\) for the gap \(b^3-a^3\). If another row starts with \(c\) in the selected column, its cube in that other column is \(u^3+c^3-a^3\). Thus three choices from the first list and one from the second give a finite set containing all nine cube values. This argument also works for any restriction on roots that gives finitely many positive lower endpoints at each positive rational gap. [Proof](../lean/OneGapFiniteness.lean)

## Two infinite families excluded

No such rational grid has the single gap \(240597\) or \(1147627\). Equivalently, no positive integer cube grid has either gap multiplied by \(W^3\) for any positive integer \(W\) with allowed prime divisors. Here the assertion holds with no restrictions on the other integer roots or gaps. [Kernel proof](../lean/OneGapCompletion.lean)

At \(240597\) there are just two possible positive lower roots, 51 and 162, whereas three rows require three different lower roots. At \(1147627\) there are four possibilities, \(47/10,72,165,618\). The fractional case gives the genuine pair \((47/10,1047/10)\).

If a row starts at 618, one other row starts at 72 or 165. The perpendicular gap between those rows has just the two starts already used in the two prescribed columns, leaving none for the third. Otherwise the starts are \(47/10,72,165\). The perpendicular gap \(165^3-72^3=4118877\) has four starts, \(51,72,115,675\). The middle two duplicate a column. The start 51 forces a negative cube in the first row. With 675 the prospective root in that row would have to satisfy \((10x)^3=307173730823\), which is 11 modulo 13 and cannot be a rational cube. [Five complete lists](../lean/OneGapDenominator.lean) · [Third-column proof](../lean/OneGapCompletion.lean)

For a prescribed finite set of allowed split primes, a separate argument obtains effective finiteness from a published theorem on rational points of a quartic. That argument allows unbounded exponents at those primes as well. [External theorem and Lean proof boundary](one_gap_siegel.md)
