# Reconstruction from four Heron ordinates at arbitrary positions

Let \(Z\) be the largest positive root in a primitive square, let \(d\ne0\) be its signed sixth-free Heron class, and set \(C=1+16|d|\). Use the normalized rational ordinates \(y_{ij}\) on \(y^2=x^3+16d\). For \(y=A/B\) in lowest terms with \(B>0\), its multiplicative height is \(H(y)=\max(|A|,B)\). Given a threshold \(M\ge1\), mark each known position with \(H(y_{ij})\le M\).

Of the 126 choices of four labelled positions, 45 imply \(Z^6\le C^{23}M^{32}\), and a further 36 imply \(Z^6\le C^{27}M^{36}\). These counts concern reconstruction by successive row and column completions. The other 45 four-subsets leave a cycle of unknown entries under this rule. All statements apply to every rank and either sign of \(d\). [Lean source](../lean/WholeSquareHeronFourPositions.lean) · [Pinned audit](../evidence/WholeSquareHeronFourPositions.kernel.log)

## The height budget

Give each known position weight one. When the two other entries of its row or column are bounded, a position can take the sum of their weights. Keep the smallest available weight. The trace equation recovers the third ordinate from the other two as \((-16d-ab)/(a+b)\); the denominator is nonzero for the normalized marks of a physical square. Thus \(CH(y_{ij})\le(CM)^{w_{ij}}\) whenever the position receives a certified weight \(w_{ij}\). Three simultaneous rounds suffice for the stated four-subsets. In the program 32 represents an unknown entry; the bounds only use weights strictly below 32. [Trace and nonvanishing](WholeSquareHeronTwoPackets.md) · [Height of a completion](WholeSquareHeronSmallTwist.md)

Write \(T=\sum w_{ij}\). Since \(H(x_{ij})^3\le C H(y_{ij})^2\) and \(Z^2\le\prod H(x_{ij})\), multiplication gives \(C^9Z^6\le(CM)^{2T}\). The census gives \(T=16\) in the first 45 cases and \(T=18\) in the next 36. Combinatorially, the five unknown positions form edges between the three row and three column vertices. A completion removes a leaf. It removes all five edges exactly when they form a spanning tree. A nonempty cycle survives every round. [Projective cancellation in the primitive inverse](WholeSquareHeronSmallTwist.md)

## A necessary cycle of large ordinates

If \(Z^6>C^{27}M^{36}\), **all four corners of some rectangle** or **all six positions complementary to some permutation** satisfy \(H(y_{ij})>M\). Indeed, encode the actual set of small ordinates. For every one of the 512 masks whose complement contains neither kind of cycle, the three-round total is at most 18. The height budget then contradicts the strict inequality. This restricts the arrangement of large ordinates. A separate arithmetic bound on simultaneous largeness along such cycles is still needed for a uniform bound on \(Z\).

The pinned kernel checks the round invariant in `costs_sound`, the counts in `mask_census`, the height transfer to every individual root in `four_position_height`, the complete cycle-free budget in `cycle_free_cost`, the coding lemma `exists_mask` and the physical implication in `large_ordinate_cycle`. The audit also covers the table representation `table_eq`. The finite computations use kernel reduction on labelled masks. They enumerate no candidate squares. [Lean](../lean/WholeSquareHeronFourPositions.lean) · [Axiom audit](../evidence/WholeSquareHeronFourPositions.kernel.log)
