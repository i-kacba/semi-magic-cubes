# An exact compatibility test for two ordered Heron triples

Let \(a,b\) be positive ordered rational triples. Think of \(a_i,b_i\) as the products of the shared first root in column \(i\) with the second or third root, divided by the same positive rational scale. Define
\[
 D(a)=2\sum_i a_i^6-(\sum_i a_i^3)^2,\quad
 U_i=a_i^3+b_i^3,\quad c_i=\tfrac12\sum_j U_j-U_i .
\]

An actual positive rational semi-magic square with distinct roots realizes the two triples at a common scale **if and only if** \(D(a)=D(b)\), each \(c_i\) is a positive rational cube \(t_i^3\), and the nine entries of the following root table are distinct:
\[
 \begin{pmatrix}
 t_1t_2&t_0t_2&t_0t_1\\
 a_0t_0&a_1t_1&a_2t_2\\
 b_0t_0&b_1t_1&b_2t_2
 \end{pmatrix}.
\]
It realizes the two input triples at scale \(t_0t_1t_2\). The three cube roots, when they exist, are unique. This is a simultaneous test on two ordered triples of root products. Ordering selects the alignment of the columns.

For necessity, write \(g\) for the original roots and \(u\) for their common product scale. Equality of the first row sum and each column sum gives \(t_i=g_{0j}g_{0k}/u\) for complementary \(\{i,j,k\}\). The assembled table is \(g\) multiplied by \(g_{00}g_{01}g_{02}/u^2\). The two paired triples have the same signed Heron quantity by the common discriminant identity.

For sufficiency, \(c_j+c_k=U_i\) gives the common column sum \(c_0c_1+c_0c_2+c_1c_2\), which is also the first row sum. Twice the difference of the other two row sums is
\[
 2\sum_i(a_i^3-b_i^3)c_i=D(b)-D(a).
\]
The two remaining sums therefore agree and their sum is twice the first row sum. All six sums agree. These arguments use rational arithmetic and hold for either sign of the physical discriminant.

The criterion reduces exclusion across all sextic classes to ruling out every such aligned pair or bounding the primitive height of its table. It supplies neither a finite range for the six input numbers nor an estimate on how frequently the three cube conditions hold together. No enumeration was performed. The fixed-fibre geometry of the same three conditions has a separate analysis. [Conic and exceptional fibres](WholeSquareHeronPairConic.md)

The pinned kernel checks `weighted_balance`, `assemble_balanced_iff`, `physical_radicands`, `physical_roundtrip`, `assembled_packets` and the complete two-sided `pair_criterion` including positivity and distinctness. `official_iff_pair` proves that existence of positive rational triples passing this test is equivalent to the type of the original `MagicSquares.exists_semi_magic_square_cubes` conjecture. The reverse implication uses the existing denominator-clearing theorem after reindexing. All seven declarations use only standard axioms. [Lean](../lean/WholeSquareHeronPairCriterion.lean) · [Axiom audit](../evidence/WholeSquareHeronPairCriterion.kernel.log)
