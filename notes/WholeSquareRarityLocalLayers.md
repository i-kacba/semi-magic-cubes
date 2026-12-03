# Disjoint physical layers and a height-sensitive weight

Let \(N_p^*(k)\) count the primitive physical root arrays modulo \(p^k\). The normalization is \(N_p^*(k)/p^{5k}\), where five is the dimension of the additive *value* chart. The equivalent count in Lean retains one root multiplicity for each of the nine cells. [Finite model](WholeSquareRarityLocal.md)

## A concrete all-prime lower bound

For every prime \(p\) and \(n\ge0\), the disjoint strata give
\[
 N_p^*(3n+3)\ \ge\ (n+1)p^{15n}.
\]
Thus the normalized physical count at precision \(3n+3\) is at least \((n+1)p^{-15}\). This holds at inert primes, split primes and at 3, using the same precision-three unit neighborhood.

Fix \(k=3n+3\) and choose \(0\le e\le n\). In the additive chart take the three row starts to be
\[
 p^{3e}(1+p^3a),\qquad p^{3e}(1+p^3b),\qquad 1+p^3c,
\]
and the two column gaps to be \(p^{3e+3}d,\ p^{3e+3}f\). The four parameters \(a,b,d,f\) range over \(0,\ldots,p^{k-3e-3}-1\), and \(c\) over \(0,\ldots,p^{k-3}-1\). These coordinates inject into the value chart. Its first value has exact valuation \(3e\), so different \(e\) give disjoint charts. Its third row consists of units congruent to \(1\bmod p^3\), so the chart is primitive and the third-row cells have cube roots.

Each of the six cells in the first two rows is \(p^{3e}U\) with \(U\equiv1\bmod p^3\). Choose any \(r\) with \(r^3=U\bmod p^k\). Such an \(r\) exists by unit Hensel at every prime, using the existing lift modulo \(27\) at 3. The \(p^{2e}\) distinct residues
\[
 p^e\bigl(r+p^{k-3e}t\bigr),\qquad 0\le t<p^{2e},
\]
all cube to that cell modulo \(p^k\). The six fibre bounds multiply at a fixed chart. The dimension contribution is
\[
 4(k-3e-3)+(k-3)+12e=15n.
\]
The injection sends each labelled chart and root-fibre choice into the same dependent type counted by the earlier finite physical model. [Lean and audit](../lean/WholeSquareRarityLocalLayers.lean)

## Which inputs are primitive?

Write \(M_{p,3,k}\) for the modular marginal given that the three active inputs are primitive. Write \(M_{p,5,k}\) for the marginal given that at least one of the five supplied inputs is a unit. The latter is the marginal to compare with the joint primitive probability of the four closures. Put \(z=p^{-3}\), \(w=p^{-2}\), \(A=M_{p,3,k}\), and let \(B\) be the conditional success in the all-nonunit triple branch. The other pair is independent of the triple, so the exact difference is
\[
 M_{p,5,k}-M_{p,3,k}=\frac{z(1-w)(B-A)}{1-zw}.
\]
At \(p=2,k=2\), the inherited five-arm numerator is \(800=16\cdot44+12\cdot8\). The all-nonunit triple gives eight passing triples, and its remaining pair has twelve primitive choices. Hence \(M_{2,3,2}=44/56=11/14\), while \(M_{2,5,2}=800/992=25/31\).

For the exact \(p\)-adic event, dividing the nonunit triple by \(p\) replaces \(F\) by \(F/p^3\) and preserves cubeness. Its conditional success \(B\) is therefore the unconditional success \(S\). The mixture \(S=(1-z)A+zS\) gives \(S=A\), so at infinite depth the two primitive marginals and the unconditional marginal coincide. The symbol \(M_p\) in the earlier limiting formulas denotes this common value. [Existing modular count and Lean conditioning identity](../lean/WholeSquareRarityLocalLayers.lean)

## Control by height

For a positive integer root grid \(g\) with height \(H=\max g_{ij}\), define \(e_p(g)\) to be the maximum, over the three choices of two rows and the three choices of two columns, of the minimum \(p\)-adic valuation of the six roots in that choice. At \(e_p>0\) the corresponding block of six cube values vanishes through \(p^{3e_p}\). In a primitive additive chart only one critical block can occur modulo \(p\). If its rows or columns are zero modulo \(p\), all the other entries of the remaining line are units. The exponent is zero at primes outside the finite support of the root product.

Put \(D(g)=\prod_p p^{e_p(g)}\). For any finite choice of charged primes, the six roots for each \(p\) give \(p^{6e_p(g)}\mid\prod_{ij}g_{ij}\). Combining their distinct prime powers proves the uniform bounds
\[
 D(g)^6\mid\prod_{ij}g_{ij},\qquad D(g)^2\le H^3.
\]
If all roots are distinct, then \(6p^{e_p}\le H\) for each chosen block, by counting positive multiples of \(p^{e_p}\) up to \(H\). [Lean divisibility and height bound](../lean/WholeSquareRarityLocalLayers.lean)

A finite local quantity compatible with this budget is the primitive physical mass with each exact critical-depth stratum \(e\) weighted by \((1+e)^{-2}\). At modulus \(p^k\) measure depth on the roots and truncate it at \(\lfloor k/3\rfloor\). Every exact stratum before that cutoff has normalized mass \(O_p(1)\). After the initial critical branch, its \(e-1\) full-zero recursions have coefficient one, and its first proper-block branch has only subcritical blocks. The terminal stratum has the same bound because the remaining precision is 0, 1 or 2. At depth zero there is no critical block. The weight makes the resulting local mass bounded uniformly in \(k\) for each fixed \(p\). This estimate uses the residue-block recurrence in the preceding note. [Unweighted block recurrence](WholeSquareRarityLocal.md#zero-blocks-and-the-all-depth-recurrence)

On an actual root grid the reciprocal of the total weight is
\[
 \prod_p (1+e_p(g))^2 = \tau(D(g))^2 \ll_\epsilon H^\epsilon
 \qquad(\epsilon>0).
\]
Here \(\tau\) is the divisor count and the last bound uses the elementary divisor bound and \(D(g)^2\le H^3\). Thus a bound on a sum of the weighted grid counts of height at most \(H\) would transfer to an unweighted count at cost \(O_\epsilon(H^\epsilon)\). A finite-prime local weighted mass alone does not give such a global count. It would also require a height-uniform estimate relating integer points to that weighted residue experiment. The primitive counts \(N_p^*(k)\) remain exact, and their unweighted normalized factors remain divergent.
