# Split-prime correlation of the four closures

Let \(J_p\) be the joint probability of the four \(p\)-adic cube closures, conditional on the five input roots being primitive. Let \(M_p\) be the true marginal of one closure under that same conditioning. At split primes,
\[
 81J_p=1+\frac{98}{p}+O(p^{-3/2}),\qquad
 3M_p=1+\frac5p+O(p^{-3/2}),\qquad
 \frac{J_p}{M_p^4}=1+\frac{78}{p}+O(p^{-3/2}).
\]
The coefficient \(78\) is deterministic. The error terms have absolute constants. [Finite identities and kernel audit](../lean/WholeSquareRaritySplitCorrelation.lean)

## Projection to the value chart

For \(p\equiv1\bmod3\) take a nontrivial cubic character \(\chi\) on \(\mathbb F_p^\times\), extended by zero. Write \(f=\chi+\bar\chi\), \(r=1+f\), and \(\delta(x)=[x=0]\). The number of root residues of \(x\) is \(r(x)\), and a *unit* cube has indicator \((r(x)-\delta(x))/3\).

Sample independent uniform labels \(u_i,v_j\in\mathbb F_p\) and put \(g_{ij}=u_i-v_j\). The common translation of all six labels has constant fibre size \(p\), so this gives the uniform five-coordinate value chart. Multiplying by \(r\) on the five cross cells replaces uniform value sampling there by uniform root sampling. Multiplying by \(r-\delta\) on the four closure cells gives \(81\) times the probability that all four closures are **unit** cubes. The single-closure calculation uses the same construction on \(K_{2,2}\), with three factors \(r\) and one \(r-\delta\), and gives \(3\) times its unit probability. Both statements are initially unconditional. [Five-input chart and exact finite moments](WholeSquareRarityLocal.md)

For a single \(\delta\) factor, imposing its edge equality contracts one left vertex and one right vertex. No two surviving edges acquire the same unordered endpoints, so the remaining difference forms are nonzero and pairwise nonproportional on the contracted chart. The conditional expectation of the product of their \(r\)'s is \(1+O(p^{-1/2})\). To see this, expand into nontrivial character terms and choose a line direction outside their zero hyperplanes. Two distinct roots of the resulting one-variable factors can collide on only an \(O(p^{-1})\) fraction of parallel lines, because the forms are nonproportional. On the other lines the Weil bound applies. Two or more distinct \(\delta\)'s cost \(O(p^{-2})\), since any two distinct edges impose independent linear conditions. Thus the four closure zero indicators subtract \(4/p+O(p^{-3/2})\) in the joint moment. The single indicator subtracts \(1/p+O(p^{-3/2})\) in the marginal. The multiplicative character estimate used here and below is the standard Weil bound for a polynomial that is not a cube, with constant controlled by its number of distinct roots. See Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41.

## The connected supports

Expand the moment of \(\prod r(g_{ij})=\prod(1+f(g_{ij}))\) by choosing an edge support \(S\). A support with a vertex of degree one vanishes after averaging that independent label, because \(\sum_x f(x)=0\). There are nine remaining supports of type \(K_{2,2}\), three each of types \(K_{2,3}\) and \(K_{3,2}\), and 34 using all three rows and columns. For the last family the missing edges are a matching, of size zero through three. The empty support contributes one. Every nonempty support that survives has a single connected component containing edges, since two such components would require four rows and four columns. [Support expansion, leaf cancellation and kernel census](../lean/WholeSquareRaritySplitCorrelation.lean)

Set \(C(d)=p^{-1}\sum_x f(x)f(x+d)\) and \(A=\mathcal J(\chi,\chi)\), with \(\mathcal J(\chi,\psi)=\sum_x\chi(x)\psi(1-x)\). A cubic character has \(\chi(-1)=1\). Translation and scaling give
\[
  C(0)=2(1-1/p),\qquad
  C(d)=\frac{-2+A\chi(d)^2+\bar A\chi(d)}p\qquad(d\ne0).
\]
The mixed Jacobi sum is \(-1\), and \(A\bar A=p\). These identities follow from the inverse-character identity and the Gauss/Jacobi relation. The three nonzero character cosets have the same size, so for \(Y=A\chi(d)^2+\bar A\chi(d)\) they give \(\mathbb E Y=0\), \(\mathbb E Y^2=2p\), and \(\mathbb E Y^3=A^3+\bar A^3\). Consequently
\[
 \begin{aligned}
 K_{2,2}: \quad \mathbb E_d C(d)^2
   &=6/p-6/p^2,\\
 K_{2,3},K_{3,2}: \quad \mathbb E_d C(d)^3
   &=\frac{8(1-1/p)^3}{p}
      +(1-1/p)\frac{A^3+\bar A^3-12p-8}{p^3}
     =8/p+O(p^{-3/2}).
 \end{aligned}
\]
These are the support contributions because conditioning on the two row labels makes the column averages factor. In the first line the row-label collision contributes \(4/p+O(p^{-2})\), and the noncollision Jacobi averages contribute \(2/p+O(p^{-2})\). The leading term on \(K_{2,3}\) comes entirely from the collision. The displayed cube of the Jacobi sum can oscillate, but its contribution is at most \(O(p^{-3/2})\). [Lean Jacobi identities and exact moments](../lean/WholeSquareRaritySplitCorrelation.lean)

For a support using all three rows and columns, first condition on the three column labels.

- When the labels are distinct, each row has at least two active differences. The pair correlation or the Weil bound on the three distinct shifts gives \(O(p^{-1/2})\) per row, hence \(O(p^{-3/2})\) together.
- When exactly two labels coincide, the exceptional labels have mass \(O(p^{-1})\). Some row uses the singleton column, since the support uses all columns. It has degree at least two. If it uses only one of the repeated labels, its average is \(C(d)\). If it uses both, use \(f(x)^2=2-2\delta(x)+f(x)\). Its average is \(C(d)-2f(\pm d)/p\), since the first centred moment vanishes. This row contributes \(O(p^{-1/2})\), and the other rows are bounded.
- When all three labels coincide the mass is \(p^{-2}\), and every row is bounded.

In particular no full support adds an uncounted \(1/p\) contribution from the exceptional geometry. The total unrestricted nine-cell moment is \(1+(9\cdot6+6\cdot8)/p+O(p^{-3/2})\). The unrestricted four-cell marginal moment is \(1+6/p+O(p^{-2})\). Subtracting the zero indicators gives \(98\) and \(5\). In the ratio, the zero-indicator terms cancel at order \(1/p\). Five of the nine \(K_{2,2}\) supports remain after subtracting one per marginal, and all six \(K_{2,3}\) and \(K_{3,2}\) supports remain. Thus \(78=5\cdot6+6\cdot8\).

In the marginal the contracted graph is a triangle, whose exact conditional moment is \(1+\mathbb E_d f(d)C(d)=1+(1-1/p)(A+\bar A)/p\). This follows because the three pairs of linear forms on the triangle are independent and the nonzero cosets give \(\mathbb E[(\chi+\bar\chi)Y]=A+\bar A\). Thus the first possible oscillation in \(3M_p\) is the explicit term \(-(1-1/p)(A+\bar A)/p^2\), of order at most \(p^{-3/2}\). The combined remainder of the ratio is summable whether or not its oscillations cancel.

## Exact lifts and the primitive conditioning

At a split prime, every unit cube residue lifts to a cube. At a closure zero modulo \(p\), either all three active input roots are nonunits, of mass \(p^{-3}\), or some active root is a unit. In the latter branch the derivative \(3x^2\) of the cube map is a unit, so varying that root beyond its first digit makes the closure uniform in \(p\mathbb Z_p\). Its conditional cube probability there is \(1/[3(p^2+p+1)]\). The mass of any closure being zero at the first digit is at most \(3/p\), by fixing two active input values and using the maximal atom of the third. The union of the possible rescued zeros therefore changes the joint unit approximation by \(O(p^{-3})\). The same estimate applies to one closure. All-unit closures already imply cross primitiveness, and division by \(1-p^{-5}\) changes the joint leading expansion only by \(O(p^{-5})\).

For the exact marginal, dividing an all-nonunit triple by \(p\) preserves the event and recovers the unconditional success probability. Its mixture with the primitive three-input branch therefore has the same success probability in both branches. The other two inputs are independent, so conditioning all five inputs to be primitive leaves this limiting marginal unchanged. The two finite-depth marginals can differ. At 3 the derivative argument at precision one is replaced by the two unit classes \(\pm1\bmod9\) and the separate scaling through \(3^3\) on vanishing cells. The resulting factor is a single finite positive factor, with \(M_3=81/169\), outside the split-prime expansion. [Ramified and nonunit lifting](WholeSquareRarityLocal.md) · [Five-input conditioning](WholeSquareRarityLocalLayers.md)

## Consequence for the product

Write \(R_p=J_p/M_p^4\). The positive first-order term gives
\[
 \prod_{\substack{p\le X\\p\equiv1\ (3)}} R_p\longrightarrow+\infty,\qquad
 0<\prod_{p\equiv1\ (3)} (1-1/p)^{78} R_p<\infty .
\]
Indeed the adjusted factors are positive and equal to \(1+O(p^{-3/2})\). The unadjusted logarithms have sum \(78\sum_{p\equiv1\ (3)}p^{-1}+O(1)\). Mertens' theorem for the reduced residue class (K. S. Williams, *Mertens' theorem for arithmetic progressions*, 1974) gives the sharper asymptotic \(C(\log X)^{39}\) with \(0<C<\infty\). The inert-prime ratios have a convergent positive product, and \(p=3\) changes the constant by a single factor.

For the projected joint model itself, extracting \(3^{-4}\) at split primes still leaves the split factor \(1+98/p+O(p^{-3/2})\). At inert primes it is \(1-4/p+O(p^{-2})\). A finite positive local constant for the joint model is obtained by multiplying \(81J_p\) by \((1-1/p)^{98}\) at split primes, and \(J_p\) by \((1-1/p)^{-4}\) at inert primes. Factoring only the \(3^{-4}\) terms gives logarithmic growth of order \((\log X)^{47}\) over all primes.

These are constants for the projected local cube conditions. The physical primitive density is unbounded, and comparisons to a discrete count with all four output values integral cubes require height-uniform input beyond finite-prime CRT. The renormalized product gives neither such a count nor a uniform bound for all primitive grids. [Physical divergence and height budget](WholeSquareRarityLocalLayers.md)

## Formal scope

Lean checks the support expansion and counts, cancellation at a leaf by row Fubini, the Jacobi reindexing and inverse identities, the exact two-row moments, the repeated-label row identity, the coefficient subtraction, and the positive-product criterion. The estimates using Weil, the transfer to the actual \(p\)-adic projection probabilities, and the application of Mertens' theorem are the analytic arguments above. No finite-field residue census is used for the asymptotic.
