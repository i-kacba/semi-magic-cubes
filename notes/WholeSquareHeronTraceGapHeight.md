# Height from a difference of linked Heron traces

In the original semimagic ordering choose two rows and two columns. Write \(b=xy,\ c=uv\) for the products of the two integer roots in each selected column, \(k=|b-c|\), \(L=b^3-c^3\), and \(q=b^2+bc+c^2\). The two signed traces omitting the opposite selected columns differ by \(2L\), up to their order. Let \(Z\) and \(m\) be the largest and smallest of all nine roots. For every such rectangle,
\[
            (mZ)^2<q,\qquad 3Z^2+k^2<q,\qquad |L|=kq .
\]
These estimates apply to all labelled positive, distinct integral root grids with common row and column cube sums, at either sign of the discriminant. Primitivity is only used to specify the population in the finiteness equivalence. [Formal statements](../lean/WholeSquareHeronTraceGapHeight.lean)

## The two estimates

Let \(S\) be the common sum. The four selected cube entries sum to \(S\) plus the cube in the complementary row and column. The row containing \(Z\) gives \(S\ge Z^3+2m^3\). For any pair of roots \(x,y\ge m\), the nonnegative product \((x^3-m^3)(y^3-m^3)\) gives \(m^3(x^3+y^3)\le(xy)^3+m^6\). Applying this to the two columns yields \((mZ)^3+m^6\le b^3+c^3\). Squaring and using \((b^3+c^3)^2\le(b^2+bc+c^2)^3\) proves the first inequality.

The earlier corner-product bound gives \(Z^2<bc\), since \(bc\) is the product of the four selected roots. Substitution in \(q=3bc+(b-c)^2\) gives the second inequality. Difference-of-cubes factorization gives \(|L|=kq\), including at \(k=0\). [Corner-product theorem](WholeSquareRarityCornerProduct.md)

## Coverage and effective range

For any two columns at least one of the three row pairs has \(k>0\). Otherwise the three pairwise products in those columns agree. The product of the two readings through row zero, divided by the reading from the other two rows, recovers the square of the row-zero root. Its positivity forces equal roots in distinct columns, contrary to physical distinctness.

If at least one nonzero gap on a grid satisfies \(|L|\le K\) for a natural number \(K\), then \(3Z^2<K\). The whole grid is in the box of positive roots at most \(\lfloor\sqrt{\lfloor(K-1)/3\rfloor}\rfloor\). Thus finiteness of the set of labelled primitive grids is equivalent to existence of one common \(K\) covering a freely chosen nonzero gap on every grid. In the forward implication one takes a maximum over the finite set of grids. The reverse implication injects grids into a finite product of bounded integers. All parts of this reduction, including nonzero-gap coverage, are kernel proofs.

The missing upper bound is on the *smallest nonzero* \(|L|\) over the available positions of each primitive grid. A fixed gap gives an effective range. The inequalities above give no absolute \(K\). The complementary counting result bounds multiplicity within the support of \(L\). [Divisor fibres and joint incidence](WholeSquareHeronLinkedTraces.md) · [Pinned axiom audit](../evidence/WholeSquareHeronTraceGapHeight.kernel.log)

