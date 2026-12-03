# The cubic caps on the two outer lines

For a sorted positive primitive full grid write $Z=g_{22}$. Use $U_i,r_{ij},V_j$ for the crossed integer factorization, $P=\prod_i U_i\prod_j V_j$, $L$ for the common sum of individual cubes, and $Q=P^3/\gcd(P^3,L)$ for the denominator excess. Let $\rho$ be the smaller of the two lower adjacent residual product increments, and $T$ the larger of the two residual products through $Z$. These are the quantities in the marked height bound. [Definitions](WholeSquareXiaoMarkedBudget.md)

## The physical product increment

Write
$$
 m=\min\left(\prod_jg_{1j}-\prod_jg_{0j},\ \prod_i g_{i1}-\prod_i g_{i0}\right),
 \qquad d=\gcd(P^3,L).
$$
All six physical line products contain the same factor $P$. Thus $m=P\rho$ and
$$
 Q\rho^3 d=m^3.
$$
A cubic cap on $Q\rho^3$ is exactly the inequality $m^3\le C Z^3 d$. The numerator is a difference of ordinary products of roots on adjacent physical lines. A small or supported denominator excess $Q$ can leave this numerator at its full geometric order. [Exact identity](../lean/WholeSquareXiaoOuterCofactor.lean)

## The full cofactor

Index the residual roots in physical order by $r^\#_{ij}=r_{j-i,j+i}$ and put $w_{ij}=U_{j-i}V_{j+i}$. The two outer root triples through $Z$ are exactly $f_j=w_{2j}r^\#_{2j}$ and $h_i=w_{i2}r^\#_{i2}$. For a triple $f$ write $\mathcal V(f)=\prod_{i<j}(f_j^3-f_i^3)$. Additivity lets these two lines measure all six gaps, so $\Delta=\mathcal V(f)\mathcal V(h)$.

Let $E$ be `afterInert`, $J$ its removed inert factor, and $G=\gcd(\Delta,K M)$, where $K$ is the existing mixed determinant and $M$ is `multiplier`. The determinant and other credits are all included in $M$. The exact product is
$$
 E J G=\mathcal V(f)\mathcal V(h).
$$
Consequently the cubic target requires the **entire** reduced two-line Vandermonde to satisfy $\mathcal V(f)\mathcal V(h)\le C Z^3JG$. Multiplicative size or divisibility estimates for the three-cell residual products leave the gap factors at primes where all the roots are units. In the existing full split-prime lift with cube values $1+\lambda(3i+j)$, the prime order of $E$ is $6v_p(\lambda)$, with all root and residual products units. The ordinary and mixed determinants are units. The marked complementary cube minor, before division by the unit scale, is $2\lambda(3+16\lambda)$, of order only $v_p(\lambda)$. This gives the depth of the missing gap contribution even when the marked minor is included. The lift takes place over the completion. [Full local lift](WholeSquareFaceNormChartMinimum.md#local-checks-at-full-depth) · [Cofactor and minor identities](../lean/WholeSquareXiaoOuterCofactor.lean)

An archimedean necessary condition follows from the existing after-inert aspect estimate. If the two outer triples are separated enough that $Z^{18}\le C_0\Delta$, the additional bound $E\le C_1Z^3$ gives $4096Z^{18}<C_0^4C_1^{18}$. Hence an unbounded family obeying the cubic cofactor cap must leave every uniformly separated outer region. On a region where $\Delta$ is of order $Z^{18}$, the exact quotient would require $JG$ of order at least $Z^{15}$. [Separated cutoff](../lean/WholeSquareXiaoOuterCofactor.lean)

## Eight rational roots with a large marked product

Use the existing ellipse with eight quadratic integer roots and the bottom-right cube value $W$. For $n\ge100$ on $n\equiv-1\pmod {31}$, $W$ is positive and is the largest of the nine cube values. Its positive real cube root supplies the height $Z$. The residue theorem excludes a rational root of $W$. The marked arm products away from that cell are still ordinary integers. With any compatible removed positive integer factors, the real extension has $T/Z=\max(g_{20}g_{21},g_{02}g_{12})/P$.

For each of the six removed factors choose two known entries on its crossed line. Quadratic elimination bounds their common integer divisor by a fixed nonzero constant. The proof uses a constant identity for two quadratics $f=a n^2+b n+c$, $f'=a'n^2+b'n+c'$. With $u=a'b-ab'$ and $v=a'c-ac'$, the common divisor divides $un+v$ and then $av^2-buv+cu^2$. The six selected constants have absolute value between one and $10^{40}$, so $P\le (10^{40})^6$. The proof accommodates the successive gcd removals on the eight entries and every smaller compatible choice of scale. Dividing by the primitive content of the eight roots changes their sizes by a bounded factor, since that content divides any selected constant.

The two positive physical product increments are at least $n^6$, the larger marked arm product is at least $n^4$, and $W\le10^{18}n^6$. Lean verifies that for every $C$ this progression gives a point with $m^3>CW\gcd(P^3,L)$ and $T>CZ$, simultaneously for every compatible scaling. The raw cube-gap product is at least $n^{36}$. It follows that the target on $Q\rho^3$ fails already in the large-$T/Z$ part of the eight-root relaxation. Its obstruction is the physical product increment $m$. The actual integer cofactor $E$ requires the full integer root determinants and is undefined on this progression. The separated shape and the independent split-prime calculation identify the geometric and arithmetic inputs still needed for a cubic bound on $E$ on full rational grids. [Eight-root inequalities](../lean/WholeSquareXiaoEightGap.lean)
