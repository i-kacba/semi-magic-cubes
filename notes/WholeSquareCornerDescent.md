# Simultaneous four-twist corner reduction

For each of the nine positive roots $z_v$, use the four neighbors in its row and column. On the twist of gap $d_s m_s^3$, the marked pair has coordinate $z_v/m_s$. Together the four incident scales remove the common factor $h_v=\gcd(z_v,\operatorname{lcm}_{w\sim v}z_w)$. Put $u_v=z_v/h_v$, $Z=\max_v z_v$. Both the twists and the height vary. [Four-twist identity](../lean/WholeSquareIntegralTwistNinth.lean) · [Simultaneous map](../lean/WholeSquareCornerDescent.lean)

**The height map stops after one step.** For adjacent cells $v,w$, their common gcd divides both $h_v$ and $h_w$. Consequently $u_v,u_w$ divide the coprime integers obtained by removing that gcd from $z_v,z_w$. Reducing the array $u$ again leaves every entry unchanged. When the original maximum is unique, the maximum strictly decreases precisely when that root shares a prime with one of its four neighbors. On a primitive full grid with $Q=1$, every actual gap is cube-free, so every adjacent pair is already coprime and the map fixes all nine original roots. [Height criterion and idempotence](../lean/WholeSquareCornerDescent.lean) · [Integral case](../lean/WholeSquareCornerDescentGrid.lean)

If the reduced cubes still satisfy the rectangle equations, two unchanged opposite corners force both cross corners to remain unchanged because the increases back to the original cubes are nonnegative and have equal opposite sums. An unchanged transversal then forces the entire grid to remain unchanged. The primitive eight-root example with rows $(798,7980,4424),(7182,9576,7700),(10431,11799,*)$ shows where gluing needs the ninth equation. Regardless of the root assigned to $*$, the first two rows and columns reduce to $(1,5),(3,2)$. The opposite cube sums are 9 and 152. All four of these residuals depend solely on the eight known roots. The required missing value is a noncube modulo 73. [Closure theorem](../lean/WholeSquareCornerDescentGrid.lean) · [Eight-root face](../lean/WholeSquareCornerDescentControl.lean) · [Primitive witness and noncube](../lean/WholeSquareEightGapContent.lean)

**A common integer bounds the three-row overlap.** Let $r_i=\prod_j u_{ij}$, $U=r_0r_1r_2$, $L=\operatorname{lcm}_i r_i$, $B=\gcd_i r_i$, and $M=\operatorname{lcm}_{i<k}\gcd(r_i,r_k)$. Let $S$ be the common sum of three cubes using each row and column once. For every full grid,
$$
 U=L M B,\qquad B^3\mid S,\qquad U^3\le 3Z^3(L M)^3.
$$
For each prime the three factors $L,M,B$ retain the largest, middle and smallest row-product exponents. A prime power in $B$ concentrates in one residual in each row. Coprimality within columns puts those three cells on one transversal, whose sum is $S$. Thus $B^3\mid S$ simultaneously across all the transversals, including when every strip content is one. [Product and divisibility proofs](../lean/WholeSquareCornerDescentProduct.lean)

For each omitted cell $w$, let $P_w$ be the product of the residual gcds of the two opposite pairs in its complementary two-by-two face. The two gcds are coprime, and $P_w^3\mid S-z_w^3$. For each pair of rows, every prime power in their common row-product gcd occurs in some $P_w$ with $w$ in the remaining row. Multiplying over all three row pairs gives the further divisibility

$$
 (M B^2)^3 \mid \Bigl(\prod_w P_w\Bigr)^3 \mid \prod_w(S-z_w^3).
$$

[Pair-product certificate](../lean/WholeSquareCornerDescentPairs.lean)

**What remains open.** There is no bound here for $LM$ giving a power saving for $U$, or an inequality converting the corner estimate into $TQ^4\le C Z^{11}$ or an absolute bound on the least gap. Finiteness on each fixed tuple of six twists would leave the set of tuples unbounded. The finite-place relaxation illustrates the missing rationality condition. For $n\ge30$, take the values $1+3(n\#)(30+a_i+b_j)$, with $a=(0,1,11)$, $b=(0,5,19)$. The nine values are pairwise coprime, have the exact additive rectangles and globally cube-free gaps, and admit simultaneous integral cube roots at each prime $p\le n$. Their maximum $V$ and gap scale can grow arbitrarily, while the value product is at least $V^9/2^9$. Applying the content calculation to these integer values gives $M=B=1$ and puts their whole product in $L$. Rational cube roots at all nine cells remain unproved. [Local and archimedean controls](../lean/WholeSquareCornerDescentControl.lean) · [Pinned kernel transcript](../evidence/WholeSquareCornerDescent.kernel.log)
