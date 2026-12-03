# The numerator after omitting one axis gap

Let $W=(K\det g)^2J$, $N=N_1=\Delta^2/\gcd(\Delta^2,W)$, and
$\operatorname{rem}(a,b)=a/\gcd(a,b)$. For any of the six positive gaps $H$ one has
$H\mid\Delta$ and $H\le Z^3$. For any integer $k$,

$$
\begin{aligned}
\operatorname{rem}(N,H^2)\mid k
&\iff N\mid H^2 k\iff\Delta^2\mid W H^2 k\\
&\iff (\Delta/H)^2\mid Wk
\iff \operatorname{rem}((\Delta/H)^2,W)\mid k .
\end{aligned}
$$

The two positive numerators are equal. Denote this value by $R_H$. [Lean](../lean/WholeSquareOmittedGapNumerator.lean) · [Pinned audit](../evidence/WholeSquareOmittedGapNumerator.kernel.log)

## The three choices on one axis

Use the gap order $H_0,H_1,H_2$ with $H_1=H_0+H_2$. Put
$A=\gcd(H_0,H_2)$, $h_i=H_i/A$, $M=\operatorname{rem}(N,A^2)$
and $P_i=\gcd(M,h_i^2)$. The three $h_i$ are pairwise coprime
because the two adjacent normalized gaps are coprime and their sum
is the normalized outer gap. The factors $P_i$ are therefore pairwise
coprime divisors of $M$. With $C=M/(P_0P_1P_2)$, one has

$$
R_{H_i}=C\prod_{j\ne i}P_j .
$$

The smallest numerator on the axis takes the largest overlap as an
integer. Equivalently it is the product of $C$ and the two smallest
overlaps. This accounts for arbitrary prime support and depths
distributed among different gaps. Transposition gives the same formula
for the other axis. [Lean](../lean/WholeSquareOmittedGapAxis.lean)

## The opposite norm blocks

For the positive horizontal gap $H$ opposite column $j$, let $V_i$
be the signed vertical gap opposite row $i$.
Write $B_{ij}$ for the product of the four face norms in the complementary
block and $M_{ij}$ for its signed norm minor divided by the pivot root.
The determinant identity of that block gives

$$
D^2(V_i B_{ij})^2=(\Delta/H)^2M_{ij}^2 .
$$

Consequently, for each of the three rows $i$,

$$
R_H=\operatorname{rem}((V_i B_{ij})^2, M_{ij}^2 K^2 J).
$$

Taking gcds over the three pivots gives the exact formula

$$
R_H=\operatorname{rem}\!\left(
\gcd_i (V_i B_{ij})^2,\;
K^2J\,\gcd_i M_{ij}^2
\right).
$$

In particular $R_H$ divides the first gcd, with the minimizing pivot
allowed to vary by prime. The same identities apply after transposition.
[Lean](../lean/WholeSquareOmittedGapNorm.lean)

## What survives in full local grids

At any split prime $p$, consider an additive integer value table whose
entries are $1\bmod p$ and whose axial gaps are nonzero. The Fourier
lift has all nine roots in $\mathbb Z_p$. The mixed minor and the
ordinary determinant are units. For each cube gap, precisely one
ordinary root difference has the full gap depth. The other two
are units. If $s$ is the sum of all six gap depths and $h$ is the
depth of the omitted gap, the local weight has order $s$ and the
remaining numerator depth is

$$
2(s-h)\mathbin{\dot{-}}s=s\mathbin{\dot{-}}2h ,
$$

where $\dot{-}$ is truncated subtraction. The formula allows unequal
depths on the two axes and on their primitive gaps. It applies at
each split place separately when one value table has those congruences.

For example, set the nine values to $1+L(3i+j)$. At every chosen split
prime dividing $L$, all six gaps have depth $s_p=v_p(L)$ and every
omission leaves depth $4s_p$. Taking $L$ supported on any chosen finite
set of split primes gives local residual product $L^4$ simultaneously
for all six choices. Its growth exceeds the square of the height
$(1+8L)^{1/3}$ of the real cube readings. This also happens with each
selected prime power below that height, for example with
$L=(7\cdot13\cdot19\cdot31)^n$ since $31^3<7\cdot13\cdot19\cdot31$.
The roots in these tests are selected in separate completions.
An absolute or subquadratic bound for the minimum on primitive rational
grids remains open. [Lean](../lean/WholeSquareOmittedGapLocal.lean) · [Independent depth choices](WholeSquareBiaxialLinearIndex.md)
