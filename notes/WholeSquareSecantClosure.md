# Reconstructing the common offset from the diagonal blocks

Write $g_{ij}=a+h_{ij}$ with $a=g_{00}$ and $h_{00}=0$. On an adjacent
rectangle let $M,P,Q$ be the mixed differences of $h,h^2,h^3$. Its cube
equation is $3Ma^2+3Pa+Q=0$. For the northwest and southeast blocks,
labelled $0$ and $1$, elimination gives

$$
D a=N,\qquad
D=3(M_0P_1-M_1P_0),\qquad N=M_1Q_0-M_0Q_1.
$$

In a positive increasing integral table satisfying those two cube equations,
$D>0$. For a single rectangle with roots $b_0,b_1,b_2,b_3$ and mixed
difference $m$, the quotient of the square mixed difference by $m$ lies
strictly between $b_0$ and $b_3$. The interval for the northwest block
ends where the interval for the southeast block starts. Translating all
roots changes each quotient by the same amount, so the resulting
denominator stays positive for the offset table. [Lean reconstruction](../lean/WholeSquareSecantClosure.lean)

Full cube additivity is equivalent to all four adjacent cube equations.
After recovering $a$, the northeast and southwest equations still have
to hold. In coordinates, they demand
$g_{02}^3=g_{01}^3+g_{12}^3-g_{11}^3$ and
$g_{20}^3=g_{10}^3+g_{21}^3-g_{11}^3$. [Adjacent equations](../lean/WholeSquareSecantClosure.lean)

## Obstruction for the two diagonal equations

Let $n=36t+1$ for integers $t\ge4$. The table

$$
\begin{pmatrix}
 n&9n&108n-3\\
 10n&12n&108n\\
 120n-2&120n&144n
\end{pmatrix}
$$

is positive, distinct, sorted and primitive. Its diagonal blocks are
copies of the taxicab rectangle $(1,9,10,12)$ at scales $n$ and $12n$.
Its maximal horizontal and vertical root-step divisors are $2,3$.
The two outer secant determinants before normalization are
$192n^2-198n+6$ and $324n^2-330n+6$, so both normalized determinants
grow without bound. The northeast cube equation fails throughout the
certified range. [Lean control](../lean/WholeSquareSecantClosureControl.lean)

A second control retains three of the four independent anchored cube
equations. Scale the eight roots of the fixed eight-cube example by
$n\ge5$, sort its columns, and fill the last row's middle entry with
$10688n+1$. The filled table is primitive. Its horizontal and vertical
step divisors divide $3626$ and $6384$ respectively, while the two outer
areas grow quadratically in $n$. Thus both normalized determinants
escape every fixed bound, even with those three cube equations imposed.
The single omitted equation would require
$(10688n+1)^3=1221030260423 n^3$. The left side is strictly smaller
throughout the certified range.
[Eight-cube source](../lean/WholeSquareEightGapContent.lean) · [Lean control](../lean/WholeSquareSecantClosureEight.lean)

The missing universal inequality for the earlier height cap is a bound
$D^h_{02},D^v_{02}\le L$ for one constant $L$ on every primitive full
grid, using the maximal step gcd on each axis. Enforcing the two
diagonal equations and integral reconstruction leaves unbounded
determinants. Whether enforcing both off-diagonal equations gives the
required bound for full grids remains open. [Height cap](../lean/WholeSquareCoupledSecantsHeight.lean) · [Kernel output](../evidence/WholeSquareSecantClosure.kernel.log)

## External size estimates

For the factor partition's $N_0,N_2$, the verified bounds for every
axial cube gap $H$ are $N_0^2<9H^7$ and $4096N_2^4<H^{11}$.
Also $N_2^2$ divides the product of the nine oriented ordinary steps.
The horizontal estimates are $N_0<27H^3$ and $4096N_2^4<H^9$.
The vertical estimates are $N_0<36Z^2H^2$ and $N_2^2<HZ^6$.
The global conversion uses $600Z^4<H^3$.
[Bounds](../lean/WholeSquarePhaseSize.lean) · [Identification with the partition factors](../lean/WholeSquarePhaseSizePartition.lean) · [Kernel output](../evidence/WholeSquarePhaseSize.kernel.log)
