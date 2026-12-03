# Diagonal reconstruction and the two omitted cubes

Let $g$ be a positive, strictly row- and column-increasing integral
cube-root grid. Write $g=a+s h$ with $h_{00}=0$ and $s>0$. For each
adjacent rectangle write $M_{ij}$, $P_{ij}$, $Q_{ij}$ for its mixed
differences on $h$, $h^2$, $h^3$, with the northeast and southwest
signs positive. Its cube equation is

\[
3M_{ij}a^2+3P_{ij}as+Q_{ij}s^2=0.
\]

Put $D=3(M_{00}P_{11}-M_{11}P_{00})$ and
$N=M_{11}Q_{00}-M_{00}Q_{11}$. The two diagonal rectangles give
$D>0$ and $Da=sN$. Let $C_{ij}=3M_{ij}N^2+3P_{ij}ND+Q_{ij}D^2$.
In the positive chart, the four cube equations are equivalent to $C_{00}=0$
and the two degree-seven equations

\[
3(M_{00}P_{ij}-M_{ij}P_{00})N
 +(M_{00}Q_{ij}-M_{ij}Q_{00})D=0,qquad
(i,j)\in\{(0,1),(1,0)\}.
\]

The corresponding southeast expression vanishes identically.
At the recovered anchor the two off-diagonal equations prescribe the
cubes of the two omitted roots separately:

\[
g_{02}^3=g_{01}^3+g_{12}^3-g_{11}^3,\qquad
g_{20}^3=g_{10}^3+g_{21}^3-g_{11}^3.
\]

At $D=0$ all four cleared equations vanish exactly when $N=0$ or all
four $M_{ij}$ vanish. Positive sorted diagonal cube rectangles exclude
this locus. On the positive chart, a distinct sorted primitive integral
offset table lifts to a primitive integral root grid with
$(a,s)=(N,D)/\gcd(D,N)$. [Chart and exceptional locus](../lean/WholeSquareSecantElimination.lean)

## Saturation and conditional height

For a primitive full grid, the seven roots in the two diagonal rectangles
already have gcd one. Each omitted cube $g_{02}^3,g_{20}^3$ is an integral
combination of three retained cubes. This proves saturation by testing primes.
If the seven retained differences from $a$ have a common positive divisor
$s$, use $h$ for the corresponding normalized offsets on those seven cells.
Then $s=D/\gcd(D,N)$ and $a=N/\gcd(D,N)$ for these offsets.
When the same scale covers all nine offsets, every normalized
$M_{ij}$ is divisible by $s$ and $D$ is divisible by $s^2$.

Let $X=h_{22}$, $Z=g_{22}$. The two retained mixed differences in the
root grid are divisible by $s^2$. Thus the positive normalized
$M_{00}$ and $M_{11}$ each are divisible by $s$, and their sum is
less than $X$. The northwest rectangle area inequality then gives
$g_{11}<2h_{01}h_{10}$. With $E=h_{11}<X$, this yields

\[
Z=g_{11}+s(X-E)<2E^2+X(X-E)<2X^2.
\]

Take $s$ to be the gcd of the seven differences to minimize $X$.
The remaining hypothesis for a universal height cap by this argument is a
uniform bound on that primitive diagonal width for actual nine-cube grids.
[Saturation, scale, and quadratic height](../lean/WholeSquareSecantEliminationSaturation.lean)

## The complementary chart

The other seven-cell chart omits $(0,0)$ and $(2,2)$. Its retained set is
primitive because the cubes at these two corners are combinations of cubes
in the middle row and column. For its maximal scale $t$ let

\[
Y=\frac{\max(g_{12},g_{21})-\min(g_{01},g_{10})}{t}.
\]

The mixed differences in the two off-diagonal rectangles are multiples
of $t^2$. The rectangle area bound gives $g_{12},g_{21}<2Y^2$, and the
southeast cube equation gives $Z<3Y^2$. Thus
$Z<\min(2X^2,3Y^2)$. It suffices to bound $\min(X,Y)$ on all full grids.

Anchor both charts at $g_{11}$. Their union is the full grid, and their
intersection is the middle row and column. The full root-difference gcd
is $\gcd(s,t)$, and each intersection difference is divisible by
$L=\operatorname{lcm}(s,t)$. With
$v_{ij}=g_{i1}+g_{1j}-g_{11}$, the four corner equations give

\[
g_{ij}^3-v_{ij}^3
=-3(g_{i1}-g_{11})(g_{1j}-g_{11})(g_{i1}+g_{1j}).
\]

Every corner error is divisible by $L^2$. After division by the positive
sum $g_{i1}+g_{1j}$ these errors satisfy a rank-one product identity.
For a divisor $e$ of $L$ coprime to both displacements $g_{02}-v_{02}$
and $g_{20}-v_{20}$, $e^2$ divides both quadratic norms.
Put $u=g_{02}v_{20}$ and $w=g_{20}v_{02}$. Cancelling the quadratic
terms gives the divisibility

\[
e^2\mid (u-w)(u+w+v_{02}v_{20}).
\]

The resulting factors still depend on the unknown root sizes. The
divisibility provides no uniform bound on $\min(X,Y)$ here.
[Complementary chart and joint constraints](../lean/WholeSquareSecantEliminationOtherChart.lean)

## Elimination and descent

The prescribed cubes of the two missing cells belong to the ring of the
retained shape and reconstructed anchor. Over any such coefficient ring
$R$, adjoining the two roots gives an injective map from $R$ into the
successive quotients by the monic cubics. Equivalently,
$(U^3-P,V^3-Q)\cap R=(0)$ in $R[U,V]$. This also applies after inverting
the denominators of the chart. The arithmetic requirement is that both
cube roots belong to the original rational or integral lattice.
[Elimination ideal](../lean/WholeSquareSecantEliminationResultant.lean)

Two full primitive grids sharing the normalized seven-cell diagonal
shape coincide. The reduced diagonal denominator gives the same scale
and anchor, and the two omitted cube equations then determine both
omitted roots. A descent based on rescaling or translating the same
shape cannot lower the primitive height. In fact, a single retained cube
rectangle already fixes its translation after the scale is fixed.
Subtracting the two translated cubic balances gives
$3e(Q+Q')=0$, where $e$ is the shift and the two square mixed
differences $Q,Q'$ are positive.
[Shape uniqueness](../lean/WholeSquareSecantEliminationOtherChart.lean)

## Pell controls

- Dilate the fixed reflected-chord and doubled-tangent Pell seed by $n$,
  and perturb only the northeast root by $+1$. This yields primitive
  offset tables with three exact closures, an integral reconstructed anchor,
  and unbounded $\gcd(D,N)$ and offset width. The northeast cubic residual
  is negative and congruent to $1\bmod n$, while its cleared polynomial is
  divisible by $D^2$. The factor $D^2$ comes from clearing the
  denominator. [Raw content control](../lean/WholeSquareSecantEliminationControl.lean)
- Varying the Pell index also gives an obstruction **after diagonal
  saturation**. Clear the eight Pell roots primitively and fill the
  northeast root with $d+1$, where $d=L(c+3)$ is the upper-right
  root of the scaled original Pell rectangle. All nine roots are
  positive and distinct, both diagonals and the southwest rectangle
  close, and the seven diagonal roots have gcd one. Any diagonal
  difference divisor $s$ divides $9L$, where $L$ is the clearing
  scale. The full root span exceeds $La$, so $9X>a>n$.
  For any choice of two cells to omit, the remaining seven contain a
  positive root gap at most $9L$ and a root gap greater than $La/2$.
  Thus every normalized width $W$ of every seven-cell chart satisfies
  $18W>a>n$.
  The chosen northeast root cubes strictly below its prescribed value.
  The argument leaves open whether that prescribed value ever has a
  different integral cube root. [Saturated width control](../lean/WholeSquareSecantEliminationPell.lean)
