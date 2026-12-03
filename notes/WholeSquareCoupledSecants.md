# Coupled secants on both axes

Let $Z=g_{22}$ be the largest root of a primitive sorted additive cube grid.
Let $d,e$ be positive common step divisors for rows and columns. Write
$D^h_{ik},D^v_{ik}$ for the determinants of the two consecutive root steps
in rows or columns $i,k$, after division by $d$ or $e$ respectively.
The absolute height caps are

$$
\begin{aligned}
 D^h_{01},D^v_{01},D^h_{02}\le L
   &\quad\Longrightarrow\quad Z<4608 L^{20},\\
 D^h_{02},D^v_{02}\le L
   &\quad\Longrightarrow\quad Z<4608(L+1)^{18}L^5 .
\end{aligned}
$$

Both apply at every relative spread. The caps also bound both normalized
outer root spans, since each is less than $Z$. On an unbounded family of
primitive grids at least one of the two outer normalized determinants must
escape every common fixed bound. An upper bound for these determinants
that holds on all primitive grids remains open. [Lean height caps](../lean/WholeSquareCoupledSecantsHeight.lean)

## The shared mixed block

Let $S$ and $K$ be the sum and determinant of the four adjacent mixed root
differences, and let $W_h,W_v$ be the outer root spans in the first row and
first column. Let $A_h=d^2D^h_{01}$ and $A_v=e^2D^v_{01}$.
Solving two linear equations on each step table gives
$K<A_h,A_v$ and $KW_h<SA_h$, $KW_v<SA_v$. For example, with adjacent mixed
differences $x,y,z,w$ in row order and horizontal area $B_h$ for rows $1,2$,
the first horizontal step in row $2$ multiplied by $K$ equals
$z(A_h-K)-xB_h$. Positivity forces $K<A_h$. Since $(de)^2\mid K$, this gives
$e^2<D^h_{01}$ and $d^2<D^v_{01}$. [Step identities and scale bounds](../lean/WholeSquareCoupledSecants.lean)

The **outer cube equation** $g_{00}^3+g_{22}^3=g_{02}^3+g_{20}^3$ gives
$ZS<2W_hW_v$. Combining it with the two step tables gives
$ZK^2<2SA_hA_v$. The quantitative secant bound is
$W_h^4 W_v^5\le 9d^2D^h_{02}Z^8$. Its proof compares the two exact
difference-of-cubes slopes using the monotone ratios $g_{0j}/g_{2j}$.
With the first three determinants bounded by $L$, one obtains
$Z<2L^2S$ and $d^2 D^h_{02}\le L^2$. With the two outer determinants
bounded instead, the identity
$d^2D^h_{02}=A_h+d^2D^h_{12}-K$ shows $D^h_{12}<D^h_{02}$.
Primitive divisibility gives $d\mid D^h_{02}D^h_{12}$, so $d\le L^2$.
Also $A_h\le (L+1)K$ and $A_v\le (L+1)K$, giving $Z<2(L+1)^2S$.
In both cases $S<\min(W_h,W_v)$ supplies the two width bounds for the
curvature inequality. [Relative estimate](../lean/WholeSquareCoupledSecants.lean) · [Curvature and height](../lean/WholeSquareCoupledSecantsHeight.lean)

## Step-only control

For all integers $n\ge100$, the control has positive distinct integral
roots, primitive step gcds $d=e=1$, and the shared mixed block
$6\bigl(\begin{smallmatrix}n+1&n\\n+2&n+1\end{smallmatrix}\bigr)$ of
determinant $36$. Its horizontal secants in order $01,12,02$ are
$(60,6,30)$ and its vertical ones are $(66,6,36)$. Both spans grow
without bound and $(Z-g_{00})/g_{00}$ can be arbitrarily small. The
outer cube equation already fails. In this example $ZS\ge2400n^2$
while $2W_hW_v\le2046n^2$, contradicting the inequality from that equation.
The control imposes the coupled step identities and leaves the cubic
closures free. [Lean control](../lean/WholeSquareCoupledSecantsControl.lean) · [Kernel output](../evidence/WholeSquareCoupledSecants.kernel.log)
