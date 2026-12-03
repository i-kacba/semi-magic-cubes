# Primitive height from normalized horizontal steps

Let $g$ be a positive, distinct, sorted additive grid of nine integral cube
roots, with gcd of the roots equal to one. Write $Z=g_{22}$. Choose any
positive integer $d$ dividing all six adjacent horizontal root steps and set
$u_i=(g_{i1}-g_{i0})/d$, $v_i=(g_{i2}-g_{i1})/d$.
The normalized first-row span is $B=u_0+v_0$. Then

$$
 B\ge 9,\qquad
 2Z<\min(\Delta_{01},\Delta_{12})B^3,\qquad
 16Z<B^5,
 \qquad \Delta_{ik}=u_i v_k-u_k v_i.
$$

The same statements apply to columns. At primitive heights with
$16Z\ge T^5$, **both** normalized spans exceed $T$, for any positive common
step divisor on each axis. A uniform bound on either normalized span,
with the axis allowed to vary with the grid, would give an absolute primitive
height bound. The proof covers shallow and wide grids. A uniform bound on
the smaller normalized span remains open. [Lean theorems](../lean/WholeSquareArchimedeanCap.lean)

## Secant determinant and common scale

Write $a_i=g_{i0}$. Expanding the equal horizontal cube gaps across rows and
dividing by $d$ gives
$u_i a_i^2\equiv u_k a_k^2$ and $v_i a_i^2\equiv v_k a_k^2\pmod d$.
If $3\mid d$, divide by $3d$ because the remaining terms are multiples
of $3d^2$. If $3\nmid d$, cancel the factor three modulo $d$.
Eliminating either base square shows $d\mid\Delta_{ik}a_i^2$ and
$d\mid\Delta_{ik}a_k^2$. For any pair of secant determinants covering all
three rows, their product multiplied by each $a_i^2$ is therefore divisible
by $d$. The three base squares together with $d$ have gcd one by primitivity,
so $d$ divides that product. [Congruences and scale divisibility](../lean/WholeSquareArchimedeanCap.lean)

The integer secant area of rows $0,2$ equals $d^2\Delta_{02}>0$.
The secant estimate gives $2\Delta_{02} Z<d B^3$, using
$4u_0v_0\le B^2$ and $g_{00}+g_{02}<2Z$.
Substitute either product bound on $d$ containing $\Delta_{02}$, then
cancel this positive factor. The steps $u_i,v_i$ strictly decrease with $i$,
so $\Delta_{01}+\Delta_{12}\le v_0(u_0-u_2)<u_0v_0\le B^2/4$.
This yields the fifth-power height bound.
For $B\le 8$, step order and positive secant areas leave four ordered
patterns. Each has a unit drop in a step between rows $0,1$, forcing
$6\mid d$ by the mixed-difference congruence, and
$d\mid\Delta_{01}\Delta_{12}\in\{1,4\}$. [Secants](../lean/WholeSquareSecantArea.lean) · [Height and width proofs](../lean/WholeSquareArchimedeanCap.lean)

## Controls

- The primitive Pell rectangles have horizontal steps $9$ and $3$ and
  normalized first-row span $3$. Their largest root is unbounded, with
  $2(Z-a)>a$ for the least root $a$. Thus a single wide rectangle cannot
  yield the corresponding height bound. [Lean control](../lean/WholeSquareArchimedeanCapControl.lean)
- The eight-cube Pell family has unbounded axial cube gaps with common
  cube-gap gcd one. The congruence calculation for three full rows uses the
  second horizontal step in the row with the missing root. The fixed eight-cube
  control has an explicit noncube in that cell. [Eight-cube controls](WholeSquareEightGapContent.md) · [Kernel output](../evidence/WholeSquareArchimedeanCap.kernel.log)
