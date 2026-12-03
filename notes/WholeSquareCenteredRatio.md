# Centered determinant on the full real grid

Let `SortedRootGrid g` mean that the real roots are positive and pairwise
distinct, strictly increasing along each axis, and satisfy
$g_{ij}^3+g_{00}^3=g_{i0}^3+g_{0j}^3$. Write $a=g_{00}$, $Z=g_{22}$,
$D=\det(g)$, $S=\sum_{ij}g_{ij}$, and $K$ for the adjacent mixed-difference
minor. Define $J=5D-SK$.

`centered_interval` and `centered_quadratic_bound` give

$$
(9a-S)K<J<(9Z-S)K,
\qquad
|J|\le 7\,000\,000\,K\frac{(Z-a)^2}{a}.
$$

The quadratic bound is global and requires no lower bound on the axial gaps.
The constant improves the uniform linear bound $9K(Z-a)$ when
$(Z-a)/a<9/(7\,000\,000)$. Whether $J$ has a constant strict sign on this
model remains open in this work.

## Cancellation

Write the cube arguments as $A_i+B_j$, and set $s=\operatorname{mean}A+
\operatorname{mean}B$. For each axis use three linear functionals. Take the
mean of the values, the mean of the three first divided differences, and the
second divided difference. Applied to the required linear Taylor terms of
the derivatives, each operation evaluates at the same mean of its three
nodes, with the appropriate factorial divisor. This yields a $3\times3$
matrix of averaged divided differences with a uniform quadratic error from
the confluent matrix at $s$.

The determinant of the averaged matrix equals $D/\Delta$, with $\Delta$
the product of the two axial Vandermondes. Subtracting $S/5$ from each root
replaces just the upper-left entry of this matrix by $-4/5$ times itself.
The determinant of the corresponding confluent matrix is exactly zero at
every positive $s$. The estimate follows from this identity, independently
of the point in `grid_ratio_evaluation`.

Normalize $a=1$. When $Z\le101/100$, each entry error is at most
$20(Z^3-1)^2$, the absolute entry bounds are $2$, and the determinant
error is at most $1440(Z^3-1)^2$. The magnitude comparison for $K$ gives
$\Delta\le60K$, and $Z^3-1\le4(Z-1)$. These estimates give the
coefficient $6\,912\,000$. Scaling back and applying the linear bound for
$Z>101a/100$ gives the displayed global constant.

## Integral modulus

For integral roots satisfying the same sorted-grid conditions, `centered_cast`
identifies the real form with the cast of the integer $J$. If a natural
number $M$ divides $J$ and $J\ne0$, `centered_modulus_bound` gives

$$
aM\le 7\,000\,000\,K(Z-a)^2.
$$

Under the additional condition $100Z\le101a$,
`centered_modulus_shallow_width` gives

$$
M a^5 < 600\,000\,(Z-a)^8.
$$

For that last bound write $U,V$ for the two outer axial spans in cube units.
The product of the three gaps on either axis is at most one quarter of
its cube span cubed. Using $4UV\le(U+V)^2$ gives
$1024\Delta\le(Z^3-a^3)^6$. The magnitude comparison then gives
$243a^4K<20(Z-a)^6$ in the shallow range. A divisor exceeding either
applicable threshold forces $J=0$. Excluding $J=0$ on integral grids
remains a separate question.

`WholeSquareCenteredRatio_kernel.log` records the pinned Lean checks and
SHA-256 hashes for the real and integral modules.
