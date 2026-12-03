# Integral points on a product of two fixed elliptic curves

Let $G$ be the gcd of the 18 opposite-cell products in a primitive positive sorted grid. Write $T_\sigma=\prod_i x_{i\sigma(i)}$. For every fixed $B$, only finitely many eligible grids satisfy
$$
 \min_{\sigma\ne{\rm id}} T_\sigma \le B G^2.
$$
This strengthens the bound using just the cyclic permutations. It handles a bounded score for either adjacent transposition, which supplies only one finite rectangle menu. It uses Faltings's theorem on integral points of an abelian variety in addition to his theorem on rational points of a curve of genus greater than one. The assertion gives no effective height bound on the entire slice. [Primitive height and rectangle menus](WholeSquareCanonicalPrimitive.md) · [Faltings on abelian varieties, Theorem 2](https://doi.org/10.2307/2944319) · [Precise fixed-ring statement in Vojta, after Theorem 0.2](https://arxiv.org/html/math/9808055)

## From a single inversion to a fixed rectangle

Choose an inversion of $\sigma$. Reorder the rows and columns to put its rectangle in the first two rows and columns, preserving their relative orders. Use the following root notation.
$$
 \begin{pmatrix}
 sa&sb&U\\
 sc&sd&V\\
 X&Y&e
 \end{pmatrix}.
$$
Here $s$ is the positive gcd of the four corner roots. The original chosen transversal is $s^2bce$. Exchanging the two columns on that transversal gives $s^2ade$. Both transversal products are divisible by $G^2$. Thus $r=ad/(bc)$ is strictly between zero and one and has reduced numerator and denominator at most $B$. The upper-left rectangle satisfies the genus-four equation in the companion note. Faltings gives finitely many projective rectangle shapes. Hence we may fix the primitive positive integers $a,b,c,d$, while the scale $s$ remains variable. Let $L=\operatorname{lcm}(a,b,c,d)$.

Write $h=\gcd(s,X,Y)$ and $j=\gcd(s,U,V)$. These two divisibilities control the denominators.
$$
 G\mid sL,\qquad G\mid L h j .
$$
For each cell, choose an opposite cell in the fixed rectangle. Its root divides $sL$, so $G$ divides $sL$ times every root. Cancel primitiveness to prove the first divisibility. For the second, multiply one element of $(s,X,Y)$ by one element of $(s,U,V)$ and by $L$. If either element is $s$, use the first divisibility. Otherwise the two selected roots are opposite, so $G$ divides their product. A Bézout expression for each triple gcd gives the claim, including at the bad reduction primes of the elliptic curves. [Lean divisibility certificates](../lean/WholeSquareCanonicalAbelianIntegral.lean)

## The integral section

The variable pairs give rational points on the two smooth projective plane cubics
$$
 E_h:\quad Y^3-X^3=(b^3-a^3)s^3,\qquad
 E_v:\quad V^3-U^3=(c^3-a^3)s^3.
$$
Here the labels on the curves refer to the horizontal and vertical gap. Both have a rational point at infinity. Use primitive homogeneous triples
$$
 (X',Y',H)=(X,Y,s)/h,\qquad (U',V',J)=(U,V,s)/j.
$$
On $E_h\times E_v$, take the section of $\mathcal O(3,3)$
$$
 F=X'^3 J^3+U'^3 H^3-a^3 H^3 J^3 .
$$
Each $\mathcal O(3)$ restricts to a positive-degree line bundle on its elliptic factor, so $\mathcal O(3,3)$ is ample. The two affine cube coordinates vary independently, so the nonzero section $F$ defines an effective ample divisor. The ninth equation $e^3+(sa)^3=X^3+U^3$ gives exactly
$$
 F(hj)^3=(es)^3.
$$
Hence $N=es/(hj)$ is a positive integer and $F=N^3$. Indeed $(hj)^3\mid(es)^3$ already gives $hj\mid es$.

Set $K=sL/G$ and $J_0=Lhj/G$. Both are positive integers by the divisibilities above. With $A_\sigma=T_\sigma/G^2$ we have
$$
 N J_0=eK,\qquad A_\sigma L^2=bceK^2,\qquad
 1\le N\le\frac{B L^2}{bc},\quad e\le\frac{B L^2}{bc}.
$$
The inequality on $N$ uses $N\le eK\le eK^2$. In particular, if the complementary cell $e$ is the original maximum $Z$, there is an effective height cutoff as soon as the finite rectangle list is supplied effectively. The integral-points theorem is unnecessary in that orientation. [Kernel proof of the section identity and bound](../lean/WholeSquareCanonicalAbelianIntegral.lean)

For fixed shape, enlarge $S$ to contain the primes of bad reduction of the two elliptic curves and all rational primes at most $B L^2/(bc)$. The primitive projective triples extend over $\mathbb Z[S^{-1}]$, and $F=N^3$ is a unit there. The image is therefore an integral point of the complement of the indicated ample divisor in the abelian surface. Faltings's Theorem 2 gives finitely many such pairs. The divisor may be singular, and Faltings's theorem in this form requires ampleness and effectivity, with a fixed ring. No rank computation or density conjecture enters. Each pair fixes $X/s,Y/s,U/s,V/s$ and hence the positive rational value $e/s$. The two primitive integral representatives of the same normalized full grid coincide. This proves finiteness through every inversion, with no exceptional subvariety inside this slice. More generally, for a fixed rectangle ratio and a fixed finite set of primes $S_0$, it suffices to assume that the prime divisors of $N$ belong to $S_0$. There are finitely many corner shapes, and the same integral-points theorem applies separately to each. The integer $N$ itself may be unbounded in the hypothesis.

If an effective height bound $W$ for the two primitive elliptic triples is supplied for this fixed ring and shape, there is an explicit reconstruction bound $Z\le d W^2$. Indeed $D=\operatorname{lcm}(H,J)$ divides $s$. Multiplying all roots by $D/s$ gives integral fixed-corner and exterior-pair entries. The remaining entry is rational with integral cube, hence integral. Primitivity forces $s=D\le W^2$. Each exterior-pair root is at most $W^2$, because $s/H\le J$ and $s/J\le H$. The corner roots are at most $dW^2$, and the ninth root has cube $e^3=X^3+U^3-(sa)^3<2W^6$. The largest primitive shape root $d$ is at least two. The cited Faltings theorem provides no such effective $W$.

In a sorted grid, replacing an increasing pair of columns by its inversion strictly increases the transversal product, by $(bc)^3-(ad)^3>0$ on that rectangle. Consequently the minimum over the five nonidentity permutations equals the smaller of the two adjacent-transposition products $x_{01}x_{10}x_{22}$ and $x_{00}x_{12}x_{21}$ (remove inversions until only one remains). Along any sequence with $Z\to\infty$ the ratio of this minimum to $G^2$ tends to infinity. The identity permutation has no inversion. Bounding its normalized product only bounds the numerator of the rectangle ratio used above. The proof supplies no finiteness theorem under that hypothesis alone, nor for the full varying-height family.

There is a quantitative restriction even on that remaining identity case. For any ordered rectangle with roots $a',b',c',d'$ and complementary root $e'$, if $\min(b',c')\le C a'$ then $b'c'e'\le C a'd'e'$, since $d'\ge\max(b',c')$. Apply this to the two consecutive diagonal rectangles. For fixed $B,C$, there are only finitely many eligible grids with $T_{\rm id}\le B G^2$ and either $\min(x_{01},x_{10})\le Cx_{00}$ or $\min(x_{12},x_{21})\le Cx_{11}$. Equivalently, on any unbounded sequence with bounded $A_{\rm id}$, both $x_{00}/\min(x_{01},x_{10})$ and $x_{11}/\min(x_{12},x_{21})$ must tend to zero. Moreover the three ratios of the boundary differential are $A_{\rm id}/A_{(ij)}$, so every one tends to zero on such a sequence. It cannot stay on a fixed positive level of any of the three. [Exact transfer inequality](../lean/WholeSquareCanonicalAbelianIntegral.lean)

Both separations occur on the positive real fourfold. For $t>4$, take cube values $1+u_i+v_j$ with $u=(0,2t,2t^2)$ and $v=(0,t,t^2)$. The nine values are distinct and the two root ratios above are $(1+t)^{-1/3}$ and $[(1+3t)/(1+t^2+2t)]^{1/3}$. They both tend to zero. This illustrates the remaining archimedean configuration. The construction imposes no rational-root or primitive-integrality condition.

The written application uses Kummer/Riemann–Hurwitz and Faltings for the genus-four menus, and the abelian integral-points theorem. In Lean, `grid_to_fixed_chart` places the normalized grid in an explicit chart using the two gcd arguments, the ninth-root identity, and the bounded integral section. `finite_fixed_chart` proves finiteness of that chart under `AbelianIntegralFiniteness`, the stated integral-points theorem on the two elliptic curves. The finite two-rectangle and cyclic branches are also integrated in Lean. [Pinned verification](../evidence/WholeSquareCanonicalPrimitive_kernel.log)
