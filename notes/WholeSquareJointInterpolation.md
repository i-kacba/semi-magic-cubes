# Interpolating three rows at the largest root

Let $D=\det(g)$, let $K$ be the determinant of the four adjacent
mixed root differences, and let $Z=g_{22}$. The shifted determinant
$E=D-ZK=\det(g-Z)$ is **strictly positive** for every positive
sorted real additive cube grid. Here $g-Z$ subtracts $Z$ from
every entry. On an integer grid $E$ is therefore a positive integer.
[Interpolation lemma](../lean/WholeSquareJointInterpolation.lean) · [Integral form](../lean/WholeSquareJointInterpolationIntegral.lean)

Use three ordered abscissas $x$ from one column and write the other
two roots as $y=(x^3+H)^{1/3}$ and $z=(x^3+L)^{1/3}$, with $H<L$.
At the last abscissa $X$, put $Y=y(X)$, $W=z(X)$,
$u=Y-X$, and $v=W-X$. The affine combination $v y-u z$ has
second derivative

\[
2xuv\left(\frac{X^2+XY+Y^2}{y^5}
          -\frac{X^2+XW+W^2}{z^5}\right).
\]

The bracket is positive for $x\le X$. The ratio $y/z$ is bounded
above by $Y/W$, and
$(X^2+XY+Y^2)W^2>(X^2+XW+W^2)Y^2$. With the last column
as abscissa, both $u$ and $v$ are negative. The positive second
divided difference at the three rows is the shifted determinant
divided by their positive root Vandermonde.
[Curvature and determinant identity](../lean/WholeSquareJointInterpolation.lean)

## The weighted inequality and strip contents

For the first column as abscissa, put
$b=g_{01}$, $c=g_{10}$, $U=g_{20}$, $V=g_{02}$.
Let $\Delta_H$ be the product of the three horizontal cube gaps
and $V_R$ the product of the three first-column root gaps.

Now $u,v>0$ and $Hv\le Lu$, $U^2u\le H$. The inequality
$(y^{-5}-z^{-5})y^8\le5(z^3-y^3)$ bounds half the second
derivative by $5\Delta_H/(U^2b^7)$. The same interpolation gives

\[
U^2 b^7 E < 5\Delta_H V_R .
\]

The strict inequality uses $D-ZK<D-UK$. The three first-column
chord norms give $c^2U^4 V_R\le\Delta_V$, with $\Delta_V$ the
vertical cube-gap product. Transposing yields the other weight.
[Weighted interpolation](../lean/WholeSquareJointInterpolationWeighted.lean) · [Cube-gap conversion](../lean/WholeSquareJointInterpolationIntegral.lean)

Two distinct strips through $(2,2)$ with positive contents $d,e$
retain those contents after the shift. Their row or column factors
give $(de)^2\mid E$, since the two contents are coprime. Also $de\mid Z$.
Together the two orientations give the strict cutoff

\[
\max(c^2U^6b^7,\ b^2 V^6 c^7)(de)^2 < 5\Delta_H\Delta_V .
\]

The older determinant estimate puts $g_{00}^{15}$ on the left.
The new weight can grow relative to that power when the middle
roots and outer endpoints separate from the least root. Translating
by the integer $Z$ preserves the common divisors of $D$ and $K$,
so reducing $(D-ZK)/K$ supplies no further denominator credit.
[Two-axis cutoff and divisibility](../lean/WholeSquareJointInterpolationIntegral.lean)

## Wide shape still admitted by the cutoff

Take real cube nodes with row summands $(1,8,t^3)$ and column
summands $(0,26,8t^3)$. For $t\ge100$ all nine positive real roots
are distinct, ordered, and close every rectangle. Here the three
roots at the smaller ends are $g_{00}=1$, $b=3$, $c=2$, and the
first-column endpoint is $U=t$. Both last cube gaps grow, while
the northwest rectangle stays fixed.

On this family the two-axis cutoff holds even with $Z^2$ in
place of $(de)^2$. Thus the weighted estimate and the full
possible credit of two corner strips leave this shape open.
This tests the cutoff on real roots with all cube equations;
integrality of all nine roots remains the additional constraint.
[Wide control](../lean/WholeSquareJointInterpolationWide.lean)
