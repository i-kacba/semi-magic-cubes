# Rank of the six ordinary-root interpolations

Every positive sorted real additive cube grid has six independent
interpolation rows. The middle-row weight lies strictly below the
interpolation of the two outer-row weights:

$$
s_1 < (1-t_1)s_0+t_1s_2.
$$

Here $s_i=(g_{i1}-g_{i0})/(g_{i2}-g_{i0})$ and
$t_j=(g_{1j}-g_{0j})/(g_{2j}-g_{0j})$.
[Linear independence and rank](../lean/WholeSquareInterpolationRank.lean)

## Convexity at the middle root

Fix positive adjacent horizontal cube gaps $A,B$. At middle root $x$
put $\ell=(x^3-A)^{1/3}$, $r=(x^3+B)^{1/3}$ and
$s=(x-\ell)/(r-\ell)$. For $x^3>A$ define $p=x/\ell>1$,
$q=x/r\in(0,1)$, $L(v)=v+v^2$, and $F(v)=v^4+2v^5-v^2$.
The two root derivatives are $x^2/\ell^2$ and $x^2/r^2$.
Differentiating gives

$$
\frac{x^2s''}{s(1-s)}
 =F(p)-F(q)+(1-2s)(L(p)-L(q))^2.
$$

If $s\le1/2$, the last summand is nonnegative, and $F(p)>F(q)$
follows from $p^4\ge p^2$, $q^4\le q^2$, and $p^5>q^5$.
If $s>1/2$, then $r<2x-\ell<2x$, so $q>1/2$. In that region,

$$
\begin{aligned}
\frac{F(p)-F(q)-(L(p)-L(q))^2}{2}
={}&(1-q)(q^4+2q^3+3q^2+q-1)\\
 &+(p^3-1)(p^2-1)+(L(p)-2)L(q)>0 .
\end{aligned}
$$

The first factorized term is positive since
$3q^2+q-1>1/4$. The other two terms are nonnegative.
Using $1-2s=-1+2(1-s)$ gives $s''>0$ in this case as well.
Take $x_0=g_{01}$, $x_1=g_{11}$, and $x_2=g_{21}$.
The left and right gaps are fixed through the three rows, so
the strict convexity at $x_1=(1-t_1)x_0+t_1x_2$ proves the weight
inequality. [Derivatives and sign](../lean/WholeSquareInterpolationConvex.lean)

## The right-hand corners suffice

A dependence with row multipliers $R_i$ and column multipliers $C_j$
gives $C_1=-R_1$ from the center. The side midpoints give
$R_0=-(1-t_1)R_1$, $R_2=-t_1R_1$, $C_0=(1-s_1)R_1$,
and $C_2=s_1 R_1$.
Adding the equations at $(0,2)$ and $(2,2)$ gives

$$
 R_1\big[(1-t_1)s_0+t_1s_2-s_1\big]=0 .
$$

Strict convexity forces $R_1=0$ and all six multipliers vanish.
Equivalently, the coefficient sums of the two right corners
in the two interpolation compositions are already distinct.
The proof applies over the reals and uses positivity and strict
ordering along each axis. [Rank certificate](../lean/WholeSquareInterpolationRank.lean)
