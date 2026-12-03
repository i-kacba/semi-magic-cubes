# Arithmetic of the two interpolation differences

Let $x=g_{00}$, $Z=g_{22}$, and write $A,B$ for the two adjacent
horizontal cube gaps and $C,D$ for the two adjacent vertical ones.
Let $s_i$ and $t_j$ be the ordinary-root interpolation weights.
The two positive discrepancies are

$$
X=(1-t_1)s_0+t_1s_2-s_1,\qquad
Y=(1-s_1)t_0+s_1t_2-t_1 .
$$

## Reduced denominators and the width near a common root scale

Use $L_s,L_t$ to clear the three reduced denominators on the
respective axes. The smallest choices are their lcms. Write $d_s,d_t$
for the reduced denominators of the two middle weights.
The positive integers $X L_s d_t$ and $Y L_t d_s$ give the lower
endpoints of the two widths. Both discrepancies are less than 1 on
every grid. [Denominator clearing](../lean/WholeSquareInterpolationArithmetic.lean)

When $Z\le2x$, the middle-root second derivative of the horizontal
weight is at most $512\min(A,B)/x^5$. In the second-derivative
formula, $0<q<p\le2$ and the polynomial bracket is at most
$256(p-q)$. Since $(p-q)=u(r-\ell)/(\ell r)$ at middle root $u$,
the factor $s(1-s)$ saves the smaller of the two root increments.
The second divided difference and the two vertical cube gaps yield

$$
X x^9\le256\min(A,B)CD,\qquad
Y x^9\le256\min(C,D)AB .
$$

For example, the first inequality and the reduced-denominator floor
give $x^9\le256 L_s d_t \min(A,B)CD$. Put
$W=L_s L_t d_s d_t\,\min(A,B)\min(C,D)ABCD$. If $W\le K Z^{17}$,
then $Z\le2^{18}256^2K$. When the denominator factors are bounded,
this covers adjacent cube gaps of order at most $Z^{17/6}$.
[Width](../lean/WholeSquareInterpolationWidthGrid.lean) · [Cutoff](../lean/WholeSquareInterpolationArithmetic.lean)

The unreduced outer-root lengths can replace the reduced clearing
factors by products. This gives a weaker power threshold than the
existing mixed-minor estimate in the balanced shallow range.
A gain from these two widths therefore needs control of the
actual reduced denominators or their lcms.

## A common numerator and the ninth root

Let $R=g_{02}-g_{00}$, $T=g_{20}-g_{00}$ and
$M=g_{02}+g_{20}-g_{00}-g_{22}$. The comparison of the two
compositions at the four corners gives

$$
 R X-T Y=M(t_1s_2-s_1t_2).
$$

It holds without an aspect restriction. Multiplying by $L_s L_t$
gives positive integral numerators $p,q$ and an integer $k$ with
$Rp-Tq=Mk$. Thus $M$ divides $Rp-Tq$. If $k=0$ the two positive
numerators have ratio $T/R$. In general $p/q-T/R=Mk/(Rq)$.
If $k\ne0$, then $|Rp-Tq|\ge M$ by positivity of the outer mixed difference.
[Corner identity and congruence](../lean/WholeSquareInterpolationArithmetic.lean)

## Range left open

The explicit real control for the fourth divided difference has
both axial gap pairs proportional to $(1,2)$, bounded $Z/x$, and
all six cube gaps of order $Z^3$. Its three integral anchors
include a coprime pair. The factor
$\min(A,B)\min(C,D)ABCD$ alone grows as $Z^{18}$ there.
Consequently the width cutoff cannot cover that scale by a bound
on the real shape or on the adjacent gap ratios alone. The corner
identity holds on this model, and the signs of both discrepancies
follow from convexity. The integrality of all nine roots and the
resulting rational denominators would have to provide an additional
restriction. [Real control](../lean/WholeSquareTensorCurvatureControl.lean) · [Rank and signs](../lean/WholeSquareInterpolationRank.lean)
