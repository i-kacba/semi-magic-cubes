# Height from the root increments across one pair of columns

Write the sorted additive grid as \(x_{ij}^3=A_i+B_j\). Choose any two columns and let \(H>0\) be the common difference of their cube values. In row \(i\) let the two roots be \(t_i,t_i+h_i\), where \(h_i>0\). The three \(h_i\) are distinct: for fixed \(H\), the function \((t^3+H)^{1/3}-t\) is strictly decreasing for \(t>0\), and the three starting roots are distinct. Transposition gives the same statements for every pair of rows.

## An effective bound using all three increments

Let \(K=\max_i h_i\) for the **one chosen pair** and let \(Z\) be the largest of all nine roots. Then

\[
 Z < H^{3/4},\qquad \log(4H)\le 12^{17172} K^{36450}.
\]

First, \(v^3-u^3=(v-u)(v^2+vu+u^2)>v^2\) for positive integers \(u<v\). The six roots in our two columns are below \(H^{1/2}\). Any gap \(V\) between two rows therefore satisfies \(0<V<H^{3/2}\). It is the same gap in the third column, so both of its roots are below \(V^{1/2}<H^{3/4}\). Each root of that column belongs to such a pair.

For the logarithmic bound put \(s_i=2t_i+h_i\). The identity \(4H-h_i^3=3h_i s_i^2\) gives an integral point on

\[
 f(X)=bY^2,\qquad f(X)=\prod_{i=0}^2(X-h_i^3),\quad b=27h_0h_1h_2,
 \quad X=4H,\quad Y=s_0s_1s_2.
\]

The monic integral cubic has three simple roots. Each coefficient and \(b\) have absolute value at most \(K^9\), since \(K\ge3\). Apply Bérczes–Evertse–Győry, Theorem 2.2, to the rational field with its infinite place as the only place in \(S\). Their parameters are \(n=3, s=d=1, |D_K|=Q_S=1\) and \(\hat h\le9\log K\). Formula (2.6) yields \(h(X)\le 12^{212\cdot81}\exp(50\cdot81\hat h)\), as claimed. This bounds the entire square effectively once the three increments of a single column pair are bounded. It applies at arbitrary starting roots and also bounds the third column. The argument supplies no uniform numerical bound on \(K\). [Bérczes–Evertse–Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4)

## Which ratios occur in a single rectangle?

Fix a rational `q > 1`. There are positive integers `a < b < c < d` with `a³+d³=b³+c³` and `b−a=q(d−c)` if and only if `q=u²+3v²` for rational `u,v`. After normalizing the smaller increment to one, every represented ratio admits infinitely many different least roots. A ratio with denominator prime to three and residue two modulo three is impossible. For example, 2 is excluded, while 7 occurs for `(9,16,33,34)`. [Kernel equivalence and exclusions](../lean/RatioNormConic.lean)

For normalized increments `1,q`, put `U=2x+1` and `V=2y+q`. The common cube gap gives `3(U²−qV²)=q³−1`. Multiplication of binary norms and the identity `1−q³=1²−q·q²` convert this equation to `A²−qB²=−3`, which gives the stated quadratic form. The reverse construction also orders the four roots strictly and clears denominators. [Positive lifts](../lean/RatioPositiveLifts.lean)

## A finite test using only two increments with square ratio

Suppose just two increments \(h<k\) in the chosen column pair have square ratio. Uniquely write \(h=d r^2, k=d s^2\) with \(0<r<s\) coprime integers. Write \(x,y\) for the starting roots paired with \(h,k\) respectively. The two formulas for \(4H\) give

\[
 U^2-V^2=N=\frac{d^2(s^6-r^6)}{3},\quad U=r(2x+h),\quad V=s(2y+k).
\]

Thus \(N\) must be a positive integer. For each factorization \(N=uv\) with \(0<u<v\), use \(U=(u+v)/2, V=(v-u)/2\) and retain only positive integral roots. Also \(U\le(N+1)/2\), whence \(16H\le3d(N+1)^2+4h^3\). The rectangle equation implies \(6\mid k-h\) because every cube is congruent to its root modulo six. These tests depend only on the two specified increments.

For each resulting rectangle, let its known values be \(a,a+H,b,b+H\) with \(a<b\). An extra row starts at a cube \(R\) with \(R+H\) a cube. A third column starts at a cube \(C\) with \(C+(b-a)\) a cube. The remaining corner is forced to be \(R+C-a\). Enumerating the divisors of each positive gap gives every integral pair regardless of height, and includes possible rows and columns on either side of the original rectangle.

**Computational exclusion.** The scan reports that in any nine-cube grid, two root increments across the same pair of columns that are both at most 10,000 must have a nonsquare ratio. Lean verifies the factorization, the gap bound and all four recorded noncubes. The enumeration up to 10,000 and the earlier gap cutoff still require full kernel certificates. [Formalized steps](../lean/IncrementSquareRatio.lean) For \(H\le10^{13}\) use the previously completed [gap exclusion](../evidence/minimum-gap-1e13.log). Above that threshold the factorization gives 18,087 rectangles. Of these, 255 admit a third row and three also admit a third column. Their four distinct-positive candidate grids all have a noncube in the remaining corner. The largest candidate \(H\) among the 18,087 rectangles is 1,363,786,482,266,155,754,072. As an independent control the factorization and a direct loop over starts through 1,500 gave identical sets of 36 rectangles for \(h,k\le90\). [Enumeration](../evidence/increment_square_ratio.py) · [Four remaining corners and exact counts](../evidence/increment-square-ratio-10000.log)
