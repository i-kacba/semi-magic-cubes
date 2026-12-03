# Third factors on separate root-step axes

Let $g$ be a sorted positive primitive grid, $Z=g_{22}$, $m=g_{00}$, and $K$ the mixed determinant of the four adjacent rectangles. Let the positive integers $R,S$ divide all horizontal and vertical root differences respectively. Put
$$
 G_h=\prod_{i<j}\gcd(g_{i0},g_{j0}),\qquad
 G_v=\prod_{i<j}\gcd(g_{0i},g_{0j}),\qquad
 A_h=\frac R{\gcd(R,G_h)},\quad A_v=\frac S{\gcd(S,G_v)} .
$$
Then $R^2A_h\mid K$ and $S^2A_v\mid K$. For coprime $R,S$ their product divides $K$. With arbitrary $R,S$ put
$$
 F=\operatorname{lcm}\left(\frac{A_h}{\gcd(A_h,S^2)},\frac{A_v}{\gcd(A_v,R^2)}\right).
$$
The baseline $(RS)^2\mid K$ supplies the opposite square. Dividing it out and taking the lcm gives $(RS)^2F\mid K$. [One-axis argument](../lean/WholeSquareUnequalAxisMinor.lean) · [Combined divisor](../lean/WholeSquareUnequalAxisWidth.lean)

## Loss in the one possible pair of nonunit rows

Fix $p^r\mid R$ with $r>0$. Write row $i$ as $x_i,x_i+p^r u_i,x_i+p^r v_i$ and put $\ell=\min(r,v_p(G_h))$. All entries of a row have the same reduction modulo $p$. Primitivity gives a row with unit base $x_i$, so at most one pair has both bases nonunits. The exponent in $G_h$ at this prime is the common depth of that pair, if it exists.

For any pair $i,j$, remove $p^s$, where $s=\min(r,v_p(x_i),v_p(x_j))$, from its six entries. When $s<r$, one of the new bases $a,b$ is a unit. Set $w=p^{r-s}$. The equality for the first horizontal gap gives
$$
 3(a^2u_i-b^2u_j)=
 w\big[3(bu_j^2-au_i^2)+w(u_j^3-u_i^3)\big].
$$
The same equation holds for $v_i,v_j$. For $p\ne3$, cancel 3 modulo $w$. For $p=3$, $3\mid w$, so cancelling 3 in the equality still gives divisibility by $w$. Eliminating the two terms with coefficient $b^2$ gives $w\mid u_iv_j-v_iu_j$. At $s=r$ the asserted power is 1. Dividing the mixed determinant by $p^{2r}$ gives the signed sum of the three normalized areas, hence $v_p(K)\ge 2r+(r-\ell)$. Full third depth holds whenever at most one row on that axis has nonunit roots. [Pair elimination and valuation](../lean/WholeSquareUnequalAxisMinor.lean)

With two nonunit rows, all areas involving the unit row already have the third factor. For the remaining pair the exact test is $u_iv_j-v_iu_j\equiv0\pmod{p^r}$. The elimination supplies $p^{r-\ell}$, leaving $\ell$ further digits to control. If both bases vanish modulo $p^r$, divide both complete rows by $p^r$. Their two shared cube differences then decide the determinant of their normalized steps directly. At $p=2,3$ the cube map modulo $p$ is the identity, so the two normalized step pairs agree modulo $p$ and yield one further digit in this saturated case. Transposition gives the same tests for column steps. [Exact remaining pair and small primes](../lean/WholeSquareUnequalAxisWidth.lean)

## Sharp local loss

Use the first two complete rows $x,y$ of the rational eight-root ellipse and multiply both by $p^r$. For $p\ne3$, a third unit row exists over $\mathbb Z_p$, with cube values $1+p^{3r}(x_j^3-x_0^3)$. The simple branch at 1 gives roots $1+p^{3r}t_j$. In the order unit row, $p^r x$, $p^r y$, the mixed determinant after removing $p^{2r}$ reduces modulo $p$ to the ordinary two-step area of $x,y$. There is a vertical unit step. At parameter 154 this area is a unit at the split prime 7 and the inert prime 5, and at parameter 278 it is a unit at the inert prime 11. For two fixed rows of the ellipse the construction applies to each $p\ne3$ outside the support of their area. The eight-root model supplies rational complete rows, and the new unit row is taken over the completion. [Full local construction](../lean/WholeSquareUnequalAxisLocal.lean)

The inert double-line argument measures a repeated gap and the depths of the two nonunit lines, which is compatible with the sharp inert example. The common column carrier bounds content against the ordinary determinant at unit entries. The exact test here concerns the mixed determinant and isolates the area of two nonunit rows. [Inert double-line credit](../lean/WholeSquareInertDoubleLine.lean) · [Column content](../lean/WholeSquareMixedColumnCarrierCommon.lean)

## Height in the two separate units

Let $W=Z-m$. The four positive mixed differences have sum $\delta$. Their determinant satisfies $4K\le\delta^2$, and the outer cubic identity gives $Z\delta<2W_hW_v$ for the two outer root spans. Thus $(RS)^2F\mid K$ gives
$$
 Z^2 F<
 \left(\left\lfloor\frac W R\right\rfloor
       \left\lfloor\frac W S\right\rfloor\right)^2 .
$$
For coprime $R,S$, use $F=A_hA_v$. The remaining arithmetic on full rational grids is the precision of the normalized area of the two nonunit rows or columns at primes that carry just one scale. In the saturated case this means controlling the determinant of two scaled rows with the same two horizontal cube offsets through precision $p^r$. The local examples realize the unresolved digits. [Width in Lean](../lean/WholeSquareUnequalAxisWidth.lean)
