# The quartic numerator at three

Let $\Delta$ be the six-gap product, $D=\det g$, $K$ the mixed minor, $J=\mathrm{rootSteps}(g)$, and $v=v_3$. The target on a sorted primitive grid is

$$
2v(\Delta)\le v(J)+2v(K)+2v(D).
$$

It says that the reduced numerator $N$ of $\Delta^2/((KD)^2J)$ is a unit at three. The usual credit away from three gives $N\mid Q^2$ for $Q=\mathrm{splitCofactor}(g,S)$ and every eligible $S$. Consequently $\Delta^2\mid Q^2(KD)^2J$ and $4Z^4<Q$. The prime divisors of $N$ all satisfy $p\equiv1\pmod3$, and a bound $N\le (CZ^3)^2$ gives $4Z<C$. [Full-grid statements](../lean/WholeSquareRamifiedNumerator.lean) · [Pinned audit](../evidence/WholeSquareRamifiedNumerator.kernel.log)

## Units and the layouts with a single line or a small block

For unit roots, the same six-gap exponent divides $K$ and $D$ separately. A gap of positive order $e$ has $e\ge2$ and contributes $e-1$ to that exponent, so the two determinants cover the numerator at three. On all layouts the root mixed differences are divisible by three, giving $v(K)\ge2$ and $v(D)\ge1$.

On the single-line and four-cell layouts, an edge with a unit endpoint loses at most one digit relative to the cube gap. When summing the allowances over the axes, the single-line layout costs at most five digits and the four-cell layout at most four. The basic determinant credits absorb these losses. On the five-cell layout only the two repeated pairs contribute cube-gap depth. Choose one cell of least depth $t$ in the nonunit two-by-two block. Its two incident edges, together with the unit edge and the other nonunit edge on each pair of lines, cost at most $t+2$ on each axis. The repeated pair of rows puts $v(K)\ge t+1$ and the ordinary determinant supplies the other digit. [Edge and determinant credits](../lean/WholeSquareRamifiedNumeratorEdges.lean) · [Layout bounds](../lean/WholeSquareRamifiedNumeratorLayouts.lean)

## Two nonunit columns

The other double-line orientation is the transpose. Write $t\le L\le M$ for the three minima of the root depths within the nonunit columns and $C$ for their shared transverse cube-gap depth. Then $C\ge3M$. Subtracting two distinct row pairs gives $v(D)\ge t+L$. Every axial row pair with depth minimum $\mu$ has loss at most $\mu+2$, and the three pair minima sum to $2t+L$.

If $C>3M$, then $C\ge3M+2$, and within each nonunit row pair of entries the two root depths are equal. The axial loss drops to $\mu+1$, while the transverse root step in a row of depth $d$ has valuation $C-2d-1$. The mixed minor has depth at least $t+C-2M-1$. These bounds give a net excess at most $L+8+6M-3C\le0$.

At $C=3M$, the transverse root step has order $M$ in a row of depth $M$ and order $C-2d-1$ in a shallower row. Both determinants can use a row pair with $\mu=M$ and axial cube-gap order strictly above $3M$, since every step of that pair has depth at least $M+1$. Then $L=M$, both determinants have depth at least $t+M+1$, and the general loss bound suffices.

In the absence of such a row pair, all axial pairs lose at most $\mu+1$ and $t<M$. To prove the latter claim, if $t=M$ divide the two nonunit columns by $3^M$. Their normalized cube values have one common transverse gap of order zero. The representatives $-1,0,1$ of normalized cubes modulo $9$ shift by one fixed nonzero integer between the columns. Their ranges force two rows to agree on a digit, giving an axial gap of depth at least $3M+2$. With $t<M$, the horizontal orders and the separate determinant credits give a net excess at most $4-2M\le0$. [Normalized digits](../lean/WholeSquareRamifiedNumeratorDigits.lean) · [Double-line bounds](../lean/WholeSquareRamifiedNumeratorDouble.lean)
