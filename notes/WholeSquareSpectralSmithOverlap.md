# The two spectral denominators and the determinant cofactor

Work on a full primitive sorted grid of positive integer roots with
additive cubes. Write $a=g_{00}$, $Z=g_{22}$, $T=a^3$, and let $u,r$ be
the vertical adjacent cube gaps and $v,s$ the horizontal ones. Put
$U=u+r$, $V=v+s$, and $\Delta=urU\,vsV$. Fix an eligible determinant
credit $F=DIBP$, so $E=\Delta/\gcd(\Delta,KF)$. Let $x,y,z$ be the
three physical odd transversal scores of the root matrix, with $z$
the largest. The two spectral denominators are
$$
 \delta_x=\frac{d_x^2}{\gcd(d_x^2,4\Delta)},\qquad
 \delta_y=\frac{d_y^2}{\gcd(d_y^2,4\Delta)},\qquad
 d_x=z^3-x^3,\quad d_y=z^3-y^3 .
$$
They are the denominators of the two parameters in $(-1,0)$ used for
the spectral finiteness argument.
[Physical parameters and finiteness inputs](../lean/WholeSquareSpectralDenominator.lean)

## Exact comparison in all nine roots

The determinant of the cube-value matrix is zero, so the even and odd
cubed scores have the same sum. Their products also agree. For the two
monic cubics with those scores as roots the difference, in the order
even minus odd, is precisely $\Delta t$. The cube-value table itself
has the form $T+A_i+B_j$, with $A=(0,u,U)$ and $B=(0,v,V)$.
Expanding the three actual odd products gives
$$
\begin{aligned}
 d_x&=T(us+rv+rs)+uUs+vVr,\\
 d_y&=T(uv+us+rv)+UV(u+v).
\end{aligned}
$$
In the root matrix write $c_{ij}$ for the signed ordinary cofactors.
The uncubed differences are
$$
 z-x=g_{01}c_{01}-g_{20}c_{20},\qquad
 z-y=g_{12}c_{12}-g_{20}c_{20}.
$$
For example $d_x$ is the first cofactor expression times
$z^2+zx+x^2$. Both uncubed differences are multiples of the second
Smith divisor $d_2$.
[Characteristic, line and cofactor identities](../lean/WholeSquareSpectralSmithOverlap.lean) · [Signed coefficient identity](../lean/WholeSquareTieTorus.lean)

Put $\alpha=\gcd(u,r)$, $\beta=\gcd(v,s)$ and $B=\alpha\beta$.
The exact norm identity $c_{ij}N_{ij}=-V_iH_j$ gives $d_2\mid B$.
Each of the four adjacent products $uv,us,rv,rs$ is a multiple of
$d_2$, and their gcd is $B$. Write
$$
 (u,r,v,s)=(\alpha i,\alpha j,\beta k,\beta l),\qquad
 L=ij(i+j)kl(k+l),\qquad b=B/d_2.
$$
Define the positive integers
$$
\begin{aligned}
 X&=T(il+jk+jl)+\alpha i(i+j)l+\beta k(k+l)j,\\
 Y&=T(ik+il+jk)+(i+j)(k+l)(\alpha i+\beta k).
\end{aligned}
$$
Then $d_x=BX$, $d_y=BY$, and $\Delta=B^3L$. Since $d_2^3\mid KF$ on
a primitive grid, put $W=KF/d_2^3$. The three quantities in the proposed
alternative are now governed by
$$
 E=\frac{b^3L}{\gcd(b^3L,W)},\qquad
 \delta_x=\frac{X^2}{\gcd(X^2,4BL)},\qquad
 \delta_y=\frac{Y^2}{\gcd(Y^2,4BL)}.
$$
Thus the Smith factor is extracted once before the cofactor is taken.
After removing the common squared axis scale in the spectral fraction,
one copy of $B$ stays in its numerator.
[Exact Smith credit](../lean/WholeSquareDeterminantLattices.lean) · [Normalized cancellations](../lean/WholeSquareSpectralSmithOverlap.lean)

## The common cancellation of the two denominators

The affine forms for $X,Y$ have a positive resultant after eliminating
$T$. With $U'=i+j$, $V'=k+l$, it is
$$
 {\cal R}=ik(\beta iV'l+\alpha kU'j)+jlU'V'(\alpha i+\beta k).
$$
Explicitly $(il+jk+jl)Y-(ik+il+jk)X={\cal R}$, so
$\gcd(X,Y)\mid{\cal R}$ independently of the common cubic centre.
Writing $m=4BL$, $h_x=\gcd(m,X^2)$ and $h_y=\gcd(m,Y^2)$ gives
$$
 h_xh_y\mid m\gcd(m,{\cal R}^2),\qquad
 \delta_x\delta_y\ge \frac{X^2Y^2}{m\gcd(m,{\cal R}^2)}.
$$
The lcm of $h_x,h_y$ divides $m$ and their gcd divides
$\gcd(m,{\cal R}^2)$. This controls their shared cancellation. An upper
bound on one $\delta$ requires a lower bound for an individual $h_x$
or $h_y$. In particular the portion of the reduced gap product missed
by both $X,Y$ gives no spectral cancellation.
[Resultant and gcd budget](../lean/WholeSquareSpectralSmithOverlap.lean)

For a fixed proposed constant $C$, the missing global assertion is
that at least one of the following holds on every grid:
$$
\begin{aligned}
 CZ^3\gcd(b^3L,W)&\ge b^3L,\\
 C\gcd(X^2,4BL)&\ge X^2,\\
 C\gcd(Y^2,4BL)&\ge Y^2 .
\end{aligned}
$$
Equivalently, the first inequality requires the remaining determinant
credit to recover $\Delta/(d_2^3 CZ^3)$. The earlier Smith floor gives
$Z<27C^2\gcd(b^3L,W)^2$ in that branch. The resultant controls a common
factor of the two other gcds, while each of the last two tests needs
coverage from one specific numerator.
[Smith floor](../lean/WholeSquareDeterminantLattices.lean) · [The cubic cofactor cutoff](../lean/WholeSquareCubicCofactor.lean)

## A full-grid obstruction in the small-span range

The two positive formulas give $d_x,d_y>T(us+rv)$. Since
$(us+rv)^2\ge4urvs$, both satisfy
$$
 \delta_x UV>a^6,\qquad \delta_y UV>a^6 .
$$
Indeed $UVd_i^2>4 T^2\Delta$ and the largest possible denominator
cancellation is $4\Delta$. As $U+V=Z^3-a^3$, both $\delta_i$ are
strictly greater than $4a^6/(Z^3-a^3)^2$ as well.

Together with $Z^{88}<E^{27}$ this shows that for any $C\ge1$ a
grid satisfying $CUV\le a^6$ and $Z^7\ge C^{27}$ fails all three
caps simultaneously. This is a restriction on full integral grids,
independent of local root choices. Consequently a proof of the
proposed alternative must first exclude the unbounded small-span
sector, and in the remaining sector it still needs one of the
three displayed individual gcd estimates. The identities above give
no such exclusion or uniform constant.
[Both spectral floors and their joint consequence](../lean/WholeSquareSpectralSmithOverlap.lean) · [Cofactor height floor](../lean/WholeSquareCubicCofactor.lean)

Under the existing explicit spectral, fibre, and shift finiteness
inputs, a uniform cap would imply qualitative finiteness by taking the
union of the cubic height box and the finite spectral menu. A finite set
of primitive grids conversely has a common bound for both denominators.
The cubic branch gives the explicit bound $Z^7<C^{27}$. The spectral
branch uses the qualitative finiteness inputs for the corresponding
finite set of parameters.
[Combined finite-set implication](../lean/WholeSquareSpectralSmithOverlap.lean) · [Spectral finiteness scope](WholeSquareSpectralNorm.md) · [Kernel audit](../evidence/WholeSquareSpectralSmithOverlap.kernel.log)
