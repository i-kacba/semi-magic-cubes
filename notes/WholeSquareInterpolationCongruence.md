# The bilateral congruence and the center cube

Let $X,Y$ be the two positive interpolation biases. Clear their
denominators with a common $L$ and put $p=LX,\ q=LY$. Let $a=g_{00}$,
$z=g_{22}$, $R=g_{02}-a$, $T=g_{20}-a$ and $M=a+R+T-z$.
The corner identity gives $Rp-Tq=Mk$, where $k=L(t_1s_2-s_1t_2)$.

## Divisibility from the outer corner

Set $G=\gcd(R,T)$ and $B=G/\gcd(G,M)$. The outer cubic gives
$z^3\equiv a^3\bmod G$ and $z\equiv a-M\bmod G$.
Cancelling the common part of $G$ and $M$ gives

$$
B\mid k,\qquad
B\mid M^2-3aM+3a^2,\qquad
\gcd(B,M)\mid 3a^2.
$$

At squared depth, the exact identity

$$
M\big((a+R+T)^2+(a+R+T)z+z^2\big)=3RT(2a+R+T)
$$

makes the quadratic on the left divisible by $G^2/\gcd(G^2,M)$.
These conditions use the four outer cubes. [Lean](../lean/WholeSquareInterpolationCongruence.lean)

## Exact lattice after reducing the approximant

Write $p=hP,\ q=hQ$ with $h=\gcd(p,q)$, and let $F=\gcd(M,hG)$.
The cross product $RP-TQ$ lies in the lattice with modulus

$$
W=\frac{GM}{F}
  =\operatorname{lcm}\!\left(G,\frac M{\gcd(M,h)}\right).
$$

This divisibility is equivalent to the existence of an integer $k$ in
the original equation. Any such $k$ is a multiple of $hG/F$.
After dividing out the common content of $p,q,k$, one has
$\gcd(h,k)=1$, so $h\mid M$.
If $P/Q\ne T/R$, its error is at least $W/(RQ)$.
In particular, an error below $1/Q^2$ requires $QW<R$.
This is a necessary condition for a nonexact regular continued-fraction
convergent. The congruence itself supplies the lower error bound.
[Lean](../lean/WholeSquareInterpolationCenterContent.lean)

## What changes at the center

With the perimeter fixed, let $U=g_{12}-g_{10}$,
$V=g_{21}-g_{01}$. Let $S,E$ clear the respective outside slope
denominators and use $L=SEUV$. The two numerators are $Am+B_0$ and
$Cm+D_0$ for the center root $m=g_{11}$.
For example, with $n_i=S s_i$ at $i=0,2$,

$$
A=EU(n_2-n_0)-SEV,\qquad
B_0=EU\big(Vn_0-g_{01}(n_2-n_0)\big)+SEV g_{10}.
$$

Transposing gives $C,D_0$. The determinant $AD_0-B_0C$ is divisible
by any common divisor $h$ of the two numerators, even for an arbitrary
integer $m$.

The prescribed center cube is $N=g_{10}^3+g_{01}^3-a^3$.
When $m^3=N$, cancellation by $h$ also requires

$$
h\mid A^3N+B_0^3,\qquad h\mid C^3N+D_0^3.
$$

Consequently the factor $F$ removed from the lattice modulus divides $M$
and the three perimeter expressions above multiplied by $G$. The
determinant and first cubic test recover simultaneous divisibility on a modulus coprime to $A$
and to $(Am)^2-AmB_0+B_0^2$. The second factor is the complementary
factor of the sum of cubes. [Lean](../lean/WholeSquareInterpolationCenterContent.lean)

## Controls

In both existing primitive eight-cube examples, replace the missing root
by its integer floor. The rounded arrays remain positive, distinct and
ordered along both axes. Both preserve the outer cubic identity, the two
positive biases, and the bilateral identity. In each, $B=1$ and the
error is strictly greater than $1/Q^2$.

- With the center missing, the rounded center even lies in the strict
  center window. The bias ratio is
  $14388609434249440/17229555679099851$ and the target is $8/9$.
- With the lower side missing, the center cube is exact. The bias ratio
  is $921919547554453531/209177466926947344$ and the target is
  $44617/10248$.

These controls distinguish the linear identity and outer cubic from
the full system of cube identities. A bound on the nonzero lattice
multiplier, or a stronger global restriction on $Q$, remains open.
[Lean](../lean/WholeSquareInterpolationCongruenceControl.lean)
