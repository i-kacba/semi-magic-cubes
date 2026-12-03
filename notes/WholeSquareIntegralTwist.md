# Integral marked points on the six axial twists

For a primitive positive sorted grid let $G_s=d_sm_s^3$ be its six positive axial cube gaps with cube-free $d_s$. Each gap has three marked pairs on $X^3-Y^3=d_s$. Write $q_s$ for the least common denominator of their affine coordinates, $Q=\prod q_s$, $T=\prod d_s$, $\Delta=\prod G_s$, and $Z$ for the largest root.

## The exact product on both axes

Let $c_s$ be the gcd of the roots of strip $s$. The six contents are pairwise coprime. For every strip there is a positive integer $k_s$ satisfying
$$
 c_sq_s=m_s,\qquad q_s=k_s\prod_{t\perp s}c_t,\qquad TQ^4=\Delta\prod_s k_s .
$$
This holds even on an additive integer value grid with one cube condition omitted. In that case the strip gcd and the lcm of denominators use every known coordinate, including the surviving coordinate of a pair whose partner is missing. Divisibility of the other five values in a strip by $c_s^3$ propagates to the unmarked value by a rectangle identity. [Exact product](../lean/WholeSquareIntegralTwistContent.lean)

For a full grid, fix one affine coordinate $a/m_s$. Let $b_0$ be the content of the unique perpendicular strip missing its cell and $b_1,b_2$ the contents of the other two perpendicular strips. There are integers $u,v$ with
$$
 \gcd(m_s,a)=c_sb_1b_2u,\qquad \operatorname{den}(a/m_s)=b_0v,\qquad uv=k_s,\qquad \gcd(u,b_0)=1.
$$
Since $b_0$ is also coprime to $a$, every prime in $b_0$ retains its entire exponent from $m_s$ in the actual coordinate denominator. The comparison holds at every endpoint for all primes at once. [Coordinate factorization](../lean/WholeSquareIntegralTwistPoint.lean) · [Exterior coprimality](../lean/WholeSquareBiaxialDescentCubic.lean)

**Where the ninth cube enters the height target.** For every $K$ the primitive Pell family supplies eight marked positive integral roots with nine distinct positive additive values, full gap gcd one and $TQ^4>KZ^{11}$ on every cube-free model of the six gaps. Indeed $64\min G_s\ge 27 Z^2$, while $Z$ is unbounded, and $\Delta\mid TQ^4$. The missing value is $h^3+l^3-a^3$ in the family's original indexing. The infinite-family theorem leaves open which of those integers are cubes. A separate explicit primitive eight-root example has a missing value that is a noncube modulo 73. A uniform estimate for full grids still requires an arithmetic consequence of that last cube equation. [Eight-root counterexamples to the cap](../lean/WholeSquareIntegralTwistEight.lean) · [Pell family](../lean/WholeSquareEightGapContentPell.lean) · [Explicit noncube](../lean/WholeSquareEightGapContent.lean)

The four known neighbors $a_i$ of the missing positive integer $N$ also determine a single reduced fraction. For the four incident cubical scale factors $m_i$, set $A=\operatorname{lcm}_i m_i$ and $H=\operatorname{lcm}_i\gcd(m_i,a_i)$. Then $\gcd(A^3,N)=H^3$, so $N/A^3=R/q^3$ in lowest terms with $R=N/H^3$ and $q=A/H$. The four measured denominators $\operatorname{den}(a_i/m_i)$ have lcm exactly $q$. The missing entry has an integral cube root precisely when $R$ does. If $N=z^3$, the same $H$ equals $\gcd(z,\operatorname{lcm}_i a_i)$. Thus $R$ is the cube of the part of $z$ left after division by this gcd. These identities use both axes and every prime, and give no absolute upper bound on $R$. [Joint ninth-cell reduction](../lean/WholeSquareIntegralTwistNinth.lean)

## What integrality forces

A prime $p$ divides $Q$ exactly when $p^3$ divides an actual gap. Thus $Q=1$ exactly when every actual gap is cube-free, equivalently all six $m_s=1$. For $p=2,3,7,13$, any root divisible by $p$ forces $p\mid Q$. A divisible corner and two rectangle equations in a two-by-three strip force two roots in a common row or column to be divisible by $p$. This uses the nonzero cube residues modulo $2,9,7,13$, respectively. Any marked cell among eight belongs to a complete two-by-three strip avoiding the omitted cell. [Denominator support and strip witness](../lean/WholeSquareIntegralTwist.lean)

Whenever $q_s=1$, at least three distinct primes congruent to $1\bmod 3$ divide $d_s$. One divides all three quadratic norms $a^2+ab+b^2$ of the marked pairs. Each of two further primes divides some norms and is absent from another. If $r$ of the six twists have at most two such prime divisors, $2^r\le Q$. For $Q=1$ all six twists must meet the three-prime condition, and all nine roots are coprime to $546$. [Support profile and small-$Q$ bound](../lean/WholeSquareIntegralTwistProfile.lean) · [Primitive norm factorization](../lean/WholeSquareIntegralTwistSupport.lean)

To see this, write $h=b-a$, $N=a^2+ab+b^2$, and put $e=3$ if $3\mid d_s$, $e=1$ otherwise. Then $d_s/e^2=w_i v_i$, where $w_i=h_i/e$, $v_i=N_i/e$, $\gcd(w_i,v_i)=1$ and $w_i^2<v_i$. Every prime dividing $v_i$ is $1\bmod 3$. Since $\prod_i w_i<d_s/e^2$, some prime power of $d_s/e^2$ is missing from this product. Coprimality puts its prime in all three $v_i$. The three distinct $v_i$ contain each of their primes to its full exponent in $d_s/e^2$, so at least two other prime divisors must vary among the three. The bound is attained on $1\,147\,627=13\cdot43\cdot2053$ by $(72,115),(165,178),(618,619)$. With the third representation omitted, $721=7\cdot103$ has $(2,9),(15,16)$. In an eight-root grid only two strips retain all three complete pairs. [Support proof](../lean/WholeSquareIntegralTwistSupport.lean) · [Integer controls](../lean/WholeSquareIntegralTwistProfile.lean) · [Strip incidence](../lean/WholeSquareIntegralTwist.lean)

For any $n\ge3$ one positive distinct integer value grid admits nine integral $p$-adic cube roots for every $p\le n$, has six globally cube-free gaps, and has every prime $p\le n$ dividing all six gaps. Take values $1+3(n\#)(u_i+v_j)$, where $n\#$ is the primorial, $u=(0,1,11)$ and $v=(0,5,19)$. Each gap is a product of the square-free primorial and one of $3,33,30,15,57,42$, all square-free. At $3$ the values are $1\bmod 9$, which suffices for the Hensel lift. This family shows the limitation of any fixed set of local cube-existence tests as the twists vary. Rational roots for the nine cells remain unproved. [Simultaneous local roots](../lean/WholeSquareIntegralTwistLocal.lean)

The missing uniform inequality is $\Delta\prod_s k_s\le C Z^{11}$ on grids with **all nine** integral roots. The denominator identity supplies no upper bound for this product. Finiteness for individual twists leaves their prime supports unbounded by this argument. [Pinned kernel transcript](../evidence/WholeSquareIntegralTwist.kernel.log)
