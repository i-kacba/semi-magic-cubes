# A bounded nonidentity projective transversal coordinate gives finiteness

For a primitive positive sorted additive grid of cubes, let $T_\sigma=\prod_i x_{i\sigma(i)}$,
$G_T=\gcd_{\tau\in S_3}T_\tau$ and $K_\sigma=T_\sigma/G_T$.
For every fixed $B$, only finitely many primitive grids admit a nonidentity
permutation with $K_\sigma\le B$. The arithmetic uses all six products and
allows arbitrarily large common factors. The two geometric inputs are the
rational-point theorem for the genus-four rectangle fibres and the
integral-point theorem for the complement of an ample divisor in an abelian
surface. [Rectangle fibres](WholeSquareCanonicalPrimitive.md) · [Integral section](WholeSquareCanonicalAbelianIntegral.md)

## Fixing the rectangle

Choose an inversion of the given permutation and reorder rows and columns
so that its two rows and two columns each occupy positions $0,1$ in
increasing order. Write the grid of roots as

$$
\begin{pmatrix}
sa & sb & U \\
sc & sd & V \\
X & Y & e
\end{pmatrix}.
$$

The chosen transversal has product $M=s^2bce$. Uncrossing the inversion
gives $M'=s^2ade$. The rectangle identity
$(bc)^3-(ad)^3=(b^3-a^3)(c^3-a^3)>0$ gives $0<M'<M$. Both
products are multiples of $G_T$, so the reduced numerator and denominator
of $r=M'/M=ad/(bc)$ are at most $B$. For each such $r$, Faltings gives
finitely many values of $(b/a,c/a)$ on the genus-four curve
$y^3((rx)^3-1)=x^3-1$. The fourth ratio is
$d/a=r(b/a)(c/a)$.

Choose an integral corner shape for each rational triple of ratios. The
least common multiple of its denominators divides the actual corner root
$x_{00}$ in the reordered grid. It can therefore serve as $a$, with an
integer scale $s$ and corresponding integer roots $b,c,d$. There are
finitely many such shapes. [Finiteness of the rectangle fibres](../lean/WholeSquareCanonicalFibres.lean)

## Bounding the integral section

Let $L=\operatorname{lcm}(a,b,c,d)$. The four transversals avoiding $e$
have products $sdXU,scYU,sbXV,saYV$. Multiply each by the quotient
of $L$ by its corner factor and take the gcd. This gives

$$
G_T\mid sL\gcd(X,Y)\gcd(U,V).
$$

Set $h=\gcd(s,X,Y)$ and $j=\gcd(s,U,V)$. With
$q_x=\gcd(X,Y)/h$ and $q_u=\gcd(U,V)/j$, the two gap equations give

$$
 q_x^3\mid b^3-a^3,\qquad q_u^3\mid c^3-a^3.
$$

For the first divisibility, $(hq_x)^3$ divides
$Y^3-X^3=(b^3-a^3)s^3$. Cancel $h^3$, then use
$\gcd(q_x,s/h)=1$. The second follows from
$V^3-U^3=(c^3-a^3)s^3$ by the same cancellation with $j$.
Consequently $C=(b^3-a^3)(c^3-a^3)$ bounds $q_xq_u$. The input
$s^2bce\le B G_T$ now gives

$$
 \frac{es}{hj}\,bc\le BLC.
$$

The primitive triples $(X',Y',H)=(X,Y,s)/h$ and
$(U',V',J)=(U,V,s)/j$ lie on the two smooth plane cubics fixed by the
corner gaps. The ninth equation gives the integral section identity

$$
 F(hj)^3=(es)^3,\qquad
 F=X'^3J^3+U'^3H^3-a^3H^3J^3.
$$

Thus $N=es/(hj)$ is a positive integer and $F=N^3$. For the fixed
shape, enlarge $S$ by the bad reduction primes and the primes at most
$BLC/(bc)$. The section of the ample bundle $\mathcal O(3,3)$ is a
unit in this fixed ring. Faltings's integral-points theorem gives finitely
many pairs on the complement of its zero divisor. These determine the
four exterior roots divided by $s$, and the ninth equation determines
$e/s$. Undo the reordering and normalize by the original least root.
Each such rational grid has at most one primitive integral
representative. Every nonidentity permutation admits an inversion, so
the argument applies to all five. [Faltings, Theorem 2](https://doi.org/10.2307/2944319) · [Fixed-ring formulation](https://arxiv.org/html/math/9808055)

For the adjacent transposition of positions $0,1$, this also gives
a height cutoff once the finite rectangle menu is supplied. Any prime
dividing both $h$ and $j$ would divide eight roots, and the ninth
equation would force it to divide $e$. Primitivity therefore gives
$\gcd(h,j)=1$ and $hj\mid s$. In this orientation $e$ is the
original maximum $Z$, so $Z\le N\le BLC/(bc)$. For the other
extreme adjacent transposition $e$ is the original minimum, and the
finite-chart argument still applies. The cited Faltings theorems give
no effective enumeration of the entire slice.

The theorem also applies to a bounded $J_\sigma$ in a common
factorization $T_\tau=P_0J_\tau$ with $P_0>0$ independent of
$\tau$. Indeed $K_\sigma=J_\sigma/\gcd_\tau J_\tau\le J_\sigma$.
The common factor $P_0$ can be arbitrarily large.

Lean's `finite_bounded_projective_nonidentity` proves the implication
from the explicit hypotheses `FibreFinite` and
`AbelianIntegralFiniteness`. Its section budget uses the positive
common multiple $L=abcd$ when building the finite chart menu.
[Arithmetic](../lean/WholeSquareProjectiveTransversalBudget.lean) · [Finiteness](../lean/WholeSquareProjectiveTransversalFiniteness.lean) · [Kernel output](../evidence/WholeSquareProjectiveTransversalFiniteness.kernel.log)
