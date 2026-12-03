# Factored numerators on the two transversal ties

Use the positive primitive four-gap shape $(a,b,c,d)$ and the translation
chart of [WholeSquareTieTranslation](WholeSquareTieTranslation.md), with
$R=a+c$, $C=b+d$ and $M=R+C$. Let $F_{ij}$ be the raw numerator
$N+D S_{ij}$ before reducing the translation $N/D$. On a primitive
sorted root grid $g$, `raw_scale` gives one nonzero signed integer $k$
such that $D=Gk$ and $F_{ij}=k g_{ij}^{3}$ for all nine cells. Thus every
relative quotient $F_{ij}/F_{uv}$ is a rational cube. Signs of the raw
numerators in the second chart follow the sign of $D$.

On $q_{22}=q_{00}$, the nine numerators in physical row and column order
are

$$
\begin{pmatrix}
abM & bR(a+d) & abR+cdC\\
a(b+c)C & abc+abd+acd+bcd & c(a+d)C\\
abC+cdR & dR(b+c) & cdM
\end{pmatrix}.
$$

On $q_{20}=q_{02}$, the corresponding table is

$$
\begin{pmatrix}
cbC-adR & d(b-a)R & ad(C-R)\\
c(b-a)C & bdR-acC & a(d-c)C\\
cb(C-R) & b(d-c)R & adC-cbR
\end{pmatrix}.
$$

The signed replacement $(a,b,c,d)\mapsto(a,-d,c,-b)$ in the first
formula reverses its columns and gives the second formula, including the
same signed denominator. The four middle-edge equations in each chart
cancel repeated factors against actual nonzero root cubes.
[Lean tables and edge identities](../lean/WholeSquareTieFactoredForms.lean)

## Prime support and the Fermat filter

The opposite-corner product content is $L=\gcd(ab,cd)$ in the diagonal
tie and $L=\gcd(ad,cb)$ in the off-diagonal tie. For $p\nmid L$, every
gap has valuation $0\pmod 3$. To see the diagonal orientation, suppose
$p\nmid cd$. If $p\mid a$ and $p\nmid b$, the corner equality
$ab\,g_{22}^3=cd\,g_{00}^3$ isolates the depth of $a$. If
$p\mid a,b$, then $p\nmid b+c,b+d$ and $p\nmid k$, because
$k\mid cd-ab$. The identity $a(b+c)(b+d)=k g_{10}^3$ isolates it in
this case. Exchange the four gap roles and use the signed column
reversal for the other tie.

Consequently $L=1$ forces all four gaps to be integer cubes. In that
case the edge relations give equal rational cube classes for $R,C$
and for the second pair of joins

$$
(J,K)=
\begin{cases}
(a+d,b+c), & q_{22}=q_{00},\\
(b-a,d-c), & q_{20}=q_{02}.
\end{cases}
$$

If either join gcd is itself a cube, the corresponding pair consists
of integer cubes. Their prime valuations agree modulo three and
the valuation of the gcd is their minimum. Fermat for exponent three
applies to $a+c=R$, $a+d=J$, or $a+J=b$, respectively. The
differences $b-a,d-c$ are nonzero by distinctness of the cells, and the
last application allows a negative $J$. Thus a shape with $L=1$
survives only if **both** join gcds are noncubical. The prime support
test also applies when $L>1$.

The maximum common divisor $H=\gcd(N,D)$ of the nine raw numerators
divides $L\gcd(R,C)\gcd(J,K)$. In the signed diagonal chart, any
common divisor divides both $abM$ and $cdM$, hence $LM$. The identity
$D+R(b+c)=cM$ then gives divisibility of $LR(b+c)$ by that same
divisor. The product bound follows from
$\gcd(M,R(b+c))\mid\gcd(M,R)\gcd(M,b+c)$.
The signed reversal yields the off-diagonal version. Primes outside
this three-content product contribute only multiples of three to the
valuation of every raw numerator.
[Lean arithmetic](../lean/WholeSquareTieFactoredFormsArithmetic.lean)

## Opposing middle-edge ratios

Divide every cell cube by $g_{01}^3$ and put

$$
 A=(g_{12}/g_{10})^3>1,\quad B=(g_{21}/g_{01})^3>1,\quad
 y=(g_{10}/g_{01})^3,\quad p=(g_{00}/g_{01})^3.
$$

The complete normalized array, including its center and far corner, is

$$
\begin{pmatrix}
p&1&p+(A-1)y\\
y&1+y-p&Ay\\
p+B-1&B&p+(A-1)y+B-1
\end{pmatrix}.
$$

The respective tied equations are

$$
 (AB-1)p=(A-1)y+B-1,\qquad
 (A-B)p=B(A-1)y-A(B-1).
$$

In the off-diagonal tie $A=B$ would give $y=1$ and identify two
middle-edge cells. On the diagonal tie, clearing the denominators of
the two factored edge ratios gives the factor
$(ab-cd)(ac-bd)$. Since $ab-cd$ is nonzero, equality $A=B$ is
equivalent to $ac=bd$. If $L=1$, this would imply both $a\mid b$
and $b\mid a$, so the distinct middle-edge cells again collide.
Hence the equal-ratio slice of the diagonal tie requires $L>1$.

If both ties hold, eliminate $p$ and then $y$ to obtain

$$
 A(B+1)y=(A+1)B,\qquad A(B+1)p=A+B,\qquad
 (B+1)(1+y-p)=2B.
$$

The last equation gives $g_{21}^{-3}+g_{01}^{-3}=2g_{11}^{-3}$.
This is a progression of three distinct positive rational cubes,
excluded by the checked descent in [CubeProgressions](../lean/CubeProgressions.lean).

### Finiteness for a fixed pair

Fix $A,B$ in the physical domain of one tie. Write $p=sy+v$ and
$p+(A-1)y=ty+v$, where $t=s+(A-1)$. Lean checks that $y$, $sy+v$
and $ty+v$ have three distinct simple zeros, and that $y$
determines the primitive grid in this fiber.

Over an algebraic closure, adjoining the three cube roots gives a
degree-27 Kummer extension of the $y$-line. Each of the three radicands
has a simple zero where the other two are units. Valuation at these
three places proves independence of their classes modulo cubes. At
each simple zero and at infinity the inertia order is three. At
infinity all three radicands have a simple pole, and their quotients are
units with local cube roots. There are no other branch places.
Riemann–Hurwitz gives $2g-2=-54+4(27-9)=18$, so the smooth projective
curve has genus ten. Faltings gives finitely many rational points and
hence finitely many primitive grids over the fixed pair. The geometric
inputs here are Kummer theory, Riemann–Hurwitz, and Faltings
(*Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones
Mathematicae 73, 1983, 349–366). The Lean implication
`finite_edge_fiber` takes finiteness of the three-cube parameter set
as a hypothesis.

These results leave the individual ties with varying $A,B$ open. A
finite menu of opposing edge pairs would give qualitative finiteness.
An effective height bound would also need effective control of the
remaining $y$ values, or a uniform arithmetic bound on the gap
shapes, including common prime support and the noncubical join
contents. The other normalized cells still have to be positive,
distinct rational cubes. [Lean edge chart and scope](../lean/WholeSquareTieFactoredFormsEdges.lean)

[Pinned Lean audit and source SHA-256](../evidence/WholeSquareTieFactoredForms.kernel.log)
