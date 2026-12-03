# The two missing roots and the two physical scales

Write the ordered roots as
$$
\begin{pmatrix}
a&b&e\\c&d&f\\h&i&Z
\end{pmatrix}.
$$
Let $k=T_{\rm id}/G_T$, with $G_T$ the gcd of all six transversal products. Write $r_1=ad/(bc)=n_1/D_1$ and $r_2=dZ/(fi)=n_2/D_2$ in lowest terms, so that $1\le n_1,n_2\le k$. Set $L=\min(b,c)$, $U=\min(f,i)$. For bounded $k$, an unbounded sequence of primitive grids must satisfy $a/L\to0$ and $d/U\to0$. [Projective minimum and forced separations](WholeSquareProjectiveTransversalGrowth.md)

## Cube equations on the two scales

Put $x=a/d,\ y=d/Z,\ B=b/d,\ C=c/d$, and $(F,I,E,H)=(f,i,e,h)/Z$. Additivity gives
$$
\begin{gathered}
 B^3+C^3=1+x^3,\qquad BC=(D_1/n_1)x,\\
 F^3+I^3=1+y^3,\qquad FI=(D_2/n_2)y,\\
 E^3+H^3=1+(xy)^3,\\
 F^3-E^3=y^3(C^3-x^3),\qquad I^3-H^3=y^3(B^3-x^3).
\end{gathered}
$$
The remaining transposition gives $r_3=aZ/(eh)=k/K_{(02)}$. Its reduced numerator is also at most $k$, and $EH=xy/r_3$.
In physical roots the last two equations state that $u=f-e>0$ and $v=i-h>0$ have cube gaps $c^3-a^3$ and $b^3-a^3$. The two missing roots have the same outer scale as $f,i,Z$, with the smaller defect $a^3$ in their sum of cubes. [Lean cube identities](../lean/WholeSquarePhysicalTransversalBridge.lean)

## A mixed difference with an integral quotient

The four transversals through pairs from $(e,f)\times(h,i)$ have products $afi,bfh,cei,deh$. Multiply them by $n_1bc,n_1ac,n_1ab,D_1a^2$, respectively. The last coefficient uses $n_1bc=D_1ad$, so all four become $n_1abc$ times the corresponding pair product. Taking the mixed difference gives $G_T\mid n_1abc\,uv$. Cancel $a$ against $G_Tk=adZ$ to obtain the exact integer
$$
 J=\frac{n_1 k\,bc\,uv}{dZ}\ge1 .
$$
With $Q(x,y)=x^2+xy+y^2$, the two gap equations keep both cube defects:
$$
 dZ\,J\,Q(f,e)Q(i,h)
   =n_1 k\,bc\big((bc)^3-(ad)^3\big).
$$
In particular $uf^2<c^3$, $vi^2<b^3$, giving
$$
 dZ(fi)^2<n_1 k (bc)^4,\qquad U^5<n_1 k\,d^3 L^4.
$$
The second inequality uses $Z\ge U,\ fi\ge U^2,\ bc\le dL$. Equivalently
$(U/d)^5<n_1k\,L^4/d^2\le k^2 d^2$.
For $k\le K$ this excludes $U/d\ge K^{2/5}d^{2/5}$, with a stronger bound when the lower rectangle is unbalanced. For $U\ge\eta Z$ it also gives $Z^5<\eta^{-5}n_1 k\,d^3 L^4$. Neither estimate requires comparable rates on the two scales. [Lean mixed norm and height bounds](../lean/WholeSquarePhysicalTransversalBridge.lean)

In terms of the two ratios, $fi=(D_2/n_2)dZ$ and $fi\le Z^2$ imply $Z\ge dD_2/n_2$. The mixed bound then gives the explicit cross-scale restriction
$$
 n_1^3 d^2 D_2^5 < k\,n_2^5 a^4 D_1^4 .
$$
The first denominator can grow with the second. For growing $k$, the exact inequalities still hold and the coefficient $n_1k$ is at most $k^2$. The forced separations used in the bounded-identity argument require bounded $k$. [Reduced ratio identities](../lean/WholeSquareProjectiveTransversalGrowth.lean)

## The common centre and the two corner contents

Let $s=\gcd(a,b,c,d)$ and $t=\gcd(d,f,i,Z)$. In a primitive full grid they are coprime and $st\mid d$. A prime common to both would divide seven roots, and the two missing equations would force it to divide the other two. Relative to these corner scales the same equations give
$$
 s\mid k(f-e)(i-h),\qquad
 t\mid k(e-b)(h-c).
$$
Indeed $s\mid kfi$ since $dZ\mid kfi$. Both $s^3\mid f^3-e^3$ and $s^3\mid i^3-h^3$. Thus $\gcd(s,f)\mid f-e$ and $\gcd(s,i)\mid i-h$. Taking gcds with $s$ in $s\mid kfi$ gives the first result. For the other direction, $t\mid kbc$ since $ad\mid kbc$, and $t^3$ divides $e^3-b^3=f^3-d^3$ and $h^3-c^3=i^3-d^3$. The same argument applies with $b,c$ in place of $f,i$. The exact common-scale condition gives no lower bound for either of $s,t$ in terms of $d$. [Lean scale transfer](../lean/WholeSquarePhysicalTransversalScales.lean)

## Every prime power of the centre

Write $R=\gcd(c,d,f)$ and $C_0=\gcd(b,d,i)$ for the contents of the middle row and column, and $N=\operatorname{lcm}(n_1,n_2)$, which divides $k$. The same equations give
$$
 d\mid N\,\operatorname{lcm}(u,v,R,C_0).
$$
For a prime $p$, put $q=v_p(d)-v_p(N)$ and consider $q>0$. At least one of $b,c$ is divisible by $p^q$. Otherwise $w=\min(v_p(b),v_p(c))$ is below $q$, and the first cube rectangle gives $p^{3w}\mid a^3$. Then $ad\mid n_1bc$ forces $q+w\le v_p(b)+v_p(c)$, which contradicts $\max(v_p(b),v_p(c))<q$. The second rectangle gives the same choice between $f$ and $i$ using $dZ\mid n_2fi$. If $p^q$ divides $b,f$, it also divides $e$ and hence $u$. If it divides $c,i$, it similarly divides $h$ and hence $v$. The other two cases put $p^q$ in $R$ or $C_0$. This proof includes the prime 3.

Since the lcm divides $uvRC_0$, the cube gap estimates imply $d(fi)^2<NRC_0(bc)^3$, and consequently
$$
 U^4<NRC_0\,d^2 L^3 .
$$
For bounded $N$ and bounded middle line contents this excludes $U/d$ above a constant times $d^{1/4}$, even if $k$ grows. The exact coefficient keeps the loss when either line content grows. In a primitive grid $R,C_0$ are coprime, so the residual root $d/(RC_0)$ divides $Nuv$. The prime-power argument and the lcm coefficient are checked in Lean. [Lean centre divisibility](../lean/WholeSquarePhysicalTransversalCentre.lean)

## The error when both scales separate

Let $\epsilon=u/f,\ \eta=v/i$, and $P(z)=1-z+z^2/3$. Then $0<\epsilon,\eta<(d/U)^3$ and the exact norm equation gives
$$
 \frac{9dZ(fi)^2J}{n_1 k (bc)^4}
 =\frac{1-r_1^3}{P(\epsilon)P(\eta)} .
$$
As $1/3<P(z)<1$ for $0<z<1$, the distance to $1$ is strictly less than $9(r_1^3+\epsilon+\eta)$. These two error sources go to zero independently. A nonzero integer difference in the numerator only gives the lower bound $1/(n_1k(bc)^4)$ on that distance. The approximation does not force the integer difference to vanish at the rates allowed by the fifth-power bound.

The remaining range occurs even in real controls with all three ratios exactly rational of reduced numerator $1$. Before common scaling, set $d=1$ and take
$$
 b^3=\theta(1+a^3),\quad c^3=(1-\theta)(1+a^3),\quad
 f^3=(1+Z^3)/4,\quad i^3=3(1+Z^3)/4.
$$
Here $\theta\in[1/4,1/3]$. For each pair of large positive integers $M_1,M_2$, choose $a>0$ small and $Z>1$ large so that $r_1=1/M_1,\ r_2=1/M_2$. The branches are continuous and strictly monotone near the respective limits, with $r_1\asymp a$ at zero and $r_2\asymp Z^{-1}$ at infinity. Complete $e,h$ by their cube equations. For sufficiently large $M_1,M_2$ this is a positive sorted additive real grid with nine distinct roots. The solution $a$ tends uniformly to zero with $M_1a\to(\theta(1-\theta))^{1/3}$. Thus $1/(M_1M_2r_3)$ tends uniformly to $(\theta(1-\theta))^{-1/3}$, since $eh/(fi)\to1$. Its limits at the two endpoints differ. By continuity, some $\theta$ makes $1/r_3$ an integer. Common scaling to $d=T$ and choices $M_1\asymp T^\alpha,\ M_2\asymp T^\beta$, with $0<\alpha<1$, $0<\beta<2/5$, give $a\asymp T^{1-\alpha}$, $L\asymp T$, $U\asymp Z\asymp T^{1+\beta}$, and $u,v\asymp T^{1-2\beta}$. The mixed quotient expression with coefficient $n_1 k=1$ has size $T^{2-5\beta}$. One further common scaling by $\sqrt{\lceil J\rceil/J}$ makes that expression a positive integer because it is homogeneous of degree two. These controls have real roots and impose no common integral normalization of all six transversals. They demonstrate that the three reduced numerators, the real equations, and integrality of this one mixed quotient leave slow simultaneous separations possible.

The checked conclusions are the physical cube equations, the mixed quotient and exact norm, the two height inequalities, the two corner-content divisibilities, and the centre divisibility with coefficient $N$. The ratio-based height consequence, the rational error estimate, and the real controls are written arguments. A uniform exclusion of simultaneous separations in actual primitive integral grids remains open. [Kernel output and source hashes](../evidence/WholeSquarePhysicalTransversalBridge.kernel.log)
