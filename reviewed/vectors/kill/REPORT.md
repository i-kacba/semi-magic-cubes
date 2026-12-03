# Nine cell points and six integral isogeny lifts

> Earlier project report included for the definitions and inputs it supplies to the later reviewed proofs. See the [result guide](../../README.md) for the later rank and class bounds.

**PROVEN.** Every positive rational grid gives nine marked points on $E_{16D}$ and six on its 3-isogenous curve $E_{-432D}$, where $D=\Delta_h$. All are integral for an integral cube grid. Each of the six points on the second curve is an explicit isogeny preimage of a triple on the first. They satisfy an exact alternating Mordell–Weil relation. At least four of the six are distinct, and every one has infinite order over $\mathbb Q$. The singular case $D=0$ is impossible already from the six cubes off one transversal.

**PROVEN.** Both sextic classes $D=t^6$ and $D=-27t^6$ are excluded over $\mathbb Q$. When $D=d^2>0$, the square root $d$ must admit at least four distinct representations as a difference of two positive rational cubes.

**OPEN.** This does not give a contradiction or an absolute bound. The known relation on the original six descent classes can be the *only* one on a positive full grid over a real cubic number field. On the same example the six new isogeny lifts generate rank exactly five.

The identities, isogeny lifts, torsion exclusions and ordering below allow arbitrary square factors in $D$, and use no denominator dictionary or class gap lemma. The original descent evaluation includes the full factor $4S$; it cancels in cross ratios. Good primes enter only in the torsion reduction argument and the finite certificates, where the primes and required units are checked explicitly.

## 1. The nine points

Write $M_{ij}=P_i-Q_j=c_{ij}^3>0$. Use $S=\sum P_i-\sum Q_j$, $h=ST^2-E_2T+E_3$ and $D=E_2^2-4SE_3$. For each cell $m=M_{ij}$, define
$$
 b_{ij}=\prod_{\ell\ne j}M_{i\ell},\qquad
 e_{ij}=\prod_{k\ne i}M_{kj},\qquad
 L_{ij}=b_{ij}+e_{ij}-Sm,\qquad
 u_{ij}=\prod_{\ell\ne j}c_{i\ell}\prod_{k\ne i}c_{kj}.
$$
**PROVEN.** The nine points are
$$
 Z_{ij}=(4u_{ij},4L_{ij})\in E_{16D},\qquad E_d:\ Y^2=X^3+d .
$$
Indeed $h(Q_j)=me_{ij}$ and $h(P_i)=mb_{ij}$. In the coordinate $T-Q_j$, the quadratic has linear coefficient $b_{ij}-e_{ij}-Sm$. Therefore
$$
 D=(b_{ij}-e_{ij}-Sm)^2-4Sme_{ij}
   = L_{ij}^2-4b_{ij}e_{ij}=L_{ij}^2-4u_{ij}^3.
$$
Only the four arms of the cell must be cubes for its point to be rational.

These points realize cross differences of **descent classes on another curve**. Put $s^2=D$, $m_T=2ST-E_2$, and use the quadratic étale algebra if $D$ is a square. The identity
$$
 (m_{P_i}-s)(m_{Q_j}+s)=2S M_{ij}(L_{ij}+s)
$$
follows by expanding the left side and using $m_T^2-D=4Sh(T)$. Thus, with $w_j=\prod_k c_{kj}$,
$$
 \frac{m_{P_i}-s}{m_{Q_j}-s}
 =\frac{M_{ij}(L_{ij}+s)}{2 w_j^3}.
$$
Modulo cubes this equals $4(L_{ij}+s)$. Using the evaluation maps $Y-\sqrt{16S^2D}$ on $E_{16S^2D}$ and $Y+\sqrt{16D}$ on $E_{16D}$ fixes the signs. In particular the two cubic twists have a common descent subspace containing every cross difference. If the span of the original six classes has dimension $r$, the span of their cross differences has dimension at least $r-1$ and at most four. The upper bound follows because their coefficient vectors have coordinate sum zero and the known row-minus-column relation already lies in that five-dimensional hyperplane.

### An exact cross-class collision test

**PROVEN.** For an integral grid, $\delta(A_i)=\delta(B_j)$ if and only if
$$
 t^3-3u_{ij}t-L_{ij}=0
$$
has an integer root. Indeed $z=(L_{ij}+s)/2$ has norm $u_{ij}^3$ and the displayed cross class equals its class modulo cubes. If $z=\xi^3$, then $\xi$ is integral, $N(\xi)=u_{ij}$, and $t=\operatorname{Tr}(\xi)$ satisfies the cubic. Conversely an integer root gives
$$
 D=(t^2-u_{ij})^2(t^2-4u_{ij}),\qquad
 \xi=\tfrac12\left(t+\frac{s}{t^2-u_{ij}}\right),\qquad \xi^3=z .
$$
The denominator is nonzero for $D\ne0$. This works in the split quadratic algebra as well.

Write $D=q^2d$ with $d$ a signed squarefree integer and $q>0$. When $D>0$, a cross collision forces $t^2>4u_{ij}$ and
$$
 q \ \ge\ t^2-u_{ij}\ >\ 3u_{ij}.
$$
This retains the square factor required by the corrected gap lemma and gains a factor of the shared cell root $c_{ij}$ over its direct application to the two line points, which gives $q>3u_{ij}/c_{ij}$. The cubic test applies to either sign; the last inequality uses $D>0$. A synthetic positive collision with $u=2,\ t=3,\ L=9,\ D=49$ checks the split case. For a nonsplit example take $u=2,\ t=4,\ L=40,\ D=1568=28^2\cdot2$. These examples test the trace calculation without claiming a positive rational nine-cell grid.


## 2. Six copies of one discriminant and exclusion of $D=0$

For a permutation $\pi$, relabel the columns to make $\pi$ the diagonal and put
$$
 a=c_{01}c_{10},\qquad b=c_{02}c_{20},\qquad c=c_{12}c_{21}.
$$
**PROVEN.** The three diagonal values $L$ in order are
$$
 c^3-a^3-b^3,\quad b^3-a^3-c^3,\quad a^3-b^3-c^3.
$$
For a direct verification translate $Q_0=0$ and write $P_0=m,\ P_1=m+x,\ P_2=m+y,\ Q_1=-u,\ Q_2=-v$. Subtracting $L_{00}$ from $c^3-a^3-b^3$ then gives
$$
 (m+x+v)(m+y+u)-(m+u)(m+x)-(m+v)(m+y)
 -(m+u)(m+v)-(m+x)(m+y)+m(3m+x+y+u+v)=0.
$$
Relabeling proves the other two formulas. Consequently each permutation gives
$$
 D=(a^3+b^3-c^3)^2-4a^3b^3.
$$
Equivalently the three points in this transversal have the symmetric form
$$
 Z_a=(4bc,4(a^3-b^3-c^3)),\quad Z_b,\quad Z_c
$$
with cyclic subscripts.

If $D=0$, the positive real numbers $a^{3/2},b^{3/2},c^{3/2}$ have the largest equal to the sum of the others. Relabel so $c$ is largest. The identity gives $(ab)^3$ a rational square, so $a=dA^2,\ b=dB^2$ for positive rationals $d,A,B$. Then $(c/d)^3=(A^3+B^3)^2$; rational valuations give $c/d=C^2$. Positivity now gives $C^3=A^3+B^3$, impossible by Fermat's theorem for exponent three. This argument uses only the six off-diagonal cells. It uses rationality at the last two steps. The number-field examples in the question do not contradict it.

There is a real sign restriction as well. If $D>0$, the largest of $a^{3/2},b^{3/2},c^{3/2}$ exceeds the sum of the other two. Thus exactly one $L$ is positive on each transversal. Two positive entries cannot occupy different rows and different columns, since each such pair lies on a transversal. Every position occurs twice among the six transversals, so there are three positive entries, forming a whole row or a whole column.

## 3. Integral preimages of all six transversal sums

**PROVEN.** For the triple of positive pair products $a,b,c$ set
$$
 s_1=a+b+c,\quad s_2=ab+bc+ca,\quad s_3=abc,\quad
 H=s_1^2-s_2,\qquad N=s_1^3-s_1s_2-s_3 .
$$
Define $R_\pi=(12H,-36N)$. Then
$$
 4H^3-3N^2=D,\qquad
 R_\pi\in E_{-432D},\qquad
 \widehat\phi(R_\pi)=Z_a+Z_b+Z_c .
$$
Here the rational dual isogeny from $E_{-27K}$ to $E_K$, in the indicated models, is
$$
 \widehat\phi(x,y)=\left(\frac{x^3-108K}{9x^2},
                     \frac{y(x^3+216K)}{27x^3}\right),\qquad K=16D.
$$

The first identity is a symmetric polynomial expansion. For the group identity use $U=X/4,\ V=Y/4$, so $V^2=4U^3+D$. The three points lie on the parabola
$$
 V=\frac{2H}{s_3}(U^2-s_2U)+2s_1U+N.
$$
Indeed at $U=bc=s_3/a$, we have $a=(U^2-s_2U+s_1s_3)/s_3$ and $a^3=(s_1^2-s_2)a+s_1 U-s_1s_2+s_3$. Put $k=s_3/H$. The four intersection abscissae sum to $2s_2-2s_1k+k^2$, by the quartic's two leading coefficients. Therefore the fourth abscissa and ordinate are
$$
 U_4=s_2-2s_1k+k^2=\frac{N^2-H^3}{H^2},\qquad
 V_4=N+2(k-s_1)U_4=N-2NU_4/H.
$$
The parabola function has pole divisor $4O$, so the sum of the three marked points is $(4U_4,-4V_4)$ in Weierstrass coordinates. Direct substitution of $(12H,-36N)$ in the displayed isogeny, using $D=4H^3-3N^2$, gives these coordinates. Polynomial identities on the smooth family extend the calculation across equal values among $a,b,c$.

The exact alternating relation is
$$
 \sum_{\pi\ \mathrm{even}}R_\pi=\sum_{\pi\ \mathrm{odd}}R_\pi.
$$
Its image under $\widehat\phi$ is zero since both sides use every $Z_{ij}$ once. A nonidentity kernel point would require $-3D$ to be square. Over the function field obtained by adjoining the nine cell cube roots to $\mathbb Q(P_0,\dots,Q_2)$, this is impossible: it has a real embedding with $D>0$. For instance there is an open neighborhood of any of the positive-$D$ controls with that sign, and one can choose its six coordinates algebraically independent, then choose the real cube roots. The generic cover is geometrically integral: the nine distinct linear forms are independent modulo cubes by valuations on their nine distinct hyperplanes, even after adjoining $\omega$. The identity of sections extends to all smooth specializations, including $-3D$ square, by separatedness of the elliptic scheme. This argument also explains why the assertion is an exact relation in the group at a negative-$D$ specialization.

## 4. At least four distinct nontorsion points on $E_{-432D}$

**PROVEN.** Sort the rows and columns so that $M$ increases along both axes. If $i<k$ and $\pi(i)<\pi(k)$, swapping these two assigned columns strictly decreases $H_\pi$. To see this, the pair product between rows $i,k$ changes from $a$ to $a'$ with $a'<a$. Indeed the determinant of their increasing additive rectangle is strictly negative. The other two pair products change from $\alpha d,\beta e$ to $\alpha e,\beta d$ for positive $\alpha<\beta,\ d<e$, using the remaining row and column. Their product is unchanged and their sum strictly decreases. Now
$$
 H=a^2+a(b+c)+(b+c)^2-bc
$$
decreases strictly. A chain from the identity permutation to the reverse permutation using three such swaps provides four distinct $H$'s.

All six $R_\pi$ have infinite order over $\mathbb Q$. Write $K'=-432D$. Rational torsion on a nonsingular Mordell curve has order dividing six: at primes $p\equiv2\bmod3$ of good reduction the cube map is bijective, hence the reduction has $p+1$ points. Rational torsion injects at good primes away from its order. Dirichlet's theorem in arithmetic progressions makes the gcd of these $p+1$ equal six even after finitely many exclusions. The point $R_\pi$ has $x>0,\ y<0$, since $N=s_1H-s_3>0$, excluding order two. A 3-torsion abscissa satisfies $x(x^3+4K')=0$, which here would give $H^3=D$. In fact $H^3>D$: when $D>0$, put $a$ largest to get $D<(a^3)^2<H^3$. A rational point of order six requires a rational 2-torsion point, so $K'$ is a rational cube. The nonzero 3-torsion abscissa option would require $4$ to be a cube. Hence $K'$ is also a rational square and equals $t^6$. Adding $(-t^2,0)$ and $(0,\pm t^3)$ gives the order-six abscissa $2t^2$. Here that would imply $H^3=-2D$. When $D<0$, we have $-2D\le8(ab)^3<H^3$, since $H\ge 3ab$. This excludes all three possible orders.

**PROVEN. Two further infinite discriminant classes are excluded.** Neither $D=t^6$ nor $D=-27t^6$ is possible for any nonzero rational $t$. In the first case $E_{-432D}$ is rationally isomorphic to $E_{-432}$, and in the second case $E_{16D}$ is. Both companion curves have equal positive rank by the isogeny and the nontorsion result. But $E_{-432}$ is the Fermat cubic $u^3+v^3=1$ and has rank zero by Fermat's theorem for exponent three. More generally, if $D=d^2>0$, each of the at least four distinct $H$'s gives a different positive-difference representation of $d$ by rational cubes,
$$
 d=\left(\frac{N+d}{2H}\right)^3-\left(\frac{N-d}{2H}\right)^3 .
$$
Here $N>d$ follows from $3(N^2-D)=4(H^3-D)>0$, and the difference of the two positive roots is $d/H$, distinguishing the representations. If $D=-3d^2$, the twist $u^3+v^3=d/3$ must likewise have positive rank because its Weierstrass model is $E_{16D}$.

For fixed actual $D$, a bound for the largest integral abscissa on $E_{-432D}$ bounds all nine integer cell roots. Each root occurs in some pair product $a$, its partner is at least one, and $a^2\le H$. Varying $D$ is the outstanding issue.

## 5. What the eighth and ninth cubes distinguish

**PROVEN.** On a positive grid with exactly one noncube $m$, the five rational $Z$'s and two rational $R$'s below are the exact counts of rational marked positions. Each of the four deficient $Z$'s has abscissa a nonzero rational multiple of $\sqrt[3]m$. For a deficient permutation exactly one of its three pair products, say $a$, is a nonzero rational multiple of $\sqrt[3]m$, and $b,c$ are rational. Its $H=a^2+(b+c)a+b^2+bc+c^2$ is irrational by linear independence of $1,a,a^2$. The single-transversal nonsingularity and positive-rank conclusions already apply on a control. Rationality of the entire alternating relation and the simultaneous four-point bound for rational integral lifts use the ninth cell.

**CHECKED exactly.** In 400 distinct positive rational eight-cube controls (275 with $D>0$), the complementary $2\times2$ rectangle and the missing cell itself supply **five** rational companion points. The other four points each have the missing root once in their abscissa. Exactly the two transversals through the missing position have six rational off-transversal roots and hence a rational $R_\pi$. All 2,400 discriminant identities and all 800 available dual-isogeny identities passed with exact arithmetic. Rational interval bounds verified the strict permutation ordering on all 400 controls, including the irrational pair products. The integer-root collision test agreed with direct quadratic-algebra cube testing on all 2,000 rational companion marks. None had trivial class. The ninth cube makes the remaining four $Z$'s and the other four $R$'s rational simultaneously.

**PROVEN by finite certificates.** On the first control choose
$$
 P=(0,1147627,307173627),\quad Q=(-373248,-4492125,-236029032),\quad
 D=-233349566335403570674885634751.
$$
Let $L=\mathbb Q(\sqrt[3]{543202659})$, choosing the positive real root of the missing cell. It is a real embedded degree-three field. All nine positive distinct cell values are cubes there.

The following characters of the six original line classes have rank five over $\mathbb F_3$. Each row specifies $p,\ s=\sqrt D\bmod p,\ \omega\bmod p$ and discrete logs to base $\omega$ of $(Y-4Ss)^{(p-1)/3}$ in line order $A_0,A_1,A_2,B_0,B_1,B_2$.

| $p$ | $s$ | $\omega$ | character vector |
|---:|---:|---:|:---|
|13|6|3|0 0 2 2 1 2|
|19|7|7|1 1 1 0 0 0|
|193|61|84|1 1 1 2 2 2|
|271|99|242|2 1 0 0 1 2|
|331|40|299|0 0 0 1 2 0|

The field $L$ embeds in $\mathbb Q_p$ at each prime because the missing value has a simple cube root modulo $p$. The selected quadratic square root also lifts. A cube that is a unit maps to the trivial character. Consequently the known row-minus-column identity is the only relation between these six classes on this example, and the nine companion classes span exactly four dimensions.

The same construction for $R_\pi$ gives the next certificate. Use lexicographic permutation order and the characters of $Y+12\sqrt{-3D}$. Here $t$ reduces the chosen algebraic generator of $L$ at the selected prime, and the eight rational cell roots keep their rational reductions.

| $p$ | $\sqrt{-3D}$ | $\omega$ | $t$ | character vector |
|---:|---:|---:|---:|:---|
|19|9|7|10|1 0 2 1 2 2|
|193|80|84|57|1 0 0 0 0 1|
|271|48|242|26|2 0 0 0 2 1|
|331|128|299|84|0 0 0 2 2 1|
|367|32|283|207|0 2 0 0 2 0|

These rows also have rank five. There is no 3-torsion on $E_{-432D}(L)$: $K'=-432D>0$ is nonsquare since $-3D\equiv13\bmod16$ and a cubic field contains no quadratic subfield. At $x^3=-4K'$ the ordinate would have square $-3K'<0$. The Mordell–Weil subgroup generated by the $R_\pi$ therefore has rank at least five (its image under a homomorphism to a group of exponent three has dimension five). The alternating group relation proves equality. Thus positive real ordering and all the cube identities allow these six lifts to have exactly one independent Mordell–Weil relation. A rational obstruction needs arithmetic that distinguishes $\mathbb Q$ from this explicit real cubic field.

## 6. An explicit preimage for the original six-line sum

**PROVEN on the indicated chart.** There is also a rational-operation formula for the original $W=\sum A_i-\sum B_j$. Write $K=16S^2D,\ e^2=K$. List $P_1,\ldots,P_6=A_0,A_1,A_2,-B_0,-B_1,-B_2$, let $U_k=P_1+\cdots+P_k$, and let $b_k$ be the intercept of the chord or tangent through $U_{k-1},P_k$. On the chart where all needed points and lines are finite and the divisions exist, form in the quadratic algebra
$$
 z=-\left(\prod_j X(B_j)\right)\prod_{k=2}^6
       \frac{-X(U_k)}{b_k+e}=p+qe .
$$
Then $(3/q,9p/q)\in E_{-27K}$ maps to $W$.

Indeed if $U=P+Q$, evaluation of the chord at $(0,-e)$ gives
$$
 (Y(P)+e)(Y(Q)+e)(Y(-U)+e)=(b+e)^3.
$$
Also $(Y(U)+e)(Y(-U)+e)=-X(U)^3$. Multiplying these formulas and using $\prod(Y(A_i)+e)=\prod(Y(B_j)+e)$ proves $z^3=Y(W)+e$. Taking its norm gives $p^2-Kq^2=X(W)$ over the rationals. Coefficient comparison gives $3p^2q+Kq^3=1$. These identities verify the claimed inverse directly in the isogeny formula. The product computation is the chord version of Miller's evaluation. Its denominators vary with the grid.

**CHECKED.** On the same controls the formula passed 786 full finite-field checks, reducing modulo 1013 and 1019 and completing the missing cube by the unique residue-field cube root. The remaining 14 reductions hit excluded coordinates or denominators. These computations check the six-point formula where four of its inputs are rational over the original control and two become rational on completion.

**OPEN.** The three-point preimages on the companion curve are integral by construction. The general six-point preimage formula gives no bound on its denominator or canonical height, and the rank-five control prevents deducing a second class relation from the displayed identities alone. The fixed-$D$ integral-point bound in §4 is not uniform as $D$ varies.

Exact controls and residue certificates

