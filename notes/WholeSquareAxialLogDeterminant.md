# Three axial Fermat log lifts

Let $0<A_0<A_1<A_2$ and $0=C_0<C_1<C_2$ be real. For $l=0,1,2$ let $\{i,k\}=\{0,1,2\}\setminus\{l\}$ with $i<k$, and put
\[
 K_l(v)=((v+A_i)(v+A_k))^{-2/3},\qquad
 T_{lj}=\int_{C_j}^{\infty}K_l(v)\,dv .
\]
In this omitted-index row order **$\det T>0$**. In lexicographic pair order $(01,02,12)$ it is negative. Thus a nonzero common coefficient vector over the three marks cannot give zero lifts on all three pairs. The transpose assertion also holds. There are no cube, integrality, torsion, height, or coefficient-sign hypotheses in this statement.

## Sign and separation

The shifted powers $f_l(v)=(v+A_l)^{2/3}$ form an extended Chebyshev system on $v>-A_0$. With $r_l=(v+A_l)^{-1}$ and $p=2/3$, the first three leading Wronskians are $f_0$, $p f_0 f_1(r_1-r_0)$, and $p^2(p-1)f_0f_1f_2\prod_{i<k}(r_k-r_i)$. Their signs are $+,-,+$. The direct determinant calculation below also gives a quantitative bound.

Write $d=A_1-A_0$, $e=A_2-A_0$, $p=2/3$. After taking the positive factor $K_0(v)$ out of an evaluation column, the column becomes $(1,u(v),w(v))^t$, where
\[
 u(v)=\left(1+\frac{d}{v+A_0}\right)^p,\qquad
 w(v)=\left(1+\frac{e}{v+A_0}\right)^p,\qquad
 R(v)=\frac{w'(v)}{u'(v)}=\frac{e}{d}
        \left(\frac{v+A_1}{v+A_2}\right)^{1/3}.
\]
Here $u'<0$ and $R'>0$. For $v_1<v_2<v_3$ subtract the first evaluation column from the second, and the original second from the third. The resulting two-by-two determinant is
\[
 \int_{v_1}^{v_2}\int_{v_2}^{v_3}
      (-u'(x))(-u'(y))(R(y)-R(x))\,dy\,dx>0 .
\]
Apply the same adjacent column differences to the tail matrix, replacing its original first two columns by $T_{\bullet 0}-T_{\bullet 1}$ and $T_{\bullet 1}-T_{\bullet 2}$. These operations preserve the determinant. Multilinearity and Fubini identify it with the integral of the positive evaluation determinant over $[0,C_1]\times[C_1,C_2]\times[C_2,\infty)$. Absolute integrability follows by expanding the evaluation determinant and using $K_l(v)\le(v+A_0)^{-4/3}$.

For **integer** $A_i,C_j$, set $M=A_2+C_2+1$. Restrict the triple integral to $v_{j+1}\in[C_j,C_j+1/4]$. On this box and between its extreme points one has
\[
 K_0(v)\ge M^{-4/3},\qquad
 -u'(v)=\frac{2d}{3}(v+A_0)^{-5/3}(v+A_1)^{-1/3}\ge\frac{2d}{3M^2},
 \qquad
 R'(v)=\frac{e(e-d)}{3d}(v+A_1)^{-2/3}(v+A_2)^{-4/3}
       \ge\frac{e(e-d)}{3dM^2}.
\]
The inner integral of $y-x$ is $(v_2-v_1)(v_3-v_2)(v_3-v_1)/2$. Each difference is at least $3/4$ on the box. Its volume is $4^{-3}$, giving $\det T\ge de(e-d)/(2048M^{10})$. Each tail entry is at most $3A_0^{-1/3}\le3$, so each cofactor has absolute value at most $9$. The adjugate identity yields
\[
 \min\bigl(\|T b\|_\infty,\|T^{t} b\|_\infty\bigr)
 \ \ge\ \frac{de(e-d)}{55296M^{10}}\|b\|_\infty.
\]
For an integral cube grid one can take $M=Z^3+1$ for the largest root $Z$. A positive rational root grid can be scaled to its primitive integer representative by clearing the nine denominators and dividing the common root content. This preserves the period-normalized relations. This is separation from zero at a given height. To bound height from it requires an upper bound on the same error with compatible size and exponent.

## Periods and common group relations

For the row $(i,k)$ put $D=A_k-A_i$. On the real projective cubic $y^3-x^3=D$, take the unique real infinity point as identity. The invariant differential $3\,dx/y^2$ becomes $K_l(v)\,dv$ in the parameter $v=x^3-A_i$, away from $xy=0$. Each finite real $v$ gives precisely one real point, and infinity closes the real circle. The three intervals cut off by $-A_k,-A_i$ each contribute $D^{-1/3}B(1/3,1/3)$ to the positive period $\Omega_l$. On the positive tail use $t=(v+A_i)/(v+A_k)$, on the middle interval use $t=(v+A_k)/D$, and reflect for the negative tail. The singular exponents $-2/3$ are integrable. With the chosen orientation the Abel–Jacobi class is $-T_{lj}/\Omega_l\bmod\mathbb Z$. In particular the normalized matrix $U_{lj}=T_{lj}/\Omega_l$ still has positive determinant, and
\[
 0<U_{l2}<U_{l1}<U_{l0}<1/3.
\]
Rescaling to a cube-free twist changes the differential and period by the same factor. The criterion therefore includes rational points with denominators on the reduced twist.

For an integer coefficient vector $n$ on the three marks write $S_j=\sum_{h=0}^j n_h$. Then
\[
 (Un)_l=S_0(U_{l0}-U_{l1})+S_1(U_{l1}-U_{l2})+S_2U_{l2}.
\]
If $\max_j|S_j|\le3$, all three coordinates lie strictly between $-1$ and $1$. A common exact group relation would require $Un\in\mathbb Z^3$, hence $Un=0$ and $n=0$. If only a torsion relation is given, apply the test to the coefficient vector multiplied by a common annihilator of the resulting torsion points. For integer $A_i,C_j$, the preceding separation estimate applies also to $Un$ with an extra factor of at least $1/(3B(1/3,1/3))$, because every $D\ge1$.

The periodic obstruction cannot hold for all primitive coefficients on positive real additive arrays. Fix $0<d<e$ and set $s_j=A_0+C_j$. For these fixed differences let $V(s)$ be the column of normalized tails at the three marks with cube values $s,s+d,s+e$. On $0<s_0<s_1<s_2$, consider
\[
 F_\epsilon(s_0,s_1,s_2)=V(s_0)+(1+\epsilon)V(s_1)-(2+\epsilon)V(s_2).
\]
Its derivative in the three $s_j$ at $\epsilon=0$ is invertible: the three columns are the evaluation columns above, multiplied by nonzero scalars and divided row by row by $\Omega_l$. Choose the reference offsets with all nine cube values distinct. The inverse function theorem applied to $(\epsilon,s)\mapsto(\epsilon,F_\epsilon(s))$ gives an open image near that point at $\epsilon=0$, keeping the nine values distinct. Each coordinate of $F_0(s)$ is positive because $V$ decreases. For large $N$ take $\epsilon=1/N$ and round $N F_0(s)$ to an integer vector $m$ coordinatewise. Then $(1/N,m/N)$ belongs to this image, giving ordered positive parameters with $U(N,N+1,-2N-1)^t=m$. These coefficients are primitive and sum to zero. This uses real points and imposes no rational-root condition, so it leaves the unrestricted periodic test on rational grids open.

## Two gaps can share the short type $(1,-2,2)$

For this type the sums of prefixes are $1,-1,1$. Thus its winding vanishes, and the relation is equivalent to the band between the two nonzero offsets carrying half of the total mass above $C_0$. There is a transverse example with nine distinct positive real entries.

Take $A_0=1$, $A_1=1+\delta$, $A_2=1+2\delta$ with $\delta=1/1000$. Use $s=(1+v)^{-1/3}$ and let $x=(1+C_2)^{-1/3}$ and $y=(1+C_1)^{-1/3}$. For the pairs $01,02$ the compact densities, up to the common factor three, are $f_\delta(s),f_{2\delta}(s)$ where $f_\lambda(s)=(1+\lambda s^3)^{-2/3}$. Write
\[
 L_\lambda(x,y)=\int_x^y f_\lambda(s)\,ds-\tfrac12\int_0^1 f_\lambda(s)\,ds .
\]
The two required relations are $L_\delta=L_{2\delta}=0$. For every $x\in[1/4,7/16]$, the unique root $y=y(x)$ of $L_\delta(x,y)=0$ lies in $(x,1)$ and varies continuously with $x$. Indeed $f_\delta>0$ and $|f_\delta-1|\le2\delta/3$ by the mean value theorem in $\lambda$, so $L_\delta(x,x)<0$ and $L_\delta(x,1)\ge1/16-\delta>0$. Continuity follows from the continuous strictly increasing cumulative integral. The same estimate gives $|y(x)-x-1/2|\le\delta$.

For $s\in[0,1]$ the mean value theorem in $\lambda$ and then in $1+\lambda s^3$ give
\[
 \left|\frac{f_{2\delta}(s)-f_\delta(s)}{\delta}+\tfrac23s^3\right|
 \le\tfrac{20}{9}\delta.
\]
Integrating over $[x,y(x)]$ and $[0,1]$ with weights $1,-1/2$, and using $|y(x)-x-1/2|\le\delta$, shows that
\[
 \left|\frac{L_{2\delta}(x,y(x))-L_\delta(x,y(x))}{\delta}
 +\tfrac23\left(\int_x^{x+1/2}s^3\,ds-\tfrac18\right)\right|\le 4\delta .
\]
The integral $\int_x^{x+1/2}s^3\,ds$ is $5/64$ at $x=1/4$ and greater than $11/64$ at $x=7/16$. The difference quotient therefore has opposite strict signs at the two ends since $4\delta<1/32$. The intermediate value theorem supplies a common zero. At that zero $y<19/20$ and $y-x>1/4$. Thus $C_1>1/19>2\delta$ and $C_2-C_1=x^{-3}-y^{-3}>(y-x)^3>1/64>2\delta$. The three columns have disjoint ranges of cube values, and within each column the three values are strictly ordered.

The endpoint Jacobian of $(L_\delta,L_{2\delta})$ has determinant $f_\delta(y)f_{2\delta}(x)-f_\delta(x)f_{2\delta}(y)>0$ because $f_{2\delta}/f_\delta$ strictly decreases. The endpoint change to physical offsets is smooth with nonzero derivatives. The third pair cannot share this exact relation by the three-row determinant. By the implicit function theorem the two-gap family persists as the two gaps vary independently near $(\delta,2\delta)$, retaining positivity and distinctness. This also supplies real examples away from the equality of adjacent axial gaps. Scaling the roots by any positive factor preserves the two relations and distinctness, so these homogeneous real conditions give no absolute bound on the largest root.

The two equalities are exact equalities among the positive improper real tails, on a single additive array with nine distinct real cube roots. Their images satisfy the same relation in $\mathbb R/\Omega\mathbb Z$ for any $\Omega$, in particular for the real period of each pair. The map to the real Weierstrass model is
\[
 X=\frac{12D}{v-u},\qquad Y=\frac{36D(u+v)}{v-u},\qquad
 Y^2=X^3-432D^2
\]
for a Fermat pair $v^3-u^3=D$. The positive lift uses $-3\,du/v^2$, which equals $-18\,dX/(2Y)$. On the real projective cubic the parameter $u^3$ runs over $\mathbb R$ and the real flex closes it to a circle. The differential extends across both finite axis crossings and the flex, and is nonvanishing. Integration from the flex modulo its real period is additive by translation invariance of the differential. It is injective because one turn around the real circle traverses exactly one period monotonically. This is the written Abel–Jacobi identification used to conclude $P_0+2P_2=2P_1$ in each actual real curve group. In Lean the period relation is unconditional, while the transfer to the actual curve group explicitly assumes this injective additive logarithm and its values at the three points.

Over a rational grid the surviving type requires $P_0=2(P_1-P_2)$ in each of the two rational gap groups. This entails a local necessary condition. For a primitive integral projective ratio $[u:v]$ of a rational half point, the double has ratio
\[
 [\,v(2u^3-v^3):u(2v^3-u^3)\,].
\]
If $u,v$ are both odd, both outputs are odd. If exactly one is even, the output which is even is divisible by four and the other is odd, so primitive cancellation cannot remove any powers of two. For two starting roots $x_0,x_1$ of a rational gap, a difference of exactly one between their 2-adic valuations therefore excludes the required divisibility. Clearing the grid's denominators scales both valuations by the same shift. If $D=d m^3$ is the raw integral gap with $d$ cube-free and $P_0$ is on the reduced twist, put $Q=P_1-P_2$. In the primitive ratio height $H$, one has $d\le2H(Q)^3$, $H(Q)^4\le6H(P_0)$ and $H(P_0)^2<D$. Consequently $d^8<2^8 6^6 D^3$, or $d^5<2^8 6^6 m^9$. The unresolved all-grid condition is whether two starting gap marks can both belong to $2E(\mathbb Q)$ and satisfy the two exact relations. The real family does not impose rationality of the nine cube roots. [Duplication of a primitive rational representative](../lean/WholeSquareAxialHeightBridge.lean)

## Lean scope

`combination_three_zeros` and `compactMatrix_det_ne_zero` give the compact kernel theorem by Rolle. `tail_change_variable` integrates the pullback on the open interval and includes the infinite endpoint. `physicalMatrix_eq_compact` specializes it to the three omitted-index rows. `physicalMatrix_det_pos` proves the strict sign after adjacent tail differences using Cauchy's mean value theorem and row-wise integration.

`prefix_winding_zero` turns integer windings into zero under the absolute-prefix bound. `physical_prefix_relation` then concludes all three integer coefficients vanish. Its per-row inputs are the real Abel–Jacobi relation modulo the period and the strict arc bounds. `physical_residual_at_height` checks the entry bound and the factor $27$ in the adjugate transfer, taking the determinant lower bound as an input. The box estimate furnishing the explicit height-dependent number and the real period calculation use the written proofs. `exists_transverse_half_mass` checks existence using the two certified endpoint signs and the intermediate value theorem. `exists_transverse_cube_grid` checks the nine positive distinct roots, the additive cube values and both physical improper-tail relations. `derivative_positive` checks the Fréchet derivative and the positive endpoint determinant. `period_relation` checks the unconditional additive-circle equality. `real_mark_relation_of_log` checks the transfer to the actual real Weierstrass group with the Abel–Jacobi input explicit. [Compact theorem](../lean/WholeSquareAxialLogDeterminant.lean) · [Physical substitution](../lean/WholeSquareAxialLogDeterminantPhysical.lean) · [Determinant sign](../lean/WholeSquareAxialLogDeterminantSign.lean) · [Arithmetic transfer](../lean/WholeSquareAxialLogDeterminantTransfer.lean) · [Divisible-mark width](../lean/WholeSquareAxialLogDeterminantDivisibility.lean) · [Pinned audits](../evidence/WholeSquareAxialLogDeterminantTransfer.kernel.log)

[Common half-mass interval](../lean/WholeSquareAxialLogDeterminantExample.lean) · [Real cube array, Jacobian and curve transfer](../lean/WholeSquareAxialLogDeterminantExampleCurve.lean) · [Pinned example audit](../evidence/WholeSquareAxialLogDeterminantExample.kernel.log)
