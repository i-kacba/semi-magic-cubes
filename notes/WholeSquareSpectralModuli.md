# Elliptic quotient invariants of the six spectral cards

Let $C_\rho$ be the smooth model of $Y^2=(1-x^3)(1+\rho-x^3)$ for $\rho\ne0,-1$. The ordered pair used below consists of the sum and product of the $j$-invariants of two degree-two elliptic quotients. It is rational when $\rho$ is rational and independent of the choices made over the algebraic closure. [Spectral incidence and physical cards](WholeSquareSpectralNorm.md)

## The exact map

Put $b=1+\rho$, choose $c^6=b$, and scale $x=cu$, $Y=c^3v$. The normalized equation is
$$
 v^2=u^6+s u^3+1,\qquad s=-(c^3+c^{-3}).
$$
The involutions $(u,v)\mapsto(u^{-1},\pm v/u^3)$ have invariant coordinates $U=u+u^{-1}$ and $V_\pm=v(u\pm1)/u^2$. They satisfy
$$
 V_\pm^2=(U\pm2)(U^3-3U+s).
$$
These are degree-two maps. The equation for $u$ over $U$ is quadratic, $v$ is recovered from $V_\pm$ and $u$, and the displayed involution acts nontrivially. In the plus chart set $U=-2+1/T$ and scale the ordinate by $T^2$. The new equation is $W^2=(s-2)T^3+9T^2-6T+1$. The monic Weierstrass model uses $X=(s-2)T$, $Y=(s-2)W$. For the minus chart replace $U,s$ by $-U,-s$. The Mathlib Weierstrass computations are
$$
 c_4=144(2s+5),\qquad \Delta=-432(s-2)^3(s+2),\qquad
 j(s)=-6912\frac{(2s+5)^3}{(s-2)^3(s+2)}.
$$
Put $q=(1+\rho)/\rho^2=1/(s^2-4)$. If $\mathcal S=j(s)+j(-s)$ and $\mathcal P=j(s)j(-s)$, then
$$
 \mathcal S=-13824(92q+1701q^2+5832q^3),\qquad
 \mathcal P=6912^2 q(9q-4)^3.
$$
Changing $c$ can negate $s$, which interchanges the two quotients. These formulas record the marked pair of quotients at every nondegenerate parameter. [Quotient formulas and actual Weierstrass invariants](../lean/WholeSquareSpectralModuli.lean)

For real $q,r$, equality of both invariants forces $q=r$. If $q\ne r$, set $a=q+r$, $b_0=qr$, and divide the two equalities by $q-r$. The sum gives $92+1701a+5832(a^2-b_0)=0$. Eliminating $b_0$ with the product equation gives $(27a-2)(3a+4)(108a-73)=0$. At the three candidate values of $a$, substitution in the sum gives $a^2-4b_0<0$, contradicting $(q-r)^2\ge0$. Lean proves this for ordered fields. Factoring the difference of the two values of $(1+\rho)/\rho^2$ gives the exact remaining ambiguity
$$
 \rho'=\rho\quad\text{or}\quad \rho'=-\rho/(1+\rho).
$$
This involution sends $b$ to $1/b$ and exchanges the two cubic branch triples by scaling $x$ over the algebraic closure. Its nondegenerate fixed parameter is $\rho=-2$.

The exceptional parameters of the pair are explicit. At $\rho=0$ the two cubic factors coincide. At $\rho=-1$, removing the square factor $x^2$ leaves the genus-one quartic $y'^2=x(x^3-1)$. The physical exclusion of these two parameters belongs to the spectral incidence. The difference discriminant of the marked pair is
$$
 \mathcal S^2-4\mathcal P=27648^2 q(4q+1)(27q+4)^2(54q+1)^2.
$$
For rational nondegenerate $\rho$ the two values coincide exactly at $\rho=-2$. The other candidates $q=-4/27,-1/54$ would make the rational square $1+4q=((\rho+2)/\rho)^2$ equal $11/27$ or $25/27$. A zero $j$ occurs exactly at $\rho=3,-3/4$, corresponding to $q=4/9$. [Fibre and exceptional cases in Lean](../lean/WholeSquareSpectralModuli.lean)

## Rational heights

For $\rho=m/n$ reduced with $n>0$, the fraction $q=n(m+n)/m^2$ is already reduced. Write $H$ for the maximum of the absolute reduced numerator and the positive denominator. Then
$$
 H(\rho)^2/4\le H(q)\le2H(\rho)^2.
$$
The upper bound uses $|m+n|\le2H(\rho)$. For the lower bound, $m^2$ suffices when $n\le2|m|$. When $n>2|m|$, use $|n(m+n)|>n^2/2$. This gives a two-sided comparison uniformly, including the two branches of the involution.

The product coordinate alone also gives a two-sided comparison. Write $q=a/b_0$ reduced with $b_0>0$ and $c_0=6912^2$. Before reducing $\mathcal P$, its numerator and denominator are $c_0 a(9a-4b_0)^3$ and $b_0^4$. Their gcd is at most $c_0 9^{12}$ because $\gcd(a,b_0)=1$ and $\gcd(9a-4b_0,b_0)=\gcd(9,b_0)$. Their maximum is at least $H(q)^4$. When $|a|\ge b_0$, use $|9a-4b_0|\ge5|a|$. It is at most $c_0 13^3H(q)^4$. In particular $h(\mathcal P)=8h(\rho)+O(1)$ for logarithmic height $h$. Bounded height of this coordinate is equivalent to bounded height of $\rho$.

`finite_from_moduli_menu` uses the exact two-element fibres to transfer the existing finite parameter menu theorem to a finite menu of marked pairs. It keeps `SpectralFiniteness`, `FibreFinite` and `ShiftFiniteness` as explicit hypotheses. [Lean height and transfer](../lean/WholeSquareSpectralModuli.lean) · [Geometry behind the finiteness inputs](WholeSquareSpectralNorm.md)

## A symmetric quantity shared by all six cards

Let the two triples of cubed transversal scores have common sum $L$ and pairwise product sums $e_2^+,e_2^-$. Write $I=e_2^+-e_2^-$ and
$$
 U=L^2-3e_2^+,\qquad V=L^2-3e_2^-,\qquad V-U=3I.
$$
Each unordered pair in either triple gives one spectral card, with $\rho=4I/d^2$ or $-4I/d^2$ for the signed squared difference $d^2$. The sum of the six $q$-coordinates is
$$
 \sum_{\rm cards}q=\frac{((U+V)/I)^2-15}{16}.
$$
Indeed the squared pair differences of a triple sum to $2U$ and their fourth powers to $2U^2$, and likewise for $V$. The right side is invariant under exchange of the triples and uses just the ratio of their variances. It extends algebraically across a within-parity tie by using $q=(d^2/(4I))^2+d^2/(4I)$ with the appropriate sign for $I$. If $I>0$, the larger-variance triple has $V\ge3I$. Its largest pair difference squared is at least $V$, so its card has $-4/3\le\rho<0$. For $I<0$ interchange the triples. This uniform bound concerns real magnitude.

### A fixed-aggregate control with growing heights on every card

Use the positive ordered cube-value table $(1,5,13;\ 3,7,15;\ 8,12,20)$. Its even cubed scores are $(140,600,468)$ and its odd cubed scores are $(300,728,180)$. Both sums and products agree. Here $I=26880$, $U=168304$, $V=248944$. All six parameters are nondegenerate. Center each triple by subtracting its mean. For a centered triple $(a,b,-a-b)$ set $u=a+b/2$, $v=b/2$. Its variance is $3(u^2+3v^2)$, fixed by the rational rotation
$$
 (u,v)\longmapsto\left(\frac{(1-3t^2)u-6tv}{1+3t^2},\frac{2tu+(1-3t^2)v}{1+3t^2}\right).
$$
Rotate both centered triples by this formula. Let their resulting centered products be $P_+,P_-$. The common mean $(P_--P_+)/I$ restores exact equality of the products, since for a centered triple $\prod(m+a_i)=m^3+m e_2(a_i)+\prod a_i$. It restores the seed at $t=0$ and preserves $U,V,I$ for every $t$.

Every nonzero seed difference $d$ changes under rotation to $((1-3t^2)d+2te)/(1+3t^2)$ for a rational $e$. Its squared difference from $d^2$ has numerator $4t(e-3dt)(d+et)$, a nonzero polynomial. Thus each of the six $\rho$ functions is nonconstant. Along distinct rationals tending to zero, all six rational heights tend to infinity, since each fixed height bound gives finitely many rationals and each nonconstant rational function has finite fibres. The symmetric sum remains fixed.

These sextuples have full positive real lifts with rational cube values. For labels $(A,B,C;P,Q,R)$ in the displayed order, the four anchored cube ratios are $A/P,AB/(PQ),AC/(PQ),A/Q$. Equality of the score sums and products gives the exact rank-one determinant relation on their defects. In the anchored reconstruction use the fixed axis scale $t_0=2/3$, which gives the displayed seed table at rotation parameter zero. All denominators remain nonzero and the values stay positive, strictly ordered on each axis, and pairwise distinct for sufficiently small rotation parameter. The real cube roots of these values give all nine entries. The four physical cube requirements for rational lifts remain the arithmetic condition. Thus a bound on the symmetric sum, even fixing it exactly and imposing the positive full real grid equations, supplies no individual rational height bound on the cards through these relations alone. [Anchored reconstruction](WholeSquareRectangleTorus.md) · [Variance, real bound and control identities](../lean/WholeSquareSpectralModuli.lean) · [Kernel output](../evidence/WholeSquareSpectralModuli.kernel.log)

