# The two physical spectral differences and their common content

Write the sorted cube values as \(T+R_i+C_j\), with row offsets
\((0,v,w)\), column offsets \((0,h,j)\), \(0<v<w\), and \(0<h<j\).
Use the physical odd scores \(x,y,z\), which are the raw products of
three roots. Use the primitive integral representative for a rational
grid. Then
\[
 L_x=z^3-x^3=A T+B,\qquad L_y=z^3-y^3=C T+D,
\]
where
\[
 A=wj-vh,\quad B=hj(w-v)+vw(j-h),\quad
 C=h(w-v)+jv,\quad D=jw(h+v).
\]
These identities hold by the additive cube equations and agree with
both safe charts in the sorted physical chamber.
[Physical spectral charts](../lean/WholeSquareSpectralDenominator.lean)

## The positive resultant and translation recovery

Put
\[
 \Pi_V=vw(w-v),\quad \Pi_H=hj(j-h),\quad
 Q_V=(w-v)^2+vw,\quad Q_H=(j-h)^2+hj.
\]
Then \(\Delta=\Pi_V\Pi_H\), and the exact resultant is
\[
 \mathcal R=AD-BC=\Pi_H Q_V+\Pi_V Q_H>0.
\]
In particular
\[
 \frac{\mathcal R}{\Delta}
 =\frac1{w-v}+\frac1v-\frac1w+\frac1{j-h}+\frac1h-\frac1j .
\]
For \(t>s\ge0\), \(L_x(t)L_y(s)-L_x(s)L_y(t)=\mathcal R(t-s)>0\).
The ratio \(r=L_x/L_y\) strictly increases from \(B/D\) towards \(A/C\)
and is injective for real nonnegative translation. On this interval
\(A-rC=\mathcal R/L_y\), and
\[
 T=\frac{rD-B}{A-rC}.
\]
The ratio of the two signed spectral parameters is \(r^2\) in the order
\(\rho_y/\rho_x\). Its positive square root therefore recovers the same
translation when the axes are supplied.
The difference \((A-C)T-hv(w+j)\), with
\(A-C=(w-v)(j-h)-vh\), also gives the exact possible tie. If \(A\le C\)
then \(L_x<L_y\) for all \(T\ge0\). Otherwise they cross once at
\(T=hv(w+j)/(A-C)\).
[Factorization, sign, and inversion in Lean](../lean/WholeSquareSpectralResultant.lean)

## Primitive axes and simultaneous denominator content

Write \(v=G_V\bar v,\ w=G_V\bar w,\ h=G_H\bar h,\ j=G_H\bar j\),
where the bars on each axis are coprime. Let \(M=G_VG_H\). A bar on
\(\Pi,Q,A,C\) means evaluation at the primitive axes. Directly,
\[
\begin{aligned}
 \ell_x=L_x/M&=\bar A T+G_H\bar h\bar j(\bar w-\bar v)
                              +G_V\bar v\bar w(\bar j-\bar h),\\
 \ell_y=L_y/M&=\bar C T+\bar j\bar w(G_H\bar h+G_V\bar v),\\
 \mathcal R/M^2&=\mathcal R_0=G_H\bar\Pi_H\bar Q_V+G_V\bar\Pi_V\bar Q_H .
\end{aligned}
\]
Write \(\ell_x=\bar A T+B'\), \(\ell_y=\bar C T+D'\) and
\(s=\gcd(\bar A,\bar C)\). Choose \(u,v_0\in\mathbb Z\) with
\(u\bar A/s+v_0\bar C/s=1\). The two rows \((u,v_0)\),
\((-\bar C/s,\bar A/s)\) have determinant one. They give the exact
content
\[
 g=\gcd(\ell_x,\ell_y)=\gcd(sT+uB'+v_0D',\,\mathcal R_0/s).
\]
Thus the common congruence at any modulus \(k\mid\mathcal R_0/s\) is the
single linear congruence \(sT\equiv-uB'-v_0D'\bmod k\).
It is solvable in integer translates exactly when
\(\gcd(s,k)\mid uB'+v_0D'\).
The two summands above retain the two different axis contents. The
quantities \(\bar\Pi_V,\bar Q_V\) are coprime, since on any one of
\(\bar v,\bar w,\bar w-\bar v\) vanishing modulo a prime the quadratic
reduces to the square of a unit. The horizontal assertion is the same.
Thus, outside \(G_VG_H\), a prime on exactly one primitive axis cannot
divide \(g\). If it divides both, then the two summands of \(\mathcal R_0\)
have the two primitive axis depths. Unequal depths give their minimum
in \(\mathcal R_0\); equal depths allow additional cancellation.
This also computes the depths in the overlapping case when \(p\mid M\),
after adding \(v_p(G_H)\) and \(v_p(G_V)\) to the respective summands.

Put \(N=4M\bar\Pi_V\bar\Pi_H\), and write \(D_x,D_y\) for the two
positive reduced denominators. Each is
\(D_i=\ell_i^2/\gcd(\ell_i^2,N)\), since \(\Delta=M^3\bar\Pi_V\bar\Pi_H\).
Put \(R_*=\mathcal R_0/s\).
For \(l=\operatorname{lcm}(\ell_x,\ell_y)\), the simultaneous formulas are
\[
 \gcd(D_x,D_y)=\frac{g^2}{\gcd(g^2,N)}
     \ \mid\ \frac{R_*^2}{\gcd(R_*^2,N)},\qquad
 \operatorname{lcm}(D_x,D_y)=\frac{l^2}{\gcd(l^2,N)} .
\]
At each prime these follow from commuting the minimum and maximum
with the increasing operation \(n\mapsto\max(2n-v_p(N),0)\).
In particular
\[
 \operatorname{lcm}(D_x,D_y)
  \ \ge\ \frac{(\ell_x\ell_y)^2}{N R_*^2}
  \ \ge\ \frac{\bar A^2\bar C^2 T^4}{N R_*^2}.
\]
The gcd restriction concerns shared factors, while the lcm lower bound
also includes the two private denominator factors.
Writing the reduced ratio \(r=P/Q\) with \(P,Q>0\) gives the separate
height comparison \(\max(P,Q)\ge\max(\bar A,\bar C)T/R_*\).

## The constraint from the six actual transversal roots

The even scores \(a,b,c\) and the odd scores \(x,y,z\) have equal sums
and equal products after cubing. Their signed second-symmetric difference
is \(\Delta\). Evaluating the odd characteristic polynomial at any
even cube \(s^3\), where \(s\) is one of \(a,b,c\), gives
\[
 (s^3-x^3)(s^3-y^3)(s^3-z^3)=-\Delta s^3 .
\]
If a modulus divides both physical differences, the three odd cubes
agree modulo the modulus. For any even score \(s\) which is a unit
there, we obtain the explicit residue cube
\[
             \Delta\equiv\big((z^3-s^3)/s\big)^3.
\]
At a common prime \(p\nmid\Delta\), some even score must be a unit:
if all even scores vanished, equality of products and the common odd
cube would make all odd cubes vanish as well. This would give
\(\Delta=0\bmod p\) from the second-symmetric difference. The same unit
persists modulo every power of \(p\), so the cube congruence holds
at the full shared depth. In particular \(\Delta\) is a cube modulo
the prime-to-\(\Delta\) part of \(\gcd(L_x,L_y)\), by CRT. If the common
odd cube is zero modulo \(p\) at such a prime, the formula sharpens
to \(\Delta\equiv-s^6\bmod p\). At primes dividing \(\Delta\) for which
an even score is still a unit, any depth of \(\Delta\) below the
shared modulus exponent must be a multiple of three.

The nine pivots give a further depth bound.
Set \(n=\min(v_p(L_x),v_p(L_y))\), \(m=v_p(G_VG_H)\) and
\(\delta=v_p(\Delta)\). The characteristic evaluation shows that
all six cubes agree modulo \(p^{\lceil\min(n,\delta)/3\rceil}\).
The even and odd transversal through any pivot differ by its cube
times the determinant of its complementary rectangle of cube values.
The determinant is a signed mixed gap product \(V_iH_j\). Consequently
\[
 \min(n,\delta)\le
  3\min_{i,j}\bigl(v_p(V_iH_j)+3v_p(g_{ij})\bigr).
\]
This formula retains the pivot contribution at nonunit primes. If
some unit pivot attains the minimum mixed-gap valuation \(m\), in
particular if all nine pivots are units, then
\[
                  \min(n,\delta)\le3m.
\]
With \(\delta=3m+e+f\), where \(e,f\) are the two primitive axis excesses,
any \(e+f>0\) forces \(n\le3m\). The common reduced denominator then has
depth at most \(\max(3m-e-f-v_p(4),0)\). This includes overlap primes
with positive content on both axes. The proof uses the same identities
at the ramified and unramified primes.

These are restrictions from actual transversal roots on the shared
part of the two affine differences. They leave the private parts
uncontrolled. A uniform small denominator would require one fixed
integer \(B_*\) with \(\ell_x^2\mid B_*N\) or \(\ell_y^2\mid B_*N\)
on every full grid. The choice of an entire form must be made per
grid, since independent choices of the better form at each prime
only bound the gcd.
[Characteristic evaluation at arbitrary moduli and the physical prime theorem](../lean/WholeSquareSpectralResultant.lean)

## Uniform height estimates in terms of the two denominators

The identities \(A=w(j-h)+h(w-v)=j(w-v)+v(j-h)\) and
\(C=h(w-v)+jv=wh+v(j-h)\) give
\[
\begin{aligned}
 T^2&\le \min(vj,wh)\,D_x,\\
 T^2&\le \min\bigl(w(j-h),j(w-v)\bigr)\,D_y .
\end{aligned}
\]
For example, \(A^2\ge4wh(w-v)(j-h)\) and \(L_x\ge AT\), while
\(L_x^2\le4\Delta D_x\). The three other estimates follow from the
other two-term expressions. With \(Z\) the largest physical root,
\(Z^3=T+w+j\), so every sorted full grid satisfies
\[
 4T^2\le (Z^3-T)^2\,\min(D_x,D_y).
\]
For a supplied denominator cutoff \(B_0\), this gives
\[
 Z^3\le(1+\tfrac12\sqrt{B_0})(w+j).
\]
The estimate is uniform over all directions. It bounds the base
translation in terms of the spans and a denominator cutoff, while a
bound independent of the spans and the cutoff remains open. On the
primitive axes, the elementary estimates
\(\bar\Pi_V\le\bar w^3/4,\ \bar Q_V\le\bar w^2\) and their transposes
also give \(4g\le4\mathcal R_0\le(\bar w\bar j)^2(w+j)\).
[Height comparisons in Lean](../lean/WholeSquareSpectralResultant.lean)

Lean checks the physical labels, positive factorization and inversion,
exact Bézout elimination, the denominator height inequalities, the cube
congruences, and the prime-power implication for all nine mixed products.
The depth summaries and the gcd and lcm of reduced denominators follow
from the given primewise calculations.
[Lean audit](../evidence/WholeSquareSpectralResultant.kernel.log)
