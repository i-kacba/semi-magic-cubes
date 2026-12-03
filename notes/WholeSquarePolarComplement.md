# Inverse polar content and the two-line defect bound

Let \(x<y<z\) be positive primitive integer roots. Write \(y=x+tm\),
\(z=x+tn\) with \(0<m<n\), \(t>0\), and \(\gcd(m,n)=\gcd(x,t)=1\).
Put
\[
 S=x+y+z,\quad N=zn+x(n-m),\quad Q=m^2-mn+n^2,\quad
 h=\gcd(y^3-x^3,z^3-x^3).
\]
The polar content removed from \((x^2-yz,y^2-xz,z^2-xy)\) is \(t\delta\), where
\(\delta=\gcd(S,N)=\gcd(Q,h/t)\). Define
\(U=S/\delta,\ V=N/\delta,\ e=Q/\delta\). The primitive polar is
\[
 (V-Un,V-U(n-m),V)=(-2V+d,V-v,V).
\]
Thus \(d=3V-Un\), \(v=U(n-m)\), \(r=d-v=te\), and
\[
 U=\gcd(3V-d,v),\qquad V^2-(-2V+d)(V-v)=Ue\,z.
\]
The second polar consequently has content \(\lambda=Ue\), by polar
involution and primitivity of \((x,y,z)\). Both \(U\mid v\) and \(e\mid r\).
[Exact extraction](../lean/WholeSquarePolarGapGcd.lean) ·
[Polar coordinates and involution](../lean/WholeSquareReverseRowConjugateControl.lean) ·
[Inverse factors](../lean/WholeSquarePolarComplement.lean)

On a full sorted grid, let \(Z=g_{22}\) and
\(w=\gcd(h_j,k_i)\) for primitive roots \(h_j,k_i\) at the chosen crossing.
The crossed-height inequality now reads
\[
 Zw\,\lambda_h\lambda_v\le
 (3V_h^2-V_hd_h)(3V_v^2-V_vd_v).
\]
Here the sharper exact factor on an axis is
\(3V^2-Vd-(2V-d)v\). These formulas improve the upper envelope for
\(Z\) at that crossing. The line identities permit growing \(d\) with
\(d/V\) tending to zero and \(\lambda\) fixed, as the controls below show.
The inequality gives a lower bound on \(V_hV_v/\sqrt w\) in terms of
\(Z\) and the two inverse contents. [Physical height](../lean/WholeSquarePhysicalScale.lean) ·
[Crossed inverse contents](../lean/WholeSquarePolarComplement.lean)

## The common gap on full grids

Set \(L=xU+tV\) and \(G=\gcd(m(L-tv),nL)\). The two primitive cube
gaps are \(t\delta m(L-tv)\) and \(t\delta n L\). If the physical
line has content \(s\), the common physical gap gcd on the whole
axis is
\[
                         \Gamma=s^3t\delta G.
\]
Every parallel line contributes its own factors to this same
equality, including a line through the actual middle root. In
particular \(s'^3 t'\delta'\mid s^3t\delta G\) at each parallel line.
The portion of the other line's carrier outside the selected
carrier obeys the sharper budget
\[
 \frac{s'^3t'\delta'}{\gcd(s'^3t'\delta',\,s^3t\delta)}\mid G .
\]
Applying the formula to the transpose treats the second axis.
[Full-grid gap identity](../lean/WholeSquarePolarComplement.lean)

- If \(2z>3V^2\), then \(\lambda=U=e=1\) and
  \(\delta=S=Q\) is maximal. The inverse ordinary steps are
  \(t=r\), \(n=3V-d\), \(m=n-v\). The formula for \(L=x+rV\) gives
  \(3L=n^2-nd+d^2\), with \(\gcd(L,r)=1\). Consequently
  \[
          G\mid v(r^2-rv+v^2)(r^2+rv+v^2)\le d^5.
  \]
  The three factors account for \(\gcd(L,L-rv)\), \(\gcd(n,L-rv)\)
  and \(\gcd(m,L)\), respectively. This controls the remaining
  common-gap cofactor on the selected line, and the same raw gap
  transports its divisors to the other lines. The bound grows with
  \(d\); the real lower bound on the larger defect supplies no cap
  on this cofactor.
- If \(2z\le 3V^2\), the line admits two explanations. When
  \(\lambda=1\), the full normalized deficit is real and
  \[
               \tfrac32 V^2\le Vd+(2V-d)v\le3Vd,
  \]
  so \(d\ge V/2\). When \(\lambda\ge2\), the exact factors
  contributing to shrinkage of the inverse height are \(U\mid v\)
  and \(e\mid r\). Unbounded \(d\) permits a fixed value of either
  factor, and even a fixed product. The common-gap identity retains
  \(G\) and all three physical scales on each axis.

There is also a lower bound at *other* intersections on the same
axis. The ratio \(\rho=(z^3-y^3)/(z^3-x^3)\) is common to the three lines
and satisfies
\[
 \frac{n-m}{n}\le\rho\le\frac{3(n-m)}n.
\]
On any parallel line, \(n'\ge1/\rho\) since its reduced tail step
\(n'-m'\ge1\). Using \(3V'-d'=U'n'\) yields
\[
                           9(n-m)V'>U'n.
\]
Thus a very small common tail ratio forces all three reduced
polar coordinates on that axis up, even if a parallel line has
large inverse content. This result uses the actual gaps, not just
a matching ratio on the two outer rows.
[Shared tails and polar floor](../lean/WholeSquarePolarComplement.lean)

## One-line and incomplete-grid controls

The following one-line families use the primitive polar
\((-2V+d,V-v,V)\). Take its inverse and divide by the content of those
three roots. They are positive and strictly increasing for the
indicated growing parameters. The original polar survives this
operation by involution.

- \(v=1,r=a,V=a^2,d=r+1\), with \(a\ge2\). The inverse ordinary
  differences have gcd \(r\) and the first inverse root is \(1\bmod r\).
  Thus \(U=e=1\), while \(d\to\infty\) and \(z/V^2\to3\). In particular
  maximal extraction can coexist with large defects and small relative
  defects.
- \(v=2,r=a,V=a^2,d=r+2\), with odd \(a\ge3\). The inverse ordinary
  differences have gcd \(2r\); the first inverse root is even and is
  \(4\bmod r\). Consequently \(\lambda=2\), with \(U=2,e=1\), and
  \(z/V^2\to3/2\).
- \(v=1,r=7^a,V=49r^2+2,d=r+1\), with \(a\ge2\). The inverse differences
  have gcd \(r\), and the first inverse root is \(7\bmod 49\).
  Here \(\lambda=7\), with \(U=1,e=7\), and \(z/V^2\to3/7\).
- \(r=a,v=2a,V=2a+1,d=3a\), for positive even \(a\) prime to 3.
  The inverse differences have gcd \(a\), and the first inverse
  root is \(3\bmod a\). Thus \(\lambda=1\) even though \(z/V^2\to1\).

The common-gap cofactor can grow on one line even with fixed inverse
content. Choose \(v\in\{1,2\}\), take \(r\) an odd multiple of 3,
and set \(d=r+v\), \(D_0=r^2-rv+v^2\). Choose \(V\) arbitrarily
large subject to
\[
                  V\equiv1\pmod r,\qquad
                  3V\equiv r+v\pmod{vD_0}.
\]
The Chinese remainder theorem applies because \(D_0\) is coprime
to \(3rv\) and \(v\) is coprime to \(3r\).
The inverse ordinary differences have gcd \(rv\). The first inverse
root is congruent to \(v^2-3v+3=1\bmod r\), and is divisible by \(v\)
by parity when \(v=2\). Thus the inverse content is exactly \(v\).
After dividing by that content, \(U=v\), \(e=1\), \(t=r\),
\(n=(3V-d)/v\), and \(m=n-1\). In this chart
\[
                  3(L-rv)=D_0+vn(vn-d).
\]
Hence \(D_0\mid n\), \(D_0\mid L-rv\), and \(D_0\mid G\), while
\(\delta=Q\equiv1\pmod{D_0}\). This gives an unbounded retained
divisor for both \(v=1\) in the near-sharp regime and \(v=2\) in the
complementary regime. [Quadratic divisor check](../lean/WholeSquarePolarComplement.lean)

The fixed-corner eight-cube control has all four available crossed
polar ratios unbounded. The two-row control has all nine roots
integral, with arbitrarily large \(V\) on all six lines, but its
actual central cube fails the additive equation. Its ratio match
therefore fails to give the common physical gap gcd used above.
These are controls for the weaker hypotheses. The formulas on
full grids establish a divisor budget and a propagated lower
bound, with no absolute upper bound at another crossing.
[Four-line control](WholeSquarePolarSharpness.md) ·
[Nine roots with an unsynchronized middle cube](WholeSquarePolarMiddle.md)

## Quantitative real estimate on the near-sharp chart

Take both axes in the near-sharp regime and use the hypotheses and
notation of the original defect argument. Put \(X=r_h/V_h\),
\(Y=r_v/V_v\), \(\eta=d_h/V_h+d_v/V_v\). Write \(I_j=1\) when
\(j=0\) and \(I_j=0\) otherwise. Assume \(\eta\le1/1000\).
For one axis with \(X=r/V\) and \(W=v/V\), the inverse roots divided
by \(3V^2\) are exactly
\[
 f_0=1-(4X+3W)/3+(X+W)^2/3,\quad
 f_1=1-(X+3W)/3+W^2/3,\quad
 f_2=1-(X+3W)/3+(X+W)W/3.
\]
With \(H_b=f_b/f_j\), the linear term for \(H_b-1\) is
\((I_j-I_b)X\) and its error is at most \(4\eta^2\).
The factor \((n-v)n/(3h_j)\) has linear term \((I_j-1/3)X\) after
subtracting 1, with the same error bound. These follow by subtracting
the two first-order terms before dividing by \(f_j\ge1-2\eta\).
Cubing a normalized root gives a displacement at most \(7\eta\),
with error at most \(25\eta^2\) around three times its linear term.
[Line and cube-coordinate estimates](../lean/WholeSquarePolarRemainder.lean)

Set \(A_a=K_a^3, B_b=H_b^3-1\). The full normalized root matrix
is \(\Phi_0(A_a+B_b)\), with \(\Phi_0(s)=s^{1/3}\).
Its determinant is the product of the two cube Vandermondes and
\(\det E(A,B)\). The uniform estimate is
\[
 \left|\det E-\frac1{27}+\frac5{81}
       \left(\sum A_a+\sum B_b-3\right)\right|
 \le 3000000(7\eta)^2 .
\]
It follows from Taylor's estimate for the mixed divided differences
with orders up to two on either axis. In particular no lower bound
on the adjacent spacings is needed.
[Derivative remainder](../lean/WholeSquarePolarTaylor.lean) ·
[Newton entry and determinant](../lean/WholeSquarePolarNewton.lean)

To track the constants, write \(J_h=(3I_j-1)X\) and
\(J_v=(3I_i-1)Y\). Each cube-to-root gap factor
\((H_a^2+H_aH_b+H_b^2)/3\) differs from
\(1+(2I_j-I_a-I_b)X\) by at most \(12\eta^2\).
Thus the normalized horizontal Vandermonde factor
\[
 F_h=\frac{h_j^2\,\mathcal V(H^3)}{81(v_hr_h) r_h^2}
\]
has \(|F_h-1-(7/3)J_h|\le120\eta^2\) and
\(|F_h-1|\le6\eta\), and similarly vertically. Indeed it is
the product of the three gap factors and \((n-v)n/(3h_j)\).
Each differs from 1 by at most \(3\eta\), so all terms of
degree at least two contribute at most
\(54\eta^2+108\eta^3+81\eta^4\). The error bound for
\(C=27\det E\) around \(1-5(J_h+J_v)\) is \(4\cdot10^9\eta^2\).
Since \(|F_h F_v|\le2\), \(|F_hF_v-1|\le13\eta\), and the error
of that product around \(1+(7/3)(J_h+J_v)\) is at most
\(276\eta^2\), the normalized full determinant satisfies
\[
 \left|D/L_*-243\big(1-(8/3)(J_h+J_v)\big)\right|
       \le 2\cdot10^{12}\eta^2,
 \qquad L_*=(v_hr_h)(v_vr_v)r_h^2r_v^2.
\]
Here \(D=w\det(g)/(s_hs_v)\) as in the original argument.

For the tail mixed difference, use the order \((1,1)\) Newton
entry on the two tail nodes in each cube coordinate. Append a
third node at distance \(\eta^2\) past the last cube node.
The appended nodes have displacement at most \(4\eta\), by the
linear cube estimate, and do not enter the order \((1,1)\) entry.
Since \(P_2=-2/9\) and \(P_3=10/27\), this entry multiplied by
\(-9/2\) equals \(1-5(I_jX+I_iY)\) up to
\(600000\eta^2\). The bound is
\((9/2)2048(8\eta)^2+(5/3)50\eta^2\) or smaller.
Multiplying by the two tail gap factors adds
\(2(I_jX+I_iY)\) to the linear term. Their product has error
at most \(33\eta^2\) around its linear approximation, is at most
2 in absolute value, and differs from 1 by at most \(7\eta\).
Hence
\[
 \left|\frac{T}{2(v_hr_h)(v_vr_v)}-(1-3(I_jX+I_iY))\right|
       \le4100000\eta^2.
\]
The sign uses \(T=w(g_{12}+g_{21}-g_{11}-g_{22})\). This step
uses the actual middle root and its additivity.

The integer \(D-324r_h^2r_v^2T+405L_*\), divided by \(L_*\),
is \(648(X+Y)\) up to \(3\cdot10^{12}\eta^2\).
Applying the integral cutoff gives the explicit bound
\[
                  \min(V_h,V_v)\le
                    2\cdot10^{13}\max(d_h,d_v)^9.
\]
When \(\eta>1/1000\), the elementary bound
\(\eta\le2\max(d_h,d_v)/\min(V_h,V_v)\) suffices.
The same integer also retains a divisor at the crossing.
Indeed \(T\) and \(D\) are both multiples of \(w\), so
\(\ell=\gcd(w,405L_*)\) divides \(D-324r_h^2r_v^2T+405L_*\).
On the near-sharp chart \(r_s=t_s\), which is coprime to every
root of its primitive line. Hence
\(\ell=\gcd(w,405v_hv_v)\). If \(m=\min(V_h,V_v)\) exceeds
\(12\cdot10^{12}d_*^2\), the same residual bounds make that
integer positive and at most \(1298d_*^9/m\). Its divisibility
therefore gives
\[
                   m\,\gcd(w,405v_hv_v)\le1298d_*^9.
\]
This controls precisely the overlap of the crossing gcd with
the two reduced tail steps and the fixed factor. It leaves the
part of \(w\) prime to \(405v_hv_v\) free in this argument.

The Lean modules prove the Newton remainders, the scalar
Taylor and product estimates, and the final cutoff with its
explicit residual input. The written specialization identifies the
intermediate factors with the actual grid and substitutes the
bounds into that cutoff. No geometric finiteness input is needed
for the defect estimate.
[Integral reduction, assumptions and full-grid normalization](WholeSquarePolarSharpness.md) ·
[Remainder combination and cutoff](../lean/WholeSquarePolarRemainder.lean)

[Lean 4.33.1 pins, source SHA-256 and kernel axiom output](../evidence/WholeSquarePolarComplement.kernel.log)
