# The polar defect cutoff on a full grid

Let \(g\) be a sorted primitive positive integer grid with additive cubes.
Choose row \(i\) and column \(j\), with primitive root triples \(h,k\),
physical contents \(s,t\), and \(w=\gcd(h_j,k_i)\). For either primitive
line \(p\), write its reduced polar as
\((-2V_p+d_p,V_p-v_p,V_p)\). The strict threshold on that line is
\(3V_p^2<2p_2\). If the two chosen lines both pass it, then
\[
 \min(V_h,V_k)\le 2\cdot10^{13}\max(d_h,d_k)^9.
\]
The Lean statement takes the full grid and the two threshold inequalities.
It derives the chart, order, and integer residual from those inputs.
[Full-grid theorem](../lean/WholeSquarePolarGrid.lean) ·
[Analytic chart](../lean/WholeSquarePolarChart.lean)

## Exact use of the ninth root

Write \(H_b=h_b/h_j,\ K_a=k_a/k_i\), \(A_a=K_a^3\), and \(B_b=H_b^3-1\).
The additive equation and positivity at each of the nine cells give
\[
     g_{ab}=g_{ij}\Phi_0(A_a+B_b),\qquad \Phi_0(x)=x^{1/3}.
\]
In particular the center used in the determinant and difference is
the integer \(g_{11}\). Reconstruction gives \(g_{ij}=stw\) and
\(h_jk_i=g_{ij}w\). The determinant of the physical root grid is
divisible by \(st\). The two integers entering the proof are
\[
 D=w\,\frac{\det g}{st},\qquad
 T=w(g_{12}+g_{21}-g_{11}-g_{22}).
\]

Put \(r_h=d_h-v_h,\ r_k=d_k-v_k\). The verified near-threshold inverse
writes each primitive line as the inverse of its reduced polar with
no further scale. The exact factors used when substituting into the
Newton formula are the two cube Vandermondes and the two tail gaps:
\[
\begin{aligned}
 h_j^2\operatorname{Vand}(B)&=81v_hr_h^3 F_h,&
 k_i^2\operatorname{Vand}(A)&=81v_kr_k^3 F_k,\\
 h_j(B_2-B_1)&=3v_hr_hq_h,&
 k_i(A_2-A_1)&=3v_kr_kq_k.
\end{aligned}
\]
Here \(q_h=(H_1^2+H_1H_2+H_2^2)/3\) and \(q_k\) uses \(K\).
The factor \(F_h\) is the product of the three analogous pair factors
and \((3V_h-d_h-v_h)(3V_h-d_h)/(3h_j)\). The transpose gives \(F_k\).
For \(L=v_hr_h^3v_kr_k^3\), the normalizations are then
\[
 \frac DL=243 F_h F_k\bigl(27\det E_{\rm Newton}(A,B)\bigr),\qquad
 \frac{T}{2v_hr_hv_kr_k}=q_hq_k\left(-\tfrac92 E_{{\rm Newton},11}(A',B')\right).
\]
The first two entries of \(A',B'\) are the last two entries of \(A,B\).
The last synthetic entry of each is obtained by adding \(\eta^2\), where
\(\eta=d_h/V_h+d_k/V_k\). The order-\((1,1)\) Newton entry depends
only on the two actual nodes on each axis. The new analytic chart proof
verifies the polynomial, tail, and neighborhood inputs to the earlier
remainder bounds.

The integer \(D-324r_h^2r_k^2T+405L\) gives the stated cutoff after
substitution in the residual estimate on \(\eta\le1/1000\). Above that
range \(\eta\le2\max(d_h,d_k)/\min(V_h,V_k)\) suffices.
[Exact normalizations and substitution](../lean/WholeSquarePolarGrid.lean) ·
[Calibrated remainder bounds](../lean/WholeSquarePolarRemainder.lean)

## The complementary alternatives

For a primitive line \(p\), put
\[
 \epsilon_p=V_pd_p+(2V_p-d_p)v_p,\quad
 F_p^{\rm inv}=3V_p^2-\epsilon_p,\quad
 \lambda_p=F_p^{\rm inv}/p_2.
\]
The quotient is a positive integer and \(F_p^{\rm inv}=\lambda_p p_2\).
A crossing with at least one line below or at the threshold has exactly
one of the following two alternatives.

1. At least one of \(\lambda_h,\lambda_k\) is at least two. On that line
   \(2p_2<3V_p^2\) strictly.
2. Both inverse contents equal one, and at least one line satisfies
   \(3V_p^2\le2\epsilon_p\). On that line
   \(\epsilon_p\le3V_pd_p\), hence \(V_p\le2d_p\).

They retain the exact bound at the marked crossing
\[
                 Zw\,\lambda_h\lambda_k\le F_h^{\rm inv}F_k^{\rm inv},
                 \qquad Z=g_{22}.
\]
Either failure of the threshold improves the unweighted envelope
to \(2Zw<9(V_hV_k)^2\). The inverse-content branch can carry greater
arithmetic savings, and the real-loss branch can carry greater real
savings, as measured by the two exact factors above.
[Crossing alternatives and exact bound](../lean/WholeSquarePolarFar.lean)

## What survives multiplication with \(R,C\)

Use the strip contents \(r_i,c_j\) with products \(R,C\), and write
\(g_{ij}=(R/r_i)(C/c_j)u_{ij}\). The normalized scores are
\(A_\sigma=\prod_i u_{i,\sigma(i)}\). Their minimum is attained by the
identity in the ordered chamber. Put \(A=A_{\rm id}\).
Write the physical contents as
\(s_i=(R/r_i)a_i,\ t_j=(C/c_j)b_j\), with positive integers \(a_i,b_j\).
The exact reconstruction gives
\[
 u_{ij}=a_ib_jw_{ij},\qquad
 A=S\,W,\quad S=\prod_i a_i b_i,\quad W=\prod_i w_{ii}.
\]
Thus bounded \(A\) bounds all remaining line multipliers and all three
diagonal crossing gcds. It supplies no bound on the six strip contents
through this factorization. [Strip identities](../lean/WholeSquareCyclicWeighted.lean) ·
[Minimum ordering](WholeSquareCyclicArithmetic.md) ·
[Residual contents](../lean/WholeSquarePolarFar.lean)

Multiply the three exact crossed bounds and put
\(\Lambda=\prod_i\lambda_{h_i}\lambda_{k_i}\). The resulting inequality
with all six lines is
\[
 Z^3 W\Lambda\le\prod_i F_{h_i}^{\rm inv}F_{k_i}^{\rm inv}.
\]
After restoring the physical scales, its right-hand side is exactly
\(\Lambda\prod_i g_{i2}g_{2i}/((RC)^2S)\). The inverse contents and
the real loss factors have now combined into the original primitive
endpoints. With \(A=SW\) and \(T_{\rm id}=(RC)^2A\) the inequality is
\[
 Z^3 T_{\rm id}\le\prod_i g_{i2}g_{2i},
 \qquad
 u_{00}u_{11}u_{22}^2\le u_{02}u_{12}u_{20}u_{21}.
\]
The last form follows by substituting the strip factors and cancelling
\(u_{22}^2>0\). It is exactly the product of the two opposite-corner
inequalities for the rectangles from \((0,0)\), respectively \((1,1)\),
to \((2,2)\). Any use of just the numerical threshold savings discards
information from this exact product. The crossed multiplication
therefore adds no restriction to the ordered rectangle inequalities
in the bounded-minimum-\(A\) case.

The remaining inputs for a height bound concern the off-diagonal
normalized cells and the six strip contents in their actual cube
equations, with bounded \(a_i,b_j,w_{ii}\) as above. The existing
\(RC^3<Z^3\), \(R^3C<Z^3\) capacities and the estimate for the smaller
*nonidentity* cycle do not supply that input from \(A_{\rm id}\).
The previous one-line and incomplete-grid controls stay within
their stated hypotheses.
[Product equivalence and exact cancellation](../lean/WholeSquarePolarFar.lean) ·
[Identity case and remaining arithmetic](WholeSquareIdentityBoundary.md) ·
[Controls](WholeSquarePolarComplement.md)

[Lean 4.33.1 pins, source SHA-256 and kernel axiom output](../evidence/WholeSquarePolarGrid.kernel.log)
