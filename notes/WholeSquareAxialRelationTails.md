# Repeated coefficient types on one axis

Fix three first-column cube values \(0<A_0<A_1<A_2\) and three common column offsets \(0=C_0<C_1<C_2\). For any row pair with endpoints \(a<b\), write \(P_j=(\sqrt[3]{a+C_j},\sqrt[3]{b+C_j})\). Its three marks lie on the same real cubic \(y^3-x^3=b-a\). In the natural lift of the positive branch let \(\tau_j\) be the integral of the invariant differential from the flex, oriented so \(0<\tau_2<\tau_1<\tau_0\). A zero-winding relation is an equality among these real integrals; the group law initially gives an equality modulo the real period \(T\).

For a **fixed** coefficient tuple, any of the following zero-winding equalities holds for at most one row pair among \(01,02,12\); transposition gives the same conclusion for column pairs.

- \(e\tau_0=m\tau_1+n\tau_2\) or \(e\tau_2=m\tau_1+n\tau_0\), for \(m,n\ge0\), \(m+n>0\).
- \(a_0\tau_0+a_2\tau_2=b_1\tau_1\) if \(a_0,a_2\ge0\), \(b_1>0\), and \(b_1\ge a_0+a_2\). In particular the middle-point progression \(2P_1=P_0+P_2\) cannot repeat on two row gaps.

Different coefficient tuples can occur on different gaps. The second test leaves the middle-isolated interval \(a_0<b_1<a_0+a_2\) open; \(b_1\le a_0\) is already impossible for a zero-winding equality with nonnegative outer weights and \(a_0>0\). Larger coefficients can have nonzero winding. These tests give no absolute bound on the height of a grid. [Lean](../lean/WholeSquareAxialRelationTails.lean) · [Axiom audit](../evidence/WholeSquareAxialRelationTails.kernel.log)

If each side of an integer relation has total weight at most three, the only three-mark type that can repeat on two gaps is \(P_0+2P_2=2P_1\), up to a common sign. Indeed \(1\le a_0<b_1<a_0+a_2\le3\) forces \((a_0,b_1,a_2)=(1,2,2)\). The smallest mark must then be a rational double, \(P_0=2(P_1-P_2)\). These implications are checked by `small_middle_repeat` and `repeated_type_divisibility`. A separate nonsingularity argument excludes this same type on all three gaps. [Three-gap determinant](WholeSquareAxialLogDeterminant.md)

## Compact coordinates for the actual differential

Use \(t=(1+C)^{-1/3}\). Set \(B_a(t)=1+(a-1)t^3\) and \(X_a(t)=B_a(t)^{1/3}/t\). Then \(X_a(t)^3=a+t^{-3}-1\), and
\[
 -X_a'(t)/X_b(t)^2 = w_{ab}(t)
 = B_a(t)^{-2/3}B_b(t)^{-2/3}.
\]
The right side is positive and continuous up to \(t=0\). The limit \(t\to0^+\) corresponds to the flex at infinity. Thus \(\tau_j=M_{ab}(t_j)\), where \(M_{ab}(t)=\int_0^t w_{ab}(s)\,ds\) and \(t_j=(1+C_j)^{-1/3}\). The root equation and the pullback of the differential are checked by `root_cube` and `invariant_differential`.

For \(c>a\), the ratio \(w_{cb}(t)/w_{ab}(t)=(B_a(t)/B_c(t))^{2/3}\) decreases strictly with \(t\) on \([0,1]\). For \(0\le s<u<v\le1\), its values on \([s,u]\) exceed its value at \(u\) away from that endpoint; the reverse inequality holds on \([u,v]\). Integrating the two strict comparisons proves that
\[
 \frac{M_{ab}(u)-M_{ab}(s)}{M_{ab}(v)-M_{ab}(s)}
\]
strictly increases when either parameter increases. Apply this first to \(01\to02\), then to \(02\to12\). This comparison of definite integrals is proved in `band_ratio_left`, `ordered_gaps`, and `ordered_truncated_gaps`.

Divide the earliest-isolated equality by \(\tau_0\); both ratios on the right strictly increase. For a latest-isolated equality divide by \(\tau_2\); both ratios decrease. For the middle-isolated equality normalize instead by \(\tau_0-\tau_2\):
\[
 a_0=b_1\,\frac{\tau_1-\tau_2}{\tau_0-\tau_2}
 +(b_1-a_0-a_2)\frac{\tau_2}{\tau_0-\tau_2}.
\]
The first ratio increases strictly by the truncated comparison at \(s=t_2\). The second increases because \(\tau_2/\tau_0\) does. In the stated coefficient range the entire right side increases strictly. The two algebraic deductions are `endpoint_types` and `middle_types`.

## Winding and formal scope

The real cubic is a circle with this integral as its additive parameter modulo \(T\). The positive branch has length \(T/3\). Indeed, writing \(D=b-a\), the integral of \(dx/y^2\) over \(x>0\) is \(B(1/3,1/3)/(3D^{1/3})\). The interval \(-\sqrt[3]D<x<0\) gives the same beta integral by substituting \(-x^3/D\), and negation interchanges the remaining branch with the positive branch. Consequently, if each side of an integer relation has nonnegative coefficients with total at most three, its value lies strictly between \(-T\) and \(T\). A period multiple in this range equals zero. The inequality for a period multiple is `no_winding`. The real-group interpretation of integration and the equality of the three arc lengths are written inputs. The integral comparisons themselves need neither input.

The eight-root archives and real transverse examples concern different axes. This argument compares gaps on one axis, keeping the coefficients and marked positions fixed. [Ordered signed secants](WholeSquareAxialSecantCount.md) · [Height bridge](WholeSquareAxialHeightBridge.md)
