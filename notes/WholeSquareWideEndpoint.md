# Endpoint discrepancies on the full wide branch

Let \(g\) be a sorted positive grid, \(m=g_{00}\), \(Z=g_{22}\), with \(Z>2m\). All allowed row and column reversals and transpositions retain the physical roots. A card anchored at any physical root and normalized by any other physical root therefore has anchor ratio at least \(m/Z\). The nine-form Newton chart itself requires the physical minimum for its zero endpoint and the physical maximum for its unit endpoint. Changing the card cannot improve the power of \(Z\) in the \(76/85\) anchor hypothesis. It may relabel the gaps of the chosen rectangle. The full-chart real gate still includes the node budget in the Newton estimate. [Checked \(76/85\) margin](WholeSquareCenterNewton.md#the-exact-7685-threshold)

## A bound from the ends of the long axis

Write \(a,b;c,d\) for the ordered roots of a rectangle. Define its cube gaps and positive step contrast by
\[
  H=b^3-a^3=d^3-c^3,\quad V=c^3-a^3=d^3-b^3,\quad
  E=(b-a)-(d-c)>0.
\]
If \(S=a^2+ab+b^2\) and \(T=c^2+cd+d^2\), the exact relation is
\[
  E S T=H(T-S).
\]
In particular, when \(d\le Z\) and \(V\ge7Z^3/16\), cube factorization gives \(a\le(41/48)c\) and \(b\le(41/48)d\), so \(S\le(3/4)T\) and \(b-a\le4E\). This estimate uses no comparability between \(m\) and \(Z\).

The two full transverse spans add to \(Z^3-m^3>7Z^3/8\). Thus at least one full axis can transport any step on the other axis across \(7Z^3/16\) or more. Apply the estimate to a pair of rows or columns at the two ends of that long axis. An integer bound \(E\le K\) bounds the low-end step by \(4K\). The middle step lies between the two extremes. All three are positive distinct integers, which supplies the existing explicit parallel-step bound
\[
       Z\le 3^{\,12^{17172}(4K)^{36450}}.
\]
The proof of this cutoff in Lean takes the existing explicit cubic specialization of Bérczes–Evertse–Győry as its sole arithmetic premise. Transposition covers the other long axis. Hence beyond the stated cutoff every step contrast transported along a long axis exceeds \(K\). [Explicit parallel-step theorem and external input](WholeSquareWideArithmeticExplicit.md)

## Power estimates at unequal ends

For an upper endpoint \(b\) and its cube gap \(H\), the step is
\[
 b-a=b\bigl(1-(1-H/b^3)^{1/3}\bigr).
\]
The first term is \(H/(3b^2)\). The positive remainder is exactly \((b-a)^2/b-(b-a)^3/(3b^2)\) and is at most \(H^2/b^5\). Comparing the two upper endpoints \(b<d\) gives the checked crosscheck
\[
 \left|E-\frac H3(b^{-2}-d^{-2})\right|\le H^2/b^5 .
\]
This handles unequal endpoint scales separately. For example, if \(b\gg Z^\beta\) and \(H\ll Z^\theta\), then the first error tends to zero when \(2\theta<5\beta\), independently of the size of \(d/b\). A higher-order expansion through order \(k\) has error \(O_k(H^{k+1}/b^{3k+2})\) when \(H/b^3\le\eta<1\), with a constant depending on \(\eta\). The far end can admit a power expansion even when the low end fails its small-parameter hypothesis. To force a contradiction for integral roots via rounding, the approximations must also exclude the integer value of the step or discrepancy.

There is a direct two-gap bound as well. The step across \(V\) in each of the two perpendicular lines is between \(V/(3d^2)\) and \(V/(3a^2)\). Expanding \(T-S=(c-a)(c+a+d)+(d-b)(a+d+b)\) in the exact identity gives
\[
       2 a H V \ \le\ 9d^6 E,\qquad
       9a^6 E\ \le\ 2 d H V. \tag{1}
\]
For \(a\ge\kappa Z\), \(E\ge1\) and \(HV\le C Z^{5-\epsilon}\), this yields the explicit cap \(Z\le(2C/(9\kappa^6))^{1/\epsilon}\), also when one gap is very short and the other very long. The separate critical-gap bound \(H^3\le CZ^4\) for any one of the six gaps remains available without the lower bound on \(a\). [Critical-gap theorem](WholeSquareWideArithmeticExplicit.md)

The same factorization can retain the unequal upper endpoints. Since \(S\ge b^2,\ T\ge d^2\), the two terms in \(T-S\) are bounded above by \(3dV/c^2\) and \(3dV/d^2\), respectively. Thus \(b^2c^2d E\le6HV\). In the other direction, \(T-S\ge d(d-b)\ge V/(3d)\) and \(ST\le9d^4\), giving \(HV\le27d^5 E\). In particular, if both arms \(b,c\) are at least \(\kappa Z\), a product bound \(HV\le C Z^{5-\epsilon}\) cuts off integer height even when the remaining corner \(a\) is much smaller. The resulting cutoff is \(Z\le(6C/\kappa^5)^{1/\epsilon}\).

## Complete real parameters and the compact interior obstruction

Normalize all cube values by \(Z^3\). Take
\[
 t=m^3/Z^3,\quad v_0,v_1,h_0,h_1>0,\quad
 t+v_0+v_1+h_0+h_1=1,\quad 0<t<1/8.
\]
The nine values are \(t+V_i+H_j\), where \(V_i\) range over \(0,v_0,v_0+v_1\) and \(H_j\) over \(0,h_0,h_0+h_1\). Delete the hyperplanes where two values coincide. The Lean reconstruction covers the entire sorted wide real chamber in both directions. All reversals, transpositions and choices of endpoints refer to this same array. The chamber is exhausted by compact sets given by a positive lower bound on \(t,1/8-t\), the four gaps and all pairwise separations. Approaching a boundary can involve the small anchor, a thin gap, a collision or \(Z=2m\). Proximity to a boundary without a power rate does not by itself give one of the height gates above.

The rates matter separately on each collar. For example, with \(t\asymp1/\log Z\) and fixed positive separated gap proportions, \(m/Z\asymp(\log Z)^{-1/3}\). This misses every fixed positive anchor saving. Even the lower bound in (1) is then of order at least \(Z/(\log Z)^{1/3}\) for the endpoint discrepancies. If \(t\) stays positive and one normalized gap is of size \(Z^{-\gamma}\), \(1/2<\gamma<1\), with the other gaps kept positive, the corresponding transported contrast is of order \(Z^{1-\gamma}\) on a long transverse axis. The first power approximation has error \(O(Z^{1-2\gamma})\), while the leading term still grows and requires its own integer restriction. For the collision collar, the integer root spacing gives
\[
  |r_i^3-r_j^3|/Z^3\ \ge\
    \bigl(\max(r_i,r_j)/Z\bigr)^2/Z
\]
for distinct physical integral roots \(r_i,r_j\). With one root at least \(\kappa Z\), a proposed collision of size \(O(Z^{-1-\epsilon})\) therefore cuts off height. An ordinary near collision with all axial gaps comparable to \(Z^3\) leaves (1) at linear size. The upper collar \(t\uparrow1/8\) retains comparable anchors. These real rate comparisons complement the strict power windows and expose the additional integer conditions needed in the intervening ranges.

In particular, take the open set with \(1/64<t<3/32\), all four gaps \(>1/100\) and every pairwise separation \(>1/100\). It has compact closure within the chamber. Lean checks openness, a rational interior cube-value witness and a real realization at every real scale \(Z>0\). Uniformly over the open set, every card anchor ratio is at least \(1/4\). Every rectangle on any two distinct rows and columns has discrepancy at least \(Z/180000\) by (1). Flipping an axis changes its sign and transposition gives the same absolute discrepancy. The gap products are of order \(Z^6\), so the small-product cutoff misses this open set even if a different rectangle is chosen at each height.

Fixed-order endpoint power expansions also have linear-sized errors on this compact set. In \(1-(1-x)^{1/3}=\sum_{n\ge1}c_n x^n\) all \(c_n>0\). The error of the discrepancy after order \(k\) is the sum of the positive terms \(c_n H^n(b^{1-3n}-d^{1-3n})\) for \(n>k\). The first unmatched term alone is at least \(c_n(3n-1)(1/100)^{n+1}Z/3\), since \(H\ge Z^3/100\) and \(d-b\ge Z/300\). This gives a strict obstruction for fixed-order endpoint expansions on the real open set. It gives no escaping sequence of integral grids.

## The arithmetic condition left on the open set

A rational point of the normalized cube-value chamber lifts to a full rational root grid exactly when each of the eight nontrivial values is a rational cube. Equivalently, choose positive rational normalized roots \(r_{00},r_{10},r_{20},r_{01}\). In addition to the maximum \(r_{22}=1\), the following four specified quantities must all be cubes with the prescribed real order:
\[
\begin{aligned}
r_{02}^3&=1-r_{20}^3+r_{00}^3,&
r_{11}^3&=r_{10}^3+r_{01}^3-r_{00}^3,\\
r_{12}^3&=1+r_{10}^3-r_{20}^3,&
r_{21}^3&=r_{20}^3+r_{01}^3-r_{00}^3.
\end{aligned}
\]
In the primitive integral lift, \(Z\) is the least common denominator of all nine normalized roots. Clearing with that denominator gives gcd one, since a common divisor would produce a smaller clearing denominator. A bound on this denominator, or an exclusion of these simultaneous rational cube conditions on the open set, would remove this obstruction.

Every nonempty real open subbox of the chamber admits profiles with these five roots rational and with all nine roots in \(\mathbb Q_p\) at any prescribed finite set of primes. Indeed, the four free positive real roots are coordinates on the chamber. They give \(t=r_{00}^3\), \(v_0=r_{10}^3-t\), \(v_1=r_{20}^3-r_{10}^3\) and \(h_0=r_{01}^3-t\), and the inverse takes the positive cube roots of the four corresponding values. Use weak approximation on these four coordinates to put the profile inside the subbox while taking all four roots sufficiently close to 1 at every indicated prime. Each of the four displayed quantities is then close to 1 and has a local cube root by Hensel, including at 3 with precision at least \(3^3\). The four extra roots must still exist simultaneously over \(\mathbb Q\). This construction varies the profile and has no implication about solving those four global equations.

The Lean module checks the endpoint error, the two-gap bounds, the long-axis height cutoff with its explicit arithmetic premise, the real normalization and the uniform open-set obstruction for all anchors and rectangles. The higher binomial terms, the compact exhaustion and the global and local arithmetic interpretations are written arguments. [Lean](../lean/WholeSquareWideEndpoint.lean) · [Pinned audit](../evidence/WholeSquareWideEndpoint.kernel.log)
