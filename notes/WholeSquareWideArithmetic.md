# Arithmetic at the wide corner

Let the northwest roots be $a,b;c,d$. Write $U=g_{21}$, $V=g_{12}$, $Z=g_{22}$, $p=U-g_{20}$, and $q=V-g_{02}$. Their initial cube gaps are $A=b^3-a^3$ and $B=c^3-a^3$. All roots in the grid theorems are positive, distinct integers.

## The critical axial scale

The ninth-cube equation at $a$ gives

$$
  (Z-g_{20})Z^2 < Z^3-g_{20}^3
  =g_{02}^3-a^3<V^3.
$$

Together with $q V^2<B$ this gives

$$
  q^3(Z-g_{20})^2 Z^4<B^3 .
$$

Transposition gives the corresponding constraint on $A$. Thus $B^3\le C Z^4$ bounds the vertical step $q$ and the entire horizontal span at the far edge. In particular it bounds the two perpendicular steps used in the existing incident-arm theorem. A gap involving index 2 already satisfies $Z^2<H$, so $H^3\le CZ^4$ directly yields $Z^2<C$ there. [Mixed product and height criterion](../lean/WholeSquareWideArithmetic.lean)

Consequently any fixed bound on $H^3/Z^4$ on any one of the six gaps cuts off height. The choice of gap can vary. The critical height theorem has a computable integer bound from the explicit rational-field specialization of Bérczes–Evertse–Győry. [Formula and source audit](WholeSquareWideArithmeticExplicit.md)

## Two tests for the northwest block

Writing $m=\min(p,q)$, define the quadratic surplus

$$
 F=3(pU^2+qV^2-mZ^2).
$$

It equals $A+B-3mZ^2+(3p^2U-p^3)+(3q^2V-q^3)$. The ninth equation gives $3Z^2\le3U^2+2V^2$ if $V\le U$. With this order $B\le3F$, and the transpose bounds $A$ if $U\le V$. The surplus test $F^3\le C Z^4$ uses the critical gap bound at $27C$. It applies for arbitrary $p,q$.

If $d^3\le D Z^2$ and any of the four adjacent root steps within the northwest block is at most $K$, its cube gap satisfies $H^3\le27K^3D^2 Z^4$ by the chord upper bound. This also cuts off height with ParallelCap. At fixed $D$, a sequence with $Z\to\infty$ must therefore have all four local steps tending to infinity. [Surplus and corner cutoffs](../lean/WholeSquareWideArithmetic.lean)

## A signed integer remainder

Put $S=2U-p$, $T=2V-q$, $h=|b-c|$, and

$$
 R=3(pS^2-qT^2)+p^3-q^3=4(A-B).
$$

The ninth equation gives $mZ^2<A+B<b^3+c^3$, while $|A-B|>h\max(b,c)^2$. Hence $16m^2h^3Z^4<|R|^3$. The window $|R|\le CZ$ gives the absolute bound $16Z<C^3$ by integer distinctness. For $p=\lambda r^2$, $q=\lambda s^2$, set $J=\max(1,|rS-sT|)$ and $E=6\lambda(r+s)+|p^3-q^3|$. Factoring the quadratic contrast gives $|R|\le EJZ$. In the window $J^4\le CZ$ the bound is $16^4 Z<E^{12}C^3$, uniform for bounded coefficients. [Remainder and cutoffs](../lean/WholeSquareWideArithmeticContrast.lean)

## Remaining coverage

For fixed $C,D,K$, the cutoffs leave grids whose six gap ratios $H^3/Z^4$ all exceed $C$, whose surplus is outside its critical window, and which have $d^3>D Z^2$ or all four local steps above $K$. The contrast tests also leave superlinear $|R|$, including fixed square-ratio steps if the scaled center difference grows too quickly. A uniform height bound would require a further joint constraint on actual integer grids.

The existing five-cube control has $U=3t$, $V=4t$, $p=q=1$, and $d^3<15Z^2$. Every formal axial gap in that control has $H^3>t^2Z^4$, the surplus satisfies $F^3>t^2Z^4$, and the contrast has $|R|>80t^2$. Even a proposed local step $s$ satisfying the chord upper bound in this model must have $171s^3\ge t^2$. The five specified far roots are integral and all nine values satisfy additivity. The four northwest values still need to be cubes of integers. [Control inequalities](../lean/WholeSquareWideArithmeticControl.lean) · [Five-cube construction](../lean/WholeSquareFarArmStepsControl.lean)
