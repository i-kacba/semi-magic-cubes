# Two spectral parameters on every primitive grid

Sort the additive table of nine cube values along both axes. With the notation of `WholeSquareCyclicGrowth`, its six transversal root products are the even scores $a,b,c$ and odd scores $x,y,z$. The strict physical inequalities give $0<a<x,y<b,c<z$ and permit either $x=y$ or $b=c$. Let $\Delta$ be the product of the three positive row gaps and three positive column gaps in cube values. Set

\[
 d_x=z^3-x^3,\qquad d_y=z^3-y^3,\qquad
 R_x=-4\Delta/d_x^2,\qquad R_y=-4\Delta/d_y^2 .
\]

Both parameters belong to $(-1,0)$, including on both tie loci. In particular neither chart can specialize to a singular member at $0$ or $-1$. These conclusions use only the physical grid identities and ordering. [Score inequalities](../lean/WholeSquareCyclicGrowth.lean) · [Physical charts in Lean](../lean/WholeSquareSpectralDenominator.lean)

## Reducing to one bounded denominator

For $s=b,c$, evaluation of the parity cubics gives

\[
 s^3\Delta=(s^3-x^3)(s^3-y^3)(z^3-s^3).
\]

For the chart $R_y$, put $t=x/s$ and $v=(2s^3-y^3-z^3)/(z^3-y^3)$. The preceding equation becomes $(1-t^3)(v^2-1)=R_y$. Here $0<t<1$. The right side is strictly negative, and the left side is at least $t^3-1>-1$. Interchanging $x,y$ gives the second chart. Each chart thus supplies two distinct physical rectangles with abscissae on $Y^2=(1-t^3)(1+R-t^3)$. Their omitted indices are $(1,0),(0,1)$ for $R_y$, and $(2,1),(1,2)$ for $R_x$. The rectangles remain distinct when their abscissae agree. [Branch equation](../lean/WholeSquareSpectralNorm.lean) · [Transfer to the actual rectangles](../lean/WholeSquareSpectralDenominator.lean)

For a specified $B$, enumerate the exact parameters as $-u/v$ for $1\le u<v\le B$, allowing repeated presentations. Every grid with $\min(\operatorname{den} R_x,\operatorname{den} R_y)\le B$ contributes to this menu. Faltings gives finiteness of the rational abscissae on each smooth genus-two curve. The existing two-rectangle theorem then gives finiteness of the primitive grids. Its fixed rectangle and shift finiteness inputs and the genus-two input are explicit arguments of `finite_small_denominator`. This yields an effective menu of parameters and qualitative finiteness of the grids above it. A height bound for those grids is still open. [Spectral finiteness inputs](WholeSquareSpectralNorm.md) · [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean)

For a nonzero integer difference $d$, the reduced denominator is $d^2/\gcd(d^2,4\Delta)$. Scaling the six transversal roots by $s\ne0$ multiplies $d$ by $s^3$ and $\Delta$ by $s^6$, preserving the parameter. Hence the same test works on the primitive transversal profile. One fixed positive integer $M$ clears a given parameter exactly when $d^2\mid4M\Delta$. The remaining global question is whether such an $M$ can be chosen so that every physical primitive grid satisfies the divisibility for at least one of $d_x,d_y$. Under the three stated finiteness inputs, this is equivalent to finiteness of all primitive grids. A finite set of grids already has bounded denominators and one may take the factorial of a common bound. [Clearing and equivalence in Lean](../lean/WholeSquareSpectralDenominator.lean) · [Kernel](../evidence/WholeSquareSpectralDenominator.kernel.log)

## Relations between the six differences

For a triple of cubed scores set $V(A,B,C)=(A-B)^2+(A-C)^2+(B-C)^2$. The common sum of the two triples and their difference of second symmetric functions give

\[
 V(x^3,y^3,z^3)-V(a^3,b^3,c^3)=6\Delta .
\]

This real identity holds for every candidate. A separate construction has positive distinct integral values with cube roots at every prime in any prescribed finite set, while all six reduced denominators grow together. In its fixed-gap variant exactly one entry is an integral cube. A second construction with varying gaps imposes two integral cubes. A bound for the full physical grids must use information beyond these local conditions. [Physical variance identity](../lean/WholeSquareSpectralDenominator.lean) · [Local constructions](WholeSquareSpectralLocal.md)

