# Height from one reduced line-content ratio

Let $d_i$ and $e_j$ be the gcds of the three roots in row $i$ and column $j$ of a sorted primitive grid. Write $g_{ij}=d_i e_j c_{ij}$ and take $C$ to be the largest of the nine $c_{ij}$. For any two row indices $i<k$, take $B=d_k/\gcd(d_k,d_i)$. Then the largest root $Z$ satisfies
\[
Z\le B^4 C^7.
\]
Any increasing column pair gives the same bound with its own numerator. The reduced denominator can have any size. Each grid may use the smallest numerator among its six pairs. The theorem `root_box_of_one_ratio` puts every root in the explicit integer interval from 1 to $B^4 C^7$. [Lean](../lean/WholeSquareRelativeContentHeight.lean)

## Proof

Write $d_k=tu$ and $d_i=tv$ with $t=\gcd(d_k,d_i)$. The positive integers
\[
F_j=(u c_{kj})^3-(v c_{ij})^3
\]
satisfy $e_j^3F_j=e_l^3F_l$ by additivity of the cube values. The cube of $e_j/\gcd(e_j,e_l)$ divides $F_l$, which is strictly smaller than $(u c_{kl})^3$. This proves `perpendicular_numerator` and bounds every reduced column numerator by $uC$. Applying the inequality to the transpose bounds every reduced row numerator by $uC^2$. [Common-gap divisibility](../lean/WholeSquareNormGapLcm.lean) · [Perpendicular bound](../lean/WholeSquareRelativeContentHeight.lean)

For three positive contents $a_0,a_1,a_2$ of gcd one, the lcm of $a_2/\gcd(a_2,a_0)$ and $a_2/\gcd(a_2,a_1)$ equals $a_2$. Primitivity gives gcd one for the three column contents and for the three row contents. Hence $e_2\le(uC)^2$, $d_2\le(uC^2)^2$ and $Z=d_2 e_2 c_{22}\le u^4 C^7$. [Reconstruction](../lean/WholeSquarePhysicalScale.lean) · [Kernel audit](../evidence/WholeSquareRelativeContentHeight.kernel.log)

The result applies at every rank. An effective bound on $B^4 C^7$ across all primitive grids remains open. For a fixed quotient profile, `core_dvd_profileBudget` already supplies a bound for $C$. An upper bound for one of the six reduced numerators then gives a finite search on that profile. [Profile content](../lean/WholeSquareProfileContentInverse.lean)
