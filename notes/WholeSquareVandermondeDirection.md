# One direction and the ratio of the two Vandermonde products

Fix three distinct rational numbers \(\beta_0,\beta_1,\beta_2\) in order, and a rational number \(r\). Consider primitive grids for which the cubes of the three transversal root products on one parity are \(m+h\beta_i\), with \(h\ne0\). Write \(V(z)=(z_0-z_1)(z_0-z_2)(z_1-z_2)\). Require the Vandermonde product of the opposite parity to be \(r\) times that of the chosen parity, with the index order used in `roots`. There are finitely many such grids. The same holds for any finite list of pairs \((\beta,r)\), even if the parity varies between grids. The statement includes a tie on the opposite parity. A menu covering every primitive grid and an effective bound on grid height remain open.

## Normalization

Put \(S=\sum\beta_i\), \(f(X)=\prod_j(X-\beta_j)\), and write the opposite three cubed products as \(m+ht_i\). The grid identities give \(\sum t_i=S\) and \(f(t_i)=Jw_i^3\) for the same nonzero \(J=\pm\Delta\) and nonzero rational \(w_i\). Thus every \(f(t_i)/f(t_j)\) is a rational cube. Also \(V(t)=c=rV(\beta)\), since both Vandermonde products acquire the same factor \(h^3\). Only the ratios of the \(f(t_i)\) enter the curves below. [Physical marks and normalized profiles](../lean/WholeSquareSpectralOneDirection.lean)

## A nonzero level

With \(a=t_0-t_1\) and \(b=t_1-t_2\), the trace reconstructs the \(t_i\) uniquely. The level is the smooth plane cubic \(ab(a+b)=cz^3\) in homogeneous coordinates. On the affine chart its gradient cannot vanish by Euler's identity. At \(z=0\) the three directions \(a=0,b=0,a+b=0\) are distinct simple intersections. The numerators of the three \(t_i\) there are proportional to \(2a+b,-a+b,-a-2b\). Each is nonzero at each of the three points. Consequently each \(t_i\) has a simple pole there and \(f(t_0)/f(t_1)\) has order zero.

Take the degree-three cover \(y^3=f(t_0)/f(t_1)\). Each line \(t_i=\beta_j\), \(i\in\{0,1\}\), meets the cubic in three distinct finite geometric points. In the complementary difference coordinate \(s\), cyclic order gives the slice equation
\[
s^3-(3\beta_j-S)^2s+4c=0.
\]
Reversing the complementary difference reverses the sign of \(c\) in this equation. A repeated root would force \((3\beta_j-S)^6=108c^2\), making \(3\) the square of a rational number. Within each set of three lines the intersections are disjoint.

A common numerator and denominator zero fixes \(t_0,t_1\) to distinct entries of \(\beta\), since \(c\ne0\). The trace then fixes the third, so common zeros are permutations of \(\beta\). The three even permutations lie on level \(V(\beta)\) and the three odd ones on level \(-V(\beta)\). At a common zero the two simple orders cancel. For \(r\notin\{0,1,-1\}\) there are eighteen branch points of order three. For \(r=\pm1\) there are twelve. In either case a private simple zero gives geometric connectedness. Riemann–Hurwitz over the base of genus one gives genus nineteen or thirteen respectively. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

## The zero level

The locus \(V(t)=0\) is the union of three lines. On each, let \(u\) be the repeated coordinate. The third is \(S-2u\), so use the cover \(y^3=f(u)/f(S-2u)\) of the \(u\)-line. Each polynomial has three distinct simple zeros. An overlap requires \(S-2\beta_i=\beta_j\). With \(i\ne j\) the remaining entry would equal \(\beta_i\). Hence overlap is possible only for the unique entry equal to \(S/3\), if present. The rational function has order zero at infinity. Its four or six private simple zeros and poles imply geometric connectedness and give genus two or four by Riemann–Hurwitz.

## Transfer back to the grids

Every qualifying rational triple yields a rational point on the relevant cover. On each zero-level component the repeated coordinate determines the triple. On nonzero levels the cover projects to the trace plane cubic. Faltings therefore gives finitely many triples for each rational pair \((\beta,r)\). Finitely many triples and chosen directions give finitely many values of the first spectral parameter by simultaneous affine invariance. Its reduced denominator is then bounded. The existing spectral, rectangle and shift finiteness results give finitely many primitive grids. This is a qualitative application of Faltings and supplies no enumerated interval. [Faltings](https://doi.org/10.1007/BF01388432) · [Grid transfer](../lean/WholeSquareSpectralDenominator.lean)

## Formal scope

`affine_smooth`, `at_infinity`, `slice_equation` and `slice_simple` verify the gradient and affine section calculations over characteristic zero, including geometric roots above rational parameters. `common_zeros` verifies the common-zero classification and its parity. `tie_overlap` verifies the repeated-coordinate overlap restriction. `ramified_genera` verifies the four numerical Riemann–Hurwitz identities. `to_locus` passes from physical marks to the common cube ratios. `finite_from_ratio` transfers finite normalized loci to grid finiteness under explicit spectral, rectangle and shift hypotheses. Geometric connectedness, local divisor orders, applying Riemann–Hurwitz and Faltings, and the general finiteness inputs use the written proofs. [Lean](../lean/WholeSquareVandermondeDirection.lean) · [Kernel output](../evidence/WholeSquareVandermondeDirection.kernel.log)

