# An obstruction to local auxiliary caps

Write \(K\) for the adjacent mixed-root minor, \(D\) for the root determinant, and \(V\) for `rectangleFree`. The current global lower bound is \(2^{20}H^{24}<V^{18}\). At a split prime the remaining exponent is \(v_p(\Delta)-v_p(K)-v_p(D)\), truncated at zero. [Joint rectangle residual](../lean/WholeSquareJointRectangleResidual.lean) · [Joint valuation](../lean/WholeSquareJointValuation.lean)

For \(L=31^s\), use row offsets \((0,L,2L+1)\) and column offsets \((1,15,60)\). For \(s\ge2\) the nine integer values are positive and distinct, the six gaps have gcd one, the minimum gap is 14, and \(v_{31}(\Delta)=s\). The original nonconstant control and the distinct control

\[
\begin{pmatrix}1&17&11\\5&22&24\\4&8&6\end{pmatrix}
\]

both lift to cube roots of these same integer values in \(\mathbb Z_{31}\). Their reductions have \((K,D)=(1,5)\) and \((7,7)\). The split-prime exponent formula leaves depth \(s\) on this local data. [Values, depth and lifts](../lean/WholeSquareAuxiliaryCapLift.lean)

- For any fixed integer coefficients \(a,b\), with at least one nonzero, `fixed_pencil_obstruction` finds \(t=v_{31}(\gcd(a,b))\) and a lift at every \(s>t\) on which \(31^{t+1}\) fails to divide \(aK+bD\). With coefficients chosen after imposing \(V\mid aK+bD\), the exact image is the multiples of \(\operatorname{lcm}(V,\gcd(K,D))\). An upper bound from this lattice requires an independent bound on a nonzero evaluation. [Fixed coefficients](../lean/WholeSquareAuxiliaryCapLift.lean) · [Exact pencil image](../lean/WholeSquareAuxiliaryCap.lean)
- On the distinct lift, every difference of two roots and every minor of the nine-row evaluation matrix with columns \(1,x,x^2\) is a unit. The ordinary \(2\times2\) root-grid minors each have a unit witness among the original nonconstant lift and the established deep split lift. [Minor checks](../lean/WholeSquareAuxiliaryCapLift.lean)
- On the deep split lift the determinant of entrywise \(n\)-th powers reduces to \(2^n3^n(5^n-1)^2\) modulo 31, a unit if \(3\nmid n\). At \(n=3\) the additive value matrix has determinant zero. At \(n=6\) the determinant is \(-2\Delta\), so its size supplies only the full gap product. [Power determinant](../lean/WholeSquareAuxiliaryCap.lean) · [Deep lift](../lean/WholeSquareAuxiliaryCapLift.lean)

The local witnesses have positive ordered integer **cube values** and unit roots at 31. The value 15 in the first row precludes an integer root matrix. A cap for \(V\) on an actual grid still needs the nine roots to be simultaneous global integers, together with a nonzero expression that is small at infinity. The uniform upper bound remains open. [Integral obstruction](../lean/WholeSquareAuxiliaryCapLift.lean) · [Kernel verification](../evidence/WholeSquareAuxiliaryCap_kernel.log)
