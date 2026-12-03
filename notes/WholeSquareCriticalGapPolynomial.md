# A polynomial bound for the critical axial gap ratio

Let \(Z\) be the largest root of the sorted additive array of nine distinct positive integer cubes. Let \(H\) be any one of its six positive axial cube differences. Sorting and rearranging the entries gives the exact equivalence with the semi-magic square problem. The estimates below apply at every scale. [Sorted-grid equivalence](../lean/SortedRootGrid.lean) · [Normalization to primitive grids](../lean/PrimitiveRootGrid.lean)

Put \(A=175000000000000(301\cdot540^6)^{71}\) and \(B=2^{355}A\). For any integer \(C\ge1\),
\[
 H^3\le C Z^4 \quad\Longrightarrow\quad Z\le A C^{355}.
\]
To see why the height grows polynomially in \(C\), first consider the gap across the first two columns. Write \(a\) for the corresponding bottom-row step in roots, \(k\) for the full vertical step at the right edge, and \(b\le k\) for its bottom step. The ninth cube gives \(a^3k^2<C\). With \(m=540a^2b\) and \(l=100m^6\), the incident-step bound gives either \(Z\le\max(l^2,m^{21})\) or an upper bound \(T=3al\) on all three steps across the first two columns. Since \(a^{12}b^6\le(a^3k^2)^4\), we have \(l\le100\cdot540^6 C^4\) and \(3al+k\le301\cdot540^6 C^5\). [Ninth-cube inequality](../lean/WholeSquareWideArithmetic.lean) · [Incident-step bound](../lean/WholeSquareFarArmStepsLeading.lean)

When the leading Heron discriminant vanishes, the two distinct positive root steps \(u>v\) in the top two rows satisfy \(uv=t^2\) in integers. For their positive starting roots \(x,y\), put \(U=u(2x+u)\) and \(V=t(2y+v)\). Their common cube difference gives \(3(V-U)(V+U)=u(u^3-v^3)>0\). The integer \(V-U\ge1\) bounds \(H\le u^7\), whence \(Z^4<u^{21}\). For a nonzero discriminant the estimate is \(Z\le175000000000000(T+k)^{71}\). Combining the two branches with the incident-step alternative gives the displayed polynomial. Transposition covers the vertical first gap. For a gap ending at the largest index on its axis, integer cube spacing gives \(Z^2<C\) directly under the critical-ratio assumption. [Vanishing discriminant](../lean/WholeSquareCriticalHeronZero.lean) · [Nonvanishing discriminant](WholeSquareCriticalHeronNonzero.md) · [Combined bound](../lean/WholeSquareCriticalGapPolynomial.lean)

Since \(H^3>Z^4\), choose \(C=\lfloor H^3/Z^4\rfloor+1\). Then \(C Z^4\le2H^3\), so the bound gives
\[
  Z^{1421}\le B H^{1065}.
\]
Thus the necessary exponent for **each** gap is \(1421/1065=4/3+1/1065\), with explicit constant \(B^{-1/1065}\) in the lower bound for \(H\). For example, just one gap satisfying \(H^{2130}\le K Z^{2841}\) would give the explicit integer box \(Z\le B^2K\). The upper exponent in this example is \(2841/2130=4/3+1/2130\). A uniform upper estimate of this strength for the smallest gap on all primitive grids remains open. [Power inequality and explicit cutoff](../lean/WholeSquareCriticalGapPolynomial.lean)
