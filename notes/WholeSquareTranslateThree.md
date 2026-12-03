# Three-row subresultant cancellation

For row \(i\), let \(A_i,B_i\) be the coefficients of the derivative remainder \(B_i-2A_iX\) from the root cubic. Put \(P_i=A_i^3\) and \(F_{ij}=B_i^3-8P_i g_{ij}^3\). The previous degree-fifteen certificate for rows \(i,k\) is
\[
 C_{ik}=P_iF_{k0}-P_kF_{i0}.
\]
It retains the square depth of every matched ordinary step gcd. The translated identity \(L_{02}=L_{01}+L_{12}\) is reflected by the syzygy \(P_0C_{12}-P_1C_{02}+P_2C_{01}=0\). There is a second syzygy with \(F_{i0}\) in place of \(P_i\). Both follow just from the two-row minors. [Certificates and syzygies](../lean/WholeSquareTranslateThree.lean)

Evaluating at the three actual vertical lines uses the exact cubes of all nine roots. Each \(F_{ij}\) factors into the two incident ordinary steps, the signed centered root sum of that row at \(j\), and a quadratic norm. Additivity gives
\[
 F_{ij}=F_{i0}-8P_i(g_{0j}^3-g_{00}^3),\qquad
 F_{ij}F_{kl}-F_{il}F_{kj}=8(g_{0l}^3-g_{0j}^3)C_{ik}.
\]
Thus the full determinant of the evaluations is zero. The gcd of their nine two-by-two minors is exactly eight times the gcd of the three transverse gaps times the gcd of the three certificates. This specifies the contribution of the vertical evaluations at every depth, including overlapping primes. [Root factorization and minors](../lean/WholeSquareTranslateThree.lean) · [Common content](../lean/WholeSquareTranslateThreeContent.lean)

For the cube-value resultants, write \(U=L_{01}\), \(V=L_{12}\), and \(\gamma=\gcd(U,V)\). Let \(W(L)\) denote the off-diagonal factor after removing \(L^3\). For any horizontal gaps \(H_1,H_2\) from the first column,
\[
 \gcd(\gamma^2,W(U),W(V),W(U+V))
 =\gcd(\gamma^2,(H_1H_2(H_2-H_1))^2).
\]
This comparison reduces the common cancellation at the square depth of the translations to the already known cube-value discriminant. [Three-resultant overlap](../lean/WholeSquareTranslateThreeContent.lean)

At a shared root, the transposed derivative remainder supplies \(A'_j,B'_j\). The weighted difference of the two cubic evaluations cancels that root and becomes \((A_i B'_j)^3-(A'_j B_i)^3\). The remaining linear factor \(A_i B'_j-A'_j B_i\) has degree five in the roots. [Crossed cubic factorization](../lean/WholeSquareTranslateThreeContent.lean)

The existing full nine-root lift at \(31\) has a single axial gap of depth \(s\) for any \(s>0\). Its nine roots are distinct modulo \(31\) and the root determinant and the mixed minor are units. All six pair certificates and all nine degree-five crossed factors are units on this same lift. The leading weights are units as well, so reducing them does not give a new \(31\)-power. This checks one existing lift at arbitrary depth. It blocks a local divisibility argument that asks these certificates to carry the remaining gap power. The lift is p-adic and its prescribed values have no integer lift. A proof of an upper height or smallest-gap bound on the actual integral grids requires another input. [Unit check and arbitrary depth](../lean/WholeSquareTranslateThreeLocalGate.lean) · [Existing lift and its scope](../lean/WholeSquareAuxiliaryCapLift.lean)
