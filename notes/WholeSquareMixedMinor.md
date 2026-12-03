# The minor of the four adjacent mixed differences

Let \(g\) be a positive, strictly sorted \(3\times3\) grid with additive cubes. For \(i,j\in\{0,1\}\) set
\[
m_{ij}=g_{i,j+1}+g_{i+1,j}-g_{ij}-g_{i+1,j+1},\qquad
M=m_{00}m_{11}-m_{01}m_{10}.
\]
Write \(a=g_{00}\), \(Z=g_{22}\), and let \(\Delta\) be the product of the three positive differences between row cube coordinates and the three between column cube coordinates. Then
\[
  \boxed{M>0,\qquad 243\,a^{16}M < 5\Delta < 243\,Z^{16}M.}
\]
The real statement holds for every grid satisfying the project's `SortedRootGrid` predicate. Casting proves the same strict inequalities for integer grids, with no primitivity assumption. In Lean, `mixed_product_lt` gives the requested product comparison, and `magnitude_int` uses the project's existing `SixGaps.gapProduct`. [Theorems](../lean/WholeSquareMixedMinor.lean) · [Grid predicate](../lean/ResearchClaims.lean) · [Integer gap product](../lean/SixGapProduct.lean)

## Where the constant comes from

Write \(g_{ij}=f(A_i+B_j)\), where \(f(s)=s^{1/3}\), \(A_i=g_{i0}^3\), and \(B_j=g_{0j}^3-a^3\). For any increasing triple \(A\), put \(\delta(A)=(A_1-A_0)(A_2-A_1)(A_2-A_0)\), so \(\Delta=\delta(A)\delta(B)\). The kernel proves that one number \(z\) with \(a^6<z<Z^6\) gives the exact formula
\[
                       M=\frac5{243}\,\Delta\,z^{-8/3}.
\]
It follows at once that \(M>0\). Since the exponent is negative, substituting the endpoints of the interval gives the two strict magnitude bounds. [Exact intermediate-value theorem](../lean/WholeSquareMixedMinor.lean) · [Cube-root derivatives](../lean/RootDeterminantUpper.lean)

To obtain a common evaluation point for both entries of a row, apply the scalar mean value theorem to the determinant with its other row fixed. Repeat with the first derivative row fixed. The same proof allows one to subtract a comparison term \(K(y-x)\) from the determinant of derivatives. Over consecutive intervals \((u,v),(v,w)\), the corresponding correction to the determinant of increments is exactly \(K(v-u)(w-v)(w-u)/2\), as follows by taking the primitives of \(1\) and \(t\).

Apply this identity along the two axes and choose \(K=4M/\Delta\). The two factors of \(1/2\) cancel the discrete minor. What remains at some \(A_0<x<A_1<X<A_2\) and \(B_0<y<B_1<Y<B_2\) is
\[
 f''(x+y)f''(X+Y)-f''(x+Y)f''(X+y)=K(X-x)(Y-y).
\]
Here \(f''(s)=-(2/9)s^{-5/3}\). Put \(S=(x+y)(X+Y)\) and \(T=(x+Y)(X+y)\). Their difference is \(T-S=(X-x)(Y-y)>0\). One final scalar mean value theorem on \(s^{-5/3}\) gives
\[
 \frac4{81}\frac{S^{-5/3}-T^{-5/3}}{T-S}
   =\frac{20}{243}z^{-8/3}
 \quad\text{for some }a^6<S<z<T<Z^6 .
\]
This determines \(K\) and hence \(M\).

The endpoint coefficient is sharp for real grids. For example take \(g_{ij}=(1+\varepsilon(3i+j))^{1/3}\) with \(\varepsilon>0\). These nine roots are distinct, and as \(\varepsilon\) decreases to zero the two endpoint estimates squeeze \(M/\Delta\) to \(5/243\). The example is a direct consequence of the checked estimates. An absolute height bound for primitive integer grids still requires arithmetic input.

The eight printed axiom declarations use exactly `propext`, `Classical.choice`, and `Quot.sound`. [verification machine kernel log](../evidence/WholeSquareMixedMinor_kernel.log)
