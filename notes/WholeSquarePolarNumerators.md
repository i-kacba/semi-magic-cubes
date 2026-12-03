# Polar numerators and the minimum line height

For a positive primitive triple \(x<y<z\), put
\[
D=\gcd(x^2-yz,\ y^2-xz,\ z^2-xy),\qquad V=(z^2-xy)/D,\qquad X=z.
\]
Here \(D\) is the full polar content, including the ordinary step gcd \(t\). In the slope notation of the exact gap formula it is \(D=t\,d\). For any positive physical line, divide the roots by their content to define \(X\). The polar scales by the square of that content, so \(V\) agrees with its value on the primitive line. [Polar gap formula](WholeSquarePolarGapGcd.md) · [Lean](../lean/WholeSquarePolarNumerators.lean)

## Exact reduction and height

A prime dividing \(D\) and \(x\) divides \(y^2\) and \(z^2\) by the other two polar congruences. It would therefore divide all three roots. Rotating the argument gives \(\gcd(D,xyz)=1\). The denominator cancellation in \(x-yz/x=(x^2-yz)/x\) consequently removes no factor of \(D\). Conversely, each reduced numerator divides its unnormalized polar coordinate. Thus the gcd of the three reduced numerators is exactly \(D\).

Since \(D\ge1\) and \(xy>0\), \(V<X^2\). The inverse polar bound gives \(X<3V^2\). On each full grid these hold for all six lines, so minimizing on the appropriate line gives
\[
\min V < (\min X)^2,\qquad \min X<3(\min V)^2 .
\]
An absolute bound on either minimum yields one on the other. Under the existing SmoothSexticFiniteness hypothesis, both are equivalent to finiteness of the set of positive sorted primitive grids. This equivalence still leaves the absolute bound open. [Inverse polar bound](../lean/WholeSquarePolarHeight.lean) · [Finiteness input](../lean/WholeSquareShiftFinitenessBridge.lean)

## What the sextic matching forces

Write \(h=y^3-x^3\), \(k=z^3-x^3\), \(u=xy/z\). The other two markings permute the roots. In the first marking the point has \(v=2x^3+h-u^3\) on
\[
v^2 = u^6+(4k-2h)u^3+h^2 .
\]
Each cube gap is the difference of two root-weighted polar coordinates. For instance \(y^3-x^3=y(y^2-xz)-x(x^2-yz)\). Therefore \(D\mid h,k\) on a single line. Modulo a prime of \(D\), the sextic becomes \(v^2=u^6\), and the chosen point lies at \(u=z\ne0,\ v=u^3\). In odd characteristic this point is smooth on the reduced curve. The identity holds on each of the cyclic markings.

The polynomial on the right has discriminant \(3^6 16^3 h^4 k^3(k-h)^3\). Indeed, for \(f(T)=T^6+aT^3+b\), the derivative is \(3T^2(2T^3+a)\). The product of \(f'\) over the roots gives \(3^6 b^2(4b-a^2)^3\). Changing the sign for the monic degree-six discriminant and using \(a=4k-2h,\ b=h^2\) gives the formula. Its factor \(D^{10}\) is already present from one line's gaps. The same raw gaps on parallel lines give the same raw polynomial. Lean checks the divisibility of the explicit discriminant expression and the unit-branch identity. [Sextic model](../lean/WholeSquareShiftCurve.lean) · [Lean](../lean/WholeSquarePolarNumerators.lean)

For a row polar content \(D_h\) and a column polar content \(D_v\), the integer \(d=\gcd(D_h,D_v)\) divides the difference of every cube value from the first one. This follows by adding the horizontal and vertical increments of the additive grid. A prime of \(d\) at any root would divide every root, contrary to grid primitivity. Hence \(d\) survives division by every line's content and \(d^{10}\) divides all six primitive sextic discriminants. Where cubing is injective on units modulo \(d\), the roots agree modulo \(d\), and two column subtractions yield \(d^2\mid\det(g)\). This applies to every prime-power part \(p^a\mid d\) with \(p\equiv2\pmod3\), because the unit group has order \(p^{a-1}(p-1)\) coprime to three. These factors of the polar content already occur in the ordinary step gcd of each marked primitive line. The extra content \(D/t\) divides \(m^2-mn+n^2\), which has only split prime divisors and the possible factor 3 for coprime \(m,n\). [Exact step factor](WholeSquarePolarGapGcd.md) · [Lean](../lean/WholeSquarePolarNumerators.lean)

## Split primes and the remaining estimate

Over a field of characteristic different from three with \(\omega^3=1\) and \(\omega\ne1\), the rows and columns of
\[
 \begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix}
\]
have zero polars and all nine cubes are one. Its root determinant is \(3\omega(\omega-1)\ne0\). The phase matrix with first row \((\omega,\omega,\omega)\) and remaining entries one has zero polars on all rows, with a nonzero polar on each column. Thus the split support can be absent on the opposite axis, or present on both axes with a unit root determinant.

Both matrices occur as the residues of complete local grids with distinct values and arbitrary depth \(n\ge1\) of the stated matching. For any split prime \(p\), take the additive values \(1+p^n(3i+j)\) for \(0\le i,j\le2\). Hensel lifts each value to a cube root congruent to \(1\bmod p^n\), since the derivative at 1 is 3. Multiplying each root by the corresponding lifted cube-root-of-unity phase gives the claim. In the first matrix all six polar contents are divisible by \(p^n\) and the determinant is a unit. In the second, the three row contents are divisible by \(p^n\) and the column contents are units. The lifting theorem uses the same positive additive integer values for both arrays. It preserves all vanishing polar coordinates to the specified depth by the uniqueness of the lifts of cube roots of unity with a given residue. [Uniform lifting](../lean/WholeSquarePolarNumeratorLift.lean) · [Kernel](../evidence/WholeSquarePolarNumeratorLift.kernel.log)

A gain using the extra split content needs a further constraint on actual rational or integral grids. To bound the minimum polar coordinate, for some absolute \(M>0\), one would need a line with \(D\ge (z^2-xy)/M\) in every grid. The sextic discriminant conditions already follow from the gaps, and the full local cube equations leave the split determinant and opposite-line support flexible. [Lean](../lean/WholeSquarePolarNumerators.lean)

Lean 4.33.1 in the original environment checked the exact contents, height comparison, discriminant divisibilities, branch reduction and phase matrices. The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. [Pinned kernel log](../evidence/WholeSquarePolarNumerators.kernel.log)

## Physical scale and the full denominator cofactor

Let \(c_r\) and \(e_j\) be the actual root contents of row \(r\) and column \(j\). Their coprimality in a primitive grid gives \(e_j\mid g_{rj}/c_r\) with all its prime powers. The primitive row polar content \(D_h\) is coprime to this root, so \(\gcd(D_h,e_j)=1\) for **every** column \(j\). The transpose gives \(\gcd(D_v,c_i)=1\) for every row \(i\). Substituting the exact gcd of the three projection lcms for the actual scale gives the same conclusion. In particular
\[
 \gcd(c_r^3D_h,e_j^3D_v)=\gcd(D_h,D_v).
\]
The shared part of the cubed-scale numerator budgets is exactly the shared numerator content. [Scale and numerator compatibility](../lean/WholeSquarePolarNumeratorScale.lean)

For positive certified projection gcd covers \(B,F\), let \(B'\) denote the part of \(B\) supported away from \(D_v\), and let \(F'\) denote the part of \(F\) supported away from \(D_h\). The actual scale product divides \(R=\operatorname{lcm}(B',F')\). At each prime the exponent of \(R\) is the maximum of the two retained exponents. If the prime divides both polar contents, its exponent is zero. If it divides only one, its entire depth is removed from the perpendicular cover and the other cover can retain it. With \(K_h,K_v\) the outer primitive cube gaps, the resulting bound is
\[
                  Z^4<K_hK_vR^3 .
\]
Thus replacing \(Q=\operatorname{lcm}(B,F)\) by \(R\) improves the right-hand side by the exact factor \((Q/R)^3\). The trimming applies after taking the gcd of covers. An individual projection denominator can still contain a prime excluded from the final scale. For exact projection scales the removal is empty. A uniform height estimate from this bound needs a choice of lines and covers satisfying \(K_hK_vR^3\le C Z^3\) for an absolute \(C\). [Trimmed crossed height and exponent formula](../lean/WholeSquarePolarNumeratorScale.lean) · [Kernel](../evidence/WholeSquarePolarNumeratorScale.kernel.log)

The two supports can overlap on the same axis. In the split local construction let the first row have values \(p^{3s}+p^{3s+n+1}j\), with the other two rows having \(1+p^{3s+n+1}(3i+j)\), for \(s>0\). The nine values are additive and distinct. In the first row the root scale has depth exactly \(s\) and the primitive phases \((1,\omega,\omega^2)\) give polar depth at least \(n+1\). Their first ordinary difference is a unit, so this depth belongs to the extra polar content. All columns have scale a unit. The local ninth cubic holds at every prescribed depth. [Same-axis overlap](../lean/WholeSquarePolarNumeratorLift.lean)

Even using the true scales in the two-gap expression, the fixed-corner eight-cube perimeter gives \(K_hK_v(c_re_j)^3=999\cdot728D_0^6\) for the two outer axes and \(Z=12D_0\). These are the raw spans between \((9D_0,12D_0)\) and \((10D_0,12D_0)\). The ratio to \(Z^3\) is unbounded on the existing family. The centre equation \(g_{11}^3=g_{10}^3+g_{01}^3-g_{00}^3\) with an **integer** root is the additional condition for a bound using these budgets. [Fixed-corner family and its scope](WholeSquarePolarGapGcd.md)
