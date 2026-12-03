# The concrete varying-gap family has no positive distinct cube grid

The family in [varying_gaps.md](varying_gaps.md) requires both \(T\) and \(T^2-T+1=W/T\) to be rational cubes. These two conditions force \(T=0\) or \(T=1\) for any finite rational \(T\). In particular they exclude every \(T>1\), independently of the cube conditions on \(U,V\) and the coefficient bound on 243a1.

## Genus-two quotient of the joint cube conditions

Put \(x^3=T^2-T+1\), the 243a1 condition. For \(T=t^3\ne0\), set \(v=x/t\) and \(y=-T\). Then

\[
v^3=T+1/T-1,\qquad y^2+(v^3+1)y=-1.
\]

This is the smooth projective genus-two curve \(C=2187\text{.a.6561.1}\). Writing \(w=2y+v^3+1\) gives \(w^2=(v^3-1)(v^3+3)\). Conversely, an affine rational point has \(y\ne0\). Write \(T=-y=A/B\) in lowest terms with \(B>0\). Then

\[ v^3=\frac{A^2-AB+B^2}{AB}. \]

The numerator is coprime to both \(A\) and \(B\), so their prime exponents are multiples of 3. Thus \(T=t^3\) in \(\mathbb Q\), and \(x=tv\) gives \(x^3=T^2-T+1\). The affine points of \(C\) and the finite nonzero solutions of the two cube conditions correspond. [LMFDB curve and rational points](https://www.lmfdb.org/Genus2Curve/Q/2187/a/6561/1)

## Complete rational point calculation

On the integral model \(y^2+(v^3+1)y=-1\), let \(I=(1:0:0)\), \(I'=(1:-1:0)\) be the points at infinity and \(P=(1:-1:1)\) the affine point. Exact 2-descent on the Jacobian \(J\) gives \(\#\mathrm{Sel}^{(2)}(J/\mathbb Q)=\#J(\mathbb Q)[2]=2\). Hence the Mordell-Weil rank is zero. Its torsion order is 6, so \(\#J(\mathbb Q)=6\). This uses the default unconditional Minkowski bounds for class groups. [Magma Jacobian arithmetic](https://magma.maths.usyd.edu.au/magma/handbook/text/1618#18736) · [Magma class group bounds](https://magma.maths.usyd.edu.au/magma/handbook/text/416#4341)

The integral model is smooth modulo 2. On the affine chart a singularity would require \(v^3=1\) from the \(y\)-derivative, hence \(y=1\), where the \(v\)-derivative \(v^2y\) is nonzero. On the infinity chart with \(u=1/v\), \(s=y/v^3\), the equation is \(s^2+(1+u^3)s+u^6=0\), with \(s\)-derivative 1 at \(u=0\). Its three points over \(\mathbb F_2\) are the distinct reductions of \(I,I',P\). The reduction of \([I-P]\) has order 6, giving injectivity of \(J(\mathbb Q)\to J(\mathbb F_2)\).

The order 6 also follows from divisor arithmetic on the reduced curve. The functions \(v-1\) and \(y\) have divisors \(2P-I-I'\) and \(3I-3I'\), respectively, with the symbols now denoting reductions. For \(D=[I-P]\), this gives \(2D=[I-I']\ne0\) and \(6D=0\). If \(3D=0\), the distinct effective degree-two divisors \(2I\) and \(I'+P\) would be linearly equivalent. They would then be fibers of the genus-two hyperelliptic map, which is impossible because the fiber at infinity is \(I+I'\).

The Abel–Jacobi map based at \(P\) commutes with reduction and is injective on curve points. Injectivity on \(J(\mathbb Q)\) therefore makes each of the three residue disks contain at most one rational point. The known points fill them. The sole affine point of \(C(\mathbb Q)\) has \(y=-1\), giving \(T=1\). The separately considered value \(T=0\) gives \(x=1\).

### Reproduction

Run `magma varying_elliptic_rank_zero.m` in a fresh Magma process, or submit the script to the public calculator endpoint from the repository root.

```sh
curl -fsS --data-urlencode 'input@varying_elliptic_rank_zero.m' https://magma.maths.usyd.edu.au/xml/calculator.xml
```

The script checks the Selmer and torsion orders, confirms rank bounds `(0, 0)`, lists the three points modulo 2, and checks that the reduced divisor has order 6. The LMFDB lists the complete three-point set and the same Jacobian group.

## The cubic projection from \(V\)

The smooth projective model of \(z^3=T^3-T+1\) is the elliptic curve \(Y_E^2=X_E^3-368\), whose minimal form is \(y_E^2+y_E=x_E^3-6\) via \(X_E=4x_E\), \(Y_E=8y_E+4\). This is Cremona 4761b1 with rank 2, trivial torsion and minimal-model generators \((2,1),(8,22)\). Its conductor differs from 243a1, so the two elliptic curves are in different rational isogeny classes. [LMFDB 4761.d1](https://www.lmfdb.org/EllipticCurve/Q/4761/d/1) · [LMFDB 243.a1](https://www.lmfdb.org/EllipticCurve/Q/243/a/1)

An explicit birational change uses \(r=1/(z-T)\) and \(w=6Tr+3+r^2\). Squaring and using the cubic yields \(w^2=r^4+12r^3+6r^2-3\), with inverse \(T=(w-3-r^2)/(6r)\) and \(z=T+1/r\). Set \(s=r-1\), so \(w^2=s^4+16s^3+48s^2+52s+16\). Then

\[
X=\frac{8(w+4)+52s}{s^2},\qquad
Y_E=\frac{(X^2-64)s-52X-512}{8},\qquad X_E=X+16.
\]

Substitution gives the short Weierstrass equation and the second formula gives the rational inverse for \(s\) wherever \(X^2-64\ne0\). The tangent at \((T,z)=(-1,1)\) meets the cubic again at \((98/19,97/19)\), so the projection alone has a point with \(T>1\). For nonzero \(T\), \(U(T)=T^3V(1/T)\), so the reciprocal substitution exchanges the two projections. In the joint problem, every point meeting the 243a1 and \(T=t^3\) conditions already has \(T=0\) or \(T=1\). At both values \(U=V=1\), so adding either projection or both preserves exactly these finite candidates.

The exclusion is unbounded within the displayed family. It depends on exact Magma arithmetic for the genus-two Jacobian and does not determine the other oriented matchings or settle the general semi-magic square of cubes problem.
