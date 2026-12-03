# The height of the joint sextic score

Let \(g=(a,b,e;\ c,d,f;\ h,i,Z)\) be a positive, strictly ordered integral root grid with additive cubes. For the sextic scores assume \(g\) is primitive. Write \(P=HV\), where \(H=Z^3-h^3\) and \(V=Z^3-e^3\) are the raw outer cube gaps. Let \(C=C_\Pi\) be the product of the six line contents, \(G=G_T\) the gcd of the six transversal products, and \(F=K_\Pi^6S_\Pi^3,\ N=A_*R\) the quantities in full_norm_average.

## Exact comparison

Every raw line gap is \(H\) or \(V\), so \(K_\Pi C^3=P^3\). For each line \(\ell\), put \(D_\ell=\gcd(d_\ell^3,\mathrm{slopeDet}_\ell)^3\gcd(d_\ell^3,\mathrm{valueDet}_\ell)\) and \(D=\prod_\ell D_\ell\). The score formula gives \(S_\Pi D=K_\Pi^9C^{12}\). The joint estimate on both axes can therefore use the exact equality
\[
F C^{63}D^3=P^{99},\qquad 1\le D\le C^{12}.
\]
In particular \(P^{99}\le FC^{99}\), even when both signed-minor gcds recover every power of the line contents.

The determinant is positive and is an integer multiple of \(G\). Its sixth power is strictly smaller than the raw six-gap product \(\Delta\). On each axis the three gaps have the form \(x,x+y,y\), with \(4xy(x+y)\le(x+y)^3\). Consequently
\[
G^6<\Delta\le P^3/16,\qquad C\mid G,\qquad C^2\le G^2<P.
\]
The center rectangle gives \(Z\le5(Z-f)(Z-i)\). Both cube chords from the far corner are larger than the corresponding root gap multiplied by \(Z^2\), whence \(Z^5<5P\).

Since the overlap product divides \(C\), we have \(A_*\le C^2\). The weighted minor bound and \(J_B\ge1\) give \(4R<3Z^2\), so \(0<N\le C^2Z^2\). Combining these estimates yields
\[
P^{198}N^{12}C^8\le F^2 C^{230}Z^{24}
 <F^2P^{115}Z^{24},
\qquad
Z^{391}N^{12}C^8<5^{83}F^2.
\]

Therefore a cap \(F\le M N^6 C^4 Z^{83}\) already implies \(Z^{225}<5^{83}M^2\). The same obstruction applies to an unbounded height sequence when \(C^4\) on the denominator of the normalized score is replaced by \(G^4\), since \(G^2<P\) gives \(C^{222}G^8<P^{115}\). The original degree-84 scalar inequality follows for all choices of the two Runge data functions from the floor and the numerical inequality \(4096^2 5^{83}<3^{132}2^{223}\). The obstruction concerns that scalar inequality. It leaves open arguments using additional information about the Runge data.

The same degree comparison applies to a replacement norm that supplies \(J_0^3 C^2\ll Z^r\) with \(r\ge0\). Cubing the degree-32 average and squaring that new height estimate gives exponent \(96-2r\) in the left-hand height factor with the same normalized score. Even \(r=0\) stays below the lower floor \(391/2\).

## Remaining geometric interval

Set \(L=\min(b,c)\), \(U=\min(f,i)\), \(V_1=\max(f,i)\) and \(n=n_1k\), the first reduced numerator times the projective identity score. The full grid gives
\[
 a<L<d<U<Z,\quad
 V_1^3=Z^3+d^3-U^3,\quad
 U^2+a^3<L^3,\quad
 Z^2<4(d^3-a^3).
\]
The third inequality uses the two positive integral steps \(f-e,i-h\). The fourth uses the step on the larger arm and \(V_1>Z/2\). The ninth field and the positive step \(Z-V_1\) give \(U^3>d^3+Z^2\). Two steps on the far axis also give \(U^3>2Z^2\). The mixed physical bound gives
\[
 ZU^2V_1^2<n d^3 L^4,\qquad Z^3 U^2<4n d^3 L^4.
\]
In particular, for fixed \(a,L,d,Z,n\) the necessary interval for \(U\) is
\[
 \max\{(2Z^2)^{1/3},(d^3+Z^2)^{1/3}\}<U<
 \min\left\{ Z,\sqrt{L^3-a^3},\sqrt{\frac{4n d^3L^4}{Z^3}}\right\},
\]
with the additional stronger inequality containing \(V_1^2=(Z^3+d^3-U^3)^{2/3}\).

Put \(X=b^3-a^3\), \(Y=c^3-a^3\), and \(B=(Z^3-U^3)(U^3-d^3)\). The six-gap product is exactly \(\Delta=XYBP\), where the two factors in \(B\) are the two gaps incident to the largest cube. The remaining range for \(P\) satisfies
\[
 \max\{Z^5/5,G^6/(XYB)\}<P,\qquad
 P\le (Z^3-a^3)^2/4,\qquad
 P<Z^3(U^3-L^3).
\]
The upper endpoints use \(H+V=Z^3-a^3\) and \(H=f^3-c^3,\ V=i^3-b^3\). These intervals are necessary conditions. Existence of an integral completion in them is open.

Eliminating \(P\) gives a second constraint on \(U\) alone. Define
\[
\mathcal D=(Z^3-d^3)^2-\frac{16G^6}{XY(Z^3-a^3)^2}.
\]
Then \(\mathcal D>0\) and
\[
\frac{Z^3+d^3-\sqrt{\mathcal D}}2<U^3\le\frac{Z^3+d^3}2.
\]
The lower endpoint follows by completing the square in \(4B\) and the upper endpoint follows from \(U\le V_1\).

On the slice \(U\ge Z/2\), \(n\le N_0\) gives \(d>(Z^5/(16N_0))^{1/7}\). In particular \(d^3\le I Z^2\) in that slice forces \(Z<16^3N_0^3I^7\). The center at the \(Z^{2/3}\) scale is excluded from unbounded profiles in this slice when the projective weight stays bounded.

[Lean declarations](../lean/WholeSquareSexticHeightFloor.lean) · [Kernel output](../evidence/WholeSquareSexticHeightFloor.kernel.log)
