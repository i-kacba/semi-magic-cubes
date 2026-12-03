# One fixed projective shape survives every finite local cube test

For the normalized shape criterion of the entire additive cube grid, set
\[
k=1-(1/9)^3,\qquad v=1-(1/10)^3,\qquad
w=1-(14329251/384234031)^3.
\]
These numbers satisfy \(0<k<1\) and \(0<v<w<1\). The rational cube roots of \(1-v,1-w,1-kv,1-kw\) are respectively \(1/10,14329251/384234031,2/15,389010439/3458106279\). The extra boundary cube at scale one is \(1-k=(1/9)^3\). All five identities are exact rational certificates. [Sample and roots](../lean/WholeSquareProductShapeLocalSample.lean)

## Quantifiers and consequence

For **every finite set** \(S\) of primes there is **one rational** \(h=h_S\) with \(1<h<\min(1/v,1/w)\) such that, for every \(p\in S\), each of
\[
1-1/h,\quad 1-k/h,\quad 1-hv,\quad 1-hw
\]
has a nonzero cube root in \(\mathbb Q_p\). The shape is fixed before choosing \(S\), and the scale is fixed before choosing any of its primes. The theorem includes the empty set, the prime 3, and primes dividing the rational shape numerators or denominators. [Simultaneous scale and singleton corollary](../lean/WholeSquareProductShapeLocalSample.lean)

The nine reconstructed cube **values** also form one positive, pairwise distinct rational additive grid shared by all selected primes. Every one of these nine rational values has a nonzero cube root in every selected completion. Thus even a finite local test requiring distinctness of the entire grid in each completion admits this shape. [Full local grids](../lean/WholeSquareProductShapeLocalGrid.lean)

This falsifies the proposed uniform strategy of finding, for every ordered interior shape, a prime or finite set of primes that excludes all its admissible rational scales. It still leaves open whether this sample has an admissible rational scale with all four **rational** boundary roots. Such a scale would give an official solution by the earlier exact reconstruction theorem. The present construction allows the scale to vary with \(S\). [Exact global lift criterion](../lean/WholeSquareProductShapeGrid.lean)

## Why the same rational scale works

The perturbation works for any ordered rational triple for which \(1-k=x^3,1-v=y^3,1-w=z^3\) with rational roots. The inequalities imply all three roots are positive. Choose a positive integer \(a\) such that \(a=xj=y\ell=zn\) for integers \(j,\ell,n\). The proof takes the product of the three reduced numerators. Set
\[
m=27\prod_{p\in S}p,\qquad q=100a+n,\qquad
D=1+qm,\qquad t=am/D,\qquad h=1/(1-t^3).
\]
For the displayed sample one may take \(a=14329251\), \(j=9a\), \(\ell=10a\), and \(n=384234031\). This gives an explicit \(h_S\) from the product of the selected primes. The inequalities \(0<t<1/100\) and \(t<z\) place \(h\) in the required real interval. [Finite-set construction](../lean/WholeSquareProductShapeLocalFinite.lean)

For any integer \(e\), the integer \(D^3+e m^3\) is \(1\pmod m\). At \(p\ne3\) Hensel lifting from 1 modulo \(p\) gives a cube root. At \(p=3\) the congruence modulo 27 supplies the stronger derivative bound. For \(a=cj'\), the two expressions \(c^3-t^3\) and \(c^3+(1-c^3)t^3\) are therefore local cubes, since they are \((c/D)^3\) times \(D^3+e m^3\) with \(e=-j'^3\) and \(e=j'^3-a^3\), respectively. Apply the first identity to \(c=1,y,z\) and the second to \(c=x\). The four boundary values become
\[
t^3,\quad x^3+(1-x^3)t^3,\quad (y^3-t^3)/(1-t^3),\quad
(z^3-t^3)/(1-t^3).
\]
They are positive rational numbers, so their local roots are nonzero. [Local perturbation and Hensel step](../lean/WholeSquareProductShapeLocal.lean) · [Pinned kernel log](../evidence/WholeSquareProductShapeLocal_kernel_all.log)
