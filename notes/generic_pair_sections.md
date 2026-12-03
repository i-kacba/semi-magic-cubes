# The only translations of three generic cube pairs

Fix \(d\in\mathbb Q^\times\) and let \(E_d\) be the smooth projective cubic \(X^3-Y^3=dW^3\), with origin \(O=[1:1:0]\). Write \((x_i,y_i)\) for the affine coordinates of the three generic points on \(E_d^3\).

**Theorem.** Over \(K=\mathbb Q(E_d^3)\), the complete list of solutions of
\[
z_i^3=y_i^3+t\qquad (i=1,2,3)
\]
is \(t=0,\ z_i=y_i\) and \(t=d,\ z_i=x_i\). Over \(\overline{\mathbb Q}(E_d^3)\) each \(z_i\) may additionally be multiplied by an independent cube root of unity. Thus even allowing algebraic constants, a rational formula in the three independent pairs can only repeat a column of the additive grid. [Grid formulation](README.md)

## The first two rows force independence of the third point

Work over \(k=\overline{\mathbb Q}\). Set \(F=k(E_d^2)\) and \(a=y_1^3-y_2^3\). The valuation of \(a/d\) along the diagonal of \(E_d^2\) is \(1\). Indeed, \(y\) is an étale coordinate at a general point of \(E_d\) since \(3x^2\ne0\). Hence \(y_1-y_2\) cuts the diagonal simply there, and \(y_1^2+y_1y_2+y_2^2\) restricts to \(3y^2\ne0\). In particular \(a/d\) is not a cube in \(F\).

We claim that \(E_a(F(E_d))=E_a(F)\). A point on the left gives a rational map \(f:E_d\dashrightarrow E_a\) over \(F\). The map extends to a morphism of the smooth projective curves. Subtract \(f(O)\) in the target group to obtain a homomorphism \(h:E_d\to E_a\). [Milne, *Abelian Varieties*, I, Corollary 1.2 and Theorem 3.2](https://www.jmilne.org/math/CourseNotes/AV.pdf)

The extension \(L=F(s)\) with \(s^3=a/d\) is cyclic of degree three. Let \(\sigma(s)=\zeta s\) for a primitive cube root of unity \(\zeta\). Over \(L\) the map
\[
\iota_s:E_a\longrightarrow E_d,\qquad [U:V:W]\longmapsto[U:V:sW]
\]
is an isomorphism preserving the origin. Put \(g=\iota_s\circ h\), an endomorphism of the constant elliptic curve \(E_d\) over \(L\). Then
\[
\sigma(g)=\delta\circ g,\qquad \delta[X:Y:W]=[X:Y:\zeta W].
\]
On the other hand \(\sigma(g)=g\). For every \(n\), the points of \(E_d[n]\) are defined over \(k\), and \(g\) takes each of them to another point of \(E_d[n]\). Thus \(g\) and its conjugate agree on all torsion points. These form an infinite, hence Zariski-dense, subset of the curve in characteristic zero. It follows that the image of \(g\) lies in the fixed locus of \(\delta\). That locus is the three points at infinity, so the image is a single point and the homomorphism \(g\) is zero. Consequently \(h=0\) and \(f\) is constant with value \(f(O)\in E_a(F)\).

Now \((z_1,z_2)\) is an affine \(F(E_d)\)-point of \(E_a\) because \(z_1^3-z_2^3=a\). The claim gives \(z_1,z_2\in F\), and therefore \(t=z_1^3-y_1^3\in F\).

## The third row forces the translation

Regard \(y_3^3+t\) as a function on \(E_d\) over an algebraic closure of \(F\). If \(t\ne0,d\), take any \(\alpha,\beta\) with \(\alpha^3=-t,\ \beta^3=d-t\). Both are nonzero, and \((x_3,y_3)=(\beta,\alpha)\) is a point of \(E_d\). The function \(y_3-\alpha\) is a local parameter there since \(3\beta^2\ne0\). The other factor of \(y_3^3+t\) takes value \(3\alpha^2\ne0\). This gives a zero of order one, whereas the order of a cube at every point is divisible by three. Hence \(t=0\) or \(t=d\).

The displayed solutions follow by substitution. For either translation, the ratio of any solution \(z_i\) to the indicated coordinate has cube one. The constant field of \(\mathbb Q(E_d^3)\) is \(\mathbb Q\) by geometric integrality, so that ratio is one over \(\mathbb Q\).

## Two fixed rational pairs and one moving point

There is also an arithmetic consequence for a one-dimensional family. Fix two rational affine pairs on \(E_d\), put \(a=y_1^3-y_2^3\ne0\), and allow the third to vary over \(E_d\). If \(a/d\notin\mathbb Q^{\times3}\), the only rational-function translations over \(\mathbb Q(E_d)\) are again \(0,d\).

To see this, run the same argument over \(F=\mathbb Q(\zeta)\). An irreducible cubic \(T^3-a/d\) has no root in this quadratic field. Every geometric endomorphism of \(E_d\) is defined over \(F\). Indeed, in a complex uniformization \(\mathbb C/\Lambda\), \(\delta\) acts by a primitive cube root of unity. The lattice is therefore a finitely generated torsion-free rank-one module over the principal ideal domain \(\mathbb Z[\zeta]\), hence a scalar multiple of \(\mathbb Z[\zeta]\). Every complex endomorphism is multiplication by a scalar preserving that lattice, so the endomorphism ring is \(\mathbb Z[\delta]\). Its generators are defined over \(F\). This gives \(\sigma(g)=g\) in the descent above and forces \(t\) to be independent of the third point. The same simple-zero argument concludes the proof. [Milne, *Abelian Varieties*, I, §2, complex uniformization](https://www.jmilne.org/math/CourseNotes/AV.pdf)

For instance, take the first two pairs \((2,1)\) and \((73/38,17/38)\) at \(d=7\). Their ratio \(a/d=7137/38^3=3^2\cdot13\cdot61/38^3\) has valuation \(2\) at \(3\). This excludes a rational formula for a new translation in the moving third point for these two explicit rows. The classification of rational functions leaves open individual rational triples with an additional translation. [Source of the two pairs](single_gap_limits.md)
