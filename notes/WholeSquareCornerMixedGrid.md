# A fixed rectangle and a mixed cube class

Fix the projective shape of a kept rectangle. In one rational scale write its cube values as \(A,A+H,A+V,A+H+V\), where \(A,H,V>0\). Put the omitted row and column last. The five further values are \(X,X+H,U,U+V,M=X+U-A\). The three vertical gaps, signed in the working frame, are \(V,X-A,X-(A+V)\). The horizontal list is \(H,U-A,U-(A+H)\). Changing the orientation of a gap multiplies it by \(-1=(-1)^3\). Restoring the physical corner scale changes each gap by a cube and the product by a sixth power. Thus the rational cube class is the same for the normalized and physical gap products. [Arithmetic and physical chart](../lean/WholeSquareCornerMixedGrid.lean)

## A second card sharing exactly one omission

If the omitted column is shared, the mixed product is \(H(X-B)\) with \(B=A\) or \(A+V\). If its prescribed cube class is \(d\ne0\), the class of \(X-B\) is \(c=d/H\). The other shared case exchanges axes and uses \(V(U-C)\), where \(C=A\) or \(A+H\).

The corresponding side has \(X,X+H\) cubes and \(X-B=c z^3\). The roots \(0,-H,B\) are distinct for **both** orientations of the new gap. The product of the first two cube roots and the square of \(z\) gives
\[
Y^3=c^{-2}X(X+H)(X-B)^2.
\]
At \(0,-H,B,\infty\) the orders are \(1,1,2,-4\). The cubic cover of \(\mathbb P^1\) therefore has genus 2. Faltings gives a finite list in the sense of cardinality for the side parameter \(X\). Once \(X\) is fixed, the three remaining expressions \(U,U+V,U+X-A\) have distinct zeros because \(X\ne A,A+V\) on a distinct grid. The same genus-two argument now genuinely uses the ninth cell.

Consequently any fixed first rectangle ratio and one mixed cube class on a second card sharing exactly one omitted row or column give finitely many primitive grids. This also applies to a first card whose normalized diagonal difference has bounded fourth-power cofactor. The existing Darmon–Granville reduction gives its finite rectangle-ratio menu, and the genus-four rectangle theorem gives a finite shape menu. The result is qualitative. A uniform pair of caps, with the mixed class taken on a card sharing exactly one omission, would suffice for the entire problem. Finite choices of both marks and of the class are harmless. [Kernel reduction](../lean/WholeSquareCornerMixedClass.lean) · [Darmon–Granville menu](../lean/WholeSquareSecondRectangleCofactor.lean) · [Genus-two calculation](WholeSquareCornerRatioGrid.md#branch-values-on-every-eligible-line)

## A second card with both omissions different

Now the product is \(t u\), with \(t=X-B\), \(u=U-C\), \(B\in\{A,A+V\}\) and \(C\in\{A,A+H\}\). The ninth equation and the class equation are exactly
\[
tu=d z^3,\qquad t+u=w^3-K,\qquad K=B+C-A.
\]
The constant \(K\) is one of the four fixed corner cubes. The discriminant relation \((t-u)^2=(w^3-K)^2-4d z^3\) still has two variable parameters before imposing the two elliptic side conditions. The obvious collapses \(tu=0\) or \(t+u=0\) repeat a corner value. The equality \(t=u\) repeats the two adjacent exterior values \(K+t\) and \(K+u\). A finite list for \(w\) would give the earlier finite family of lines \(X+U=A+w^3\). Cubeness of \(M\) alone leaves \(w\) variable.

On the elliptic cubics \(E_H:y^3-x^3=H\) and \(E_V:v^3-u_0^3=V\), the functions \(X=x^3\), \(U=u_0^3\) yield \(t,u\). Each shifted function has nine simple finite zeros and three poles of order three. For example, \(x^3=B\) has three roots, \(y^3=B+H\) has three roots, and both are nonzero. The cubic cover of either elliptic curve adjoining the individual cube root of the shifted function has genus 10. The mixed cover is the quotient of their product by the diagonal action \((z_1,z_2)\mapsto(\zeta z_1,\zeta^{-1}z_2)\), with \(z_1^3=t\) and \(z_2^3=u/d\). A rational point on the quotient need not lift over one fixed number field. Its individual cube classes can vary.

The ninth equation supplies an independent cyclic cubic cover. Over \(\overline{\mathbb Q}(X,U)\) the six classes are represented by
\[
X,\ X+H,\ U,\ U+V,\ (X-B)(U-C),\ X+U-A.
\]
The generic valuations on \(X=0,\ X=-H,\ U=0,\ U=-V,\ X=B,\ X+U=A\) detect these six classes separately. Each detecting valuation takes value 1 on its selected function and 0 on the others. All six places are distinct for \(A,H,V>0\) and the permitted \(B,C\). Thus the simultaneous extension has degree \(3^6\) over the plane function field and degree 9 over \(E_H\times E_V\). The ninth equation increases the degree while leaving dimension two. In particular the genus-10 side calculation alone does not give a finite rational point set on this cover. The Lean arithmetic proves the discriminant identity and the independent-order test. The identification of the geometric valuations and the Kummer degree are written inputs. [Order test and local arithmetic](../lean/WholeSquareCornerMixedLocal.lean)

## Exact reduction to the side case and its local limit

For any prime \(p\) the residue orders satisfy \(v_p(t)+v_p(u)=v_p(d)\) in \(\mathbb Z/3\). Outside the primes of \(d\), both nonzero residues must occur together and cancel. If the primes where this happens are confined to a fixed finite set, an individual factor has a finite cube-class menu. A positive integer representative of its rational class uses each permitted prime to exponent \(0,1,\) or \(2\). The side theorem then applies. The same reduction holds if either individual class is supplied directly in a finite menu.

At a prime where the relevant fixed corner roots are units, a nonzero residue of \(v_p(X-B)\) forces \(v_p(X-B)>0\) and \(X\) to be a unit. If the valuations of \(X\) and \(B\) differ, the order is either zero or equals the negative valuation of \(X\), which is a multiple of three. At a fresh cancellation prime all five exterior values, including \(M\), therefore reduce to the corresponding unit corner values.

The exact missing support outside the primes of the fixed seeds and \(d\) is the support of the cube-free part of
\[
\gcd\bigl(|\operatorname{num}(t)|,|\operatorname{num}(u)|\bigr).
\]
The order of this gcd is \(\max(0,\min(v_p(t),v_p(u)))\), since the numerators are reduced. In the cancellation case both orders are positive and nonzero modulo three, so their minimum also has nonzero residue. In the no-cancellation case both residues vanish, so the common numerator depth does as well. A uniform bound on the cube-free part of this gcd, even with arbitrarily large common cube divisors, would give the required finite side menu. [Prime-order and unit transfer](../lean/WholeSquareCornerMixedClass.lean)

That cancellation persists with the full ninth equation at arbitrarily large primes. For any fixed integral rectangle with all four roots nonzero modulo \(p\), \(p\ne3\), and any integer \(d\) prime to \(p\), set \(X=B+p\), \(U=C+d p^2\). The gap product is exactly \(d p^3\), and the factor orders are \(1\) and \(2\). All five exterior values lift by Hensel at the corresponding unit corner roots. In particular \(M=K+p+d p^2\) is a local cube. This works for all four anchor choices. For positive \(d\) and sufficiently large \(p\), the assigned cube values are positive and pairwise distinct. The exterior (X)-side entries are of order \(p\), the (U)-side entries of order \(p^2\), and the ninth exceeds the upper (U)-side value. It also works with a fixed rectangle such as \((1,9;10,12)\), so the first rectangle ratio and its fourth-power cofactor stay fixed as \(p\) varies. These are local lifts. A uniform bound on the cancellation primes, or a global finiteness theorem for the disjoint-card surface, remains open. [Full local construction](../lean/WholeSquareCornerMixedLocal.lean) · [Pinned kernel](../evidence/WholeSquareCornerMixedGrid.kernel.log)
