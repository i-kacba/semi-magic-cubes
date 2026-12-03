# Cofactor cancellation at all nine ordinary increment pivots

Write \(E=\mathrm{afterInert}(g,S)\), \(Q=\mathrm{splitCofactor}(g,S)\), and \(T=\det(g)\mathrm{minor}(g)\) on a sorted primitive root grid, with \(S\) eligible. Thus \(E=3^{v_3(E)}Q\). Let \(A\) be the product of the six split gap parts and \(C=A/Q\). At pivot \(p=(r,c)\), let \(B_p\) be its four-span split budget and \(O_p=S_H(c)S_V(r)\) the product of the **two omitted** split parts. All six parts enter the two exact factorizations
\[
                        A=B_pO_p=QC.
\]
Here \(Q\mid A\) follows from the actual \(Q_{\rm depth,axes}\) formula, including removal of the primes in \(S\).

## Exact cancellation

For any positive divisor carrier \(X\) put \(R(Y,X)=Y/\gcd(Y,X)\). For every pivot,
\[
                 \boxed{R(Q,O_p)=R(B_p,C)} .
\]
Indeed \(R(Q,O_p)\mid t\) is equivalent to \(Q\mid O_pt\). Multiplying by \(C\) and cancelling \(O_p\) makes that equivalent to \(B_p\mid Ct\). The same cancellation with just the horizontal omission gives \(R(Q,S_H(c))=R(B_pS_V(r),C)\), with the transposed equality for the vertical omission. The fifth split factor remains in the one-gap formula. In particular the remainder equals the full \(B_p\) precisely when \(\gcd(B_p,C)=1\). At a retained split prime \(\ell\notin S\), its exact depth is
\[
 v_\ell R(Q,O_p)
   =\big(v_\ell B_p-v_\ell\det(g)-v_\ell\mathrm{minor}(g)\big)_+ .
\]
Depth at an eligible removed prime is zero. For one full axial gap \(G\), the actual remainder of \(E\) has the split part \(R(Q,S(G))\) and ramified part \(3^{(v_3(E)-v_3(G))_+}\). For the split omission \(O_p\) the ramified factor stays \(3^{v_3(E)}\). [Lean cancellation](../lean/WholeSquareCofactorPivot.lean)

There is an exact common-depth calculation across the nine pivots. On one axis the three gaps are \(a,b,a+b\), so the least \(\ell\)-depth occurs at least twice and equals the depth of \(\gcd(a,b)\). Let \(D_H,D_V\) be the split parts of the gcds of the two adjacent gaps on their axes. Independently omitting the largest depth on each axis gives
\[
 \gcd_p B_p=D_H^2D_V^2,\qquad
 \gcd_p R(Q,O_p)=R(D_H^2D_V^2,C).
\]
These gcds take the minimum separately at each prime. The numerical minimum of the \(B_p\) takes one pivot for all primes, and is \(A/\max_p O_p\). The ratio of this numerical minimum to \(\gcd_p B_p\) is \((\operatorname{lcm}_p O_p)/(\max_p O_p)\). It measures the exact loss when a different pivot is chosen at each prime. If a uniform cubic upper bound for \(E\) is sought, its exact equivalent in this notation is \(3^{v_3(E)}A\le C_0 Z^3 C\). A subcubic upper bound for the minimum of the split budgets is equivalently \(A\le C_1 Z^{3-\delta}\max_p O_p\). Neither bound follows from the exact identities.

## An obstruction at arbitrarily deep split primes

For the local table at \(31\), put \(P=31^n\) with \(n\ge1\). Use cube values \(1+R_i+C_j\) with row offsets \((0,P,999+31P)\) and column offsets \((0,2P,728+62P)\). These are positive distinct integers. Two spans have depth \(n\), namely rows \(0,1\) and columns \(0,1\). All four other spans have depth zero. Choose the root residues
\[
 \begin{pmatrix}1&w&9\\ w&1&9w\\10&10w&12\end{pmatrix},
 \qquad w=5\pmod{31},\qquad w^2+w+1=0 .
\]
Their cubes give the prescribed values modulo \(31\), using \(1^3+12^3=9^3+10^3\). All residues in each row and each column are distinct, and every root is a unit. The determinant and mixed minor are \(78(w^2-1)\) and \(12(w-1)(7-6w)\), respectively. Both are units. All nine complementary mixed differences of the squared roots are units as well. Hensel lifts all nine positions to exact roots of the same additive value table in \(\mathbb Z_{31}\), with these residues intact. [Lean local lift and gap depths](../lean/WholeSquareCofactorPivotLocal.lean)

For this profile the right-hand side of \(Q_{\rm depth,axes}\) is \(2n\). The prime would be outside every eligible \(S\) because it divides a gap on each axis. Removing any one actual gap leaves depth at least \(n\). At the pivot \((2,2)\) the omitted pair contains both deep gaps and \(B_{22}\) has depth zero. More generally the depth of \(B_{rc}\) is \(n\mathbf1_{r\ne2}+n\mathbf1_{c\ne2}\). The extracted factor has depth zero at \(31\) in this profile, so the exact remainder and \(B_{rc}\) have equal depth at every pivot, including the pivots retaining both deep spans. At **all** pivots the depth of every ordinary reduced numerator is zero since both raw steps are units. The alternating weighted square readings remain units and are defined in the local base field. Thus even the depth common to all six one-gap remainders can disappear from a four-span budget, and a pivot retaining that depth need not transfer it to any numerator.

The largest real root of the value table has \(Z_{\mathbb R}^3=1728+93P\). The \(31\)-component predicted by the depth formula is \(P^2\), and every one-gap remainder retains at least \(P\). For large \(n\), these local sizes exceed \(4Z_{\mathbb R}^4\) and \(4Z_{\mathbb R}\), respectively. Thus adjoining the numerical quartic floor to a primewise transfer would still leave this profile available.

The profile also works at every sufficiently large split prime. Pick a primitive cube root \(w\) modulo that prime and take \(P=\ell^n\) in the same offsets. The nonzero determinants are certified by the polynomials above. The three row-difference vectors of the squared phase table, with \(x=w^2\), are
\[
 (x-1)(1,-1,81),\qquad (99,99x,63),\qquad (100-x,100x-1,144-81x).
\]
Their pairwise coordinate differences are nonzero at either primitive cube root in characteristic zero, so their norms remove only finitely many primes. The ordinary steps and unit cube roots exclude only finitely many further primes. At distinct good split primes one can assign this profile to different omitted row and column pairs by permuting the local rows and columns. The CRT combines the congruence conditions on the five additive value coordinates modulo the respective \(\ell^{n+1}\). The row and column offsets can then be enlarged by multiples of the common modulus to make the value table positive, sorted and distinct in the chosen order. This shows why an adaptive choice among the nine pivots cannot turn the local depth calculation into a primewise transfer valid at all places at once.

These controls certify congruences and local cubeness. The weighted rationality equivalence over \(\mathbb Q\) still imposes the full rational-root condition. A proof of either height cap still needs a global restriction on the split depths that survive the ordinary step and determinant credits. [Quartic floor](WholeSquareQuarticCofactor.md) · [Global rationality criterion](../lean/WholeSquareMixedReadingRational.lean)

[Full-grid kernel audit](../evidence/WholeSquareCofactorPivot.kernel.log) · [Local kernel audit](../evidence/WholeSquareCofactorPivotLocal.kernel.log)
