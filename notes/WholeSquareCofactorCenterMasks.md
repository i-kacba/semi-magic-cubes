# Canonical-center masks and a common quadratic moment

For a sorted positive primitive grid \(g\), put \(Z=g_{22}\), \(L=\sum g_{ij}=3r\) and \(m_{ij}=r-g_{ij}\). The canonical representative satisfies \(Z<r\le3Z\). In particular all nine marks \(m_{ij}\) are positive. If \(q\) divides every mark, then \(q\mid\sum m_{ij}=6r\). A common prime of \(q,r\) would divide all the roots, so \(\gcd(q,r)=1\) and \(q\mid6\). [Canonical representative](../lean/WholeSquareCofactorCenterCRT.lean) · [Common content](../lean/WholeSquareCofactorCenterMasks.lean)

## The dense masks

For a prime power \(N=p^s\), \(s>0\), mark the cells with \(N\mid m_{ij}\). Regard a marked cell as an edge between its row and its column. With at least seven edges there is a spanning test with one row sharing a marked column with each row, and every column is hit. At six edges the same test holds unless the mask is exactly two full parallel lines. The finite incidence certificate checks the subsets of the nine cells in Lean. On a mask passing the spanning test, an additive table constant on its edges is constant everywhere. Applying it to cubes gives \(g_{ij}^3\equiv r^3\bmod N\) on all nine cells. Primitivity makes \(r\) a unit at \(p\). [Incidence and propagation](../lean/WholeSquareCofactorCenterMasks.lean)

For \(p\ne3\), a root which agrees with \(r\) modulo \(p\) then agrees modulo \(p^s\). The cofactor \(g_{ij}^2+g_{ij}r+r^2\) is a unit at \(p\). Thus the mask at level \(s\) equals the mask modulo \(p\) in the spanning case. Divide the nine roots by \(r\) modulo \(p\). For \(p\ge5\) these have phases \(1,\omega,\omega^2\), with multiplicities \(n_0,n_1,n_2\). Their sum is \(3\) and the phase counts sum to \(9\). Writing \(A=n_0-3-n_2\) and \(B=n_1-n_2\) gives \(A+B\omega=0\). The norm \(A^2-AB+B^2\) is \(3\) or \(9\) for six marks, \(9\) or \(12\) for seven, \(21\) for eight, and \(36\) for nine. Hence the only spanning mask of size at least six for \(p\ge5\) has eight marks at \(p=7\). Its missing root is \(-5r\bmod 7^s\), from \(L=3r\). Comparison of its cube with \(r^3\) yields \(7^s\mid126\), so \(s=1\). Modulo \(7\) the missing root is \(2r\). [Phase norm and depth](../lean/WholeSquareCofactorCenterMasks.lean)

At \(2\) a spanning mask gives all nine marks by cube injectivity and the same lifting argument. The common-content bound gives \(s=1\). At \(3\), cubing gives equality of the roots modulo \(3\). If \(s\ge2\), write \(g_{ij}=r-3t_{ij}\). The expansion \(g_{ij}^3=r^3-9r^2t_{ij}+27(rt_{ij}^2-t_{ij}^3)\) makes \(t\) additive modulo \(3\). The marked cells have \(t_{ij}=0\bmod3\). The same spanning test propagates to all nine, contradicting \(9\nmid6\). Thus the spanning case at \(3\) also has \(s=1\) and all nine marks.

Consequently exactly six marks always give two full parallel lines. All prime powers with at least seven marks have product dividing \(42\), or dividing \(7\) when only split primes are included. These bounds concern the high-multiplicity powers, irrespective of how many other powers each exceptional prime may carry in the cofactor. [Classification and product](../lean/WholeSquareCofactorCenterMasks.lean) · [Simultaneous divisor bound](../lean/WholeSquareCofactorCenterMaskBudget.lean)

## Joint products for the masks

If each selected \(p^{s_p}\) has at least \(k\) marks, write \(P=\prod p^{s_p}\). Then \(P^k\mid\prod_{ij}m_{ij}\), giving \(P^k\le(3Z)^9\). This only uses multiplicity. For the six-mark bands whose center \(r\) is a unit at the selected prime, additivity gives a stronger bound. On a rectangle in the two marked rows, expand around \(r\). The first mixed difference of the roots is divisible by \(p^{2s}\), since \(3r^2\) is a unit at \(p\ne3\) and the remaining terms contain squares of the centered distances. The difference of the two marked rows is therefore constant modulo \(p^{2s}\). It gives a zero row or a row dependency in the ordinary mixed minor \(K\). The column case transposes. For every collection of these unit-center bands,
\[
 P^2\mid K,\qquad P<Z,
\]
because \(0<K<Z^2\). Including the possible split exception at \(7\) gives \(P<7Z\) when all selected primes have at least six marks and \(r\) is a unit at each of them. The weighted estimate applies irrespective of the residue of \(r\).

The same band credit also enters the ordinary determinant \(D=\det(g)\). The translation identity \(\det(g)=\det(g-r\mathbf 1)+rK\) expresses it through the centered matrix. Two entire rows or columns of the centered matrix are divisible by \(p^s\), so \(p^{2s}\mid D,K\). At a retained unit-band prime whose total raw gap depth is at most \(6s\), the actual after-inert valuation is consequently at most \(2s\). The product of that part of the after-inert cofactor over all such bands is less than \(Z^2\). [Both determinant credits and retained product](../lean/WholeSquareCofactorCenterMaskBudget.lean)

## A quadratic divisor shared by all actual phase centers

Take the full split phase frame from the center calculation, with \(\theta_{ij}=\operatorname{phase}(\omega)_{ij}\) after moving the center to \((0,0)\), and let \(a\) be that center root. Work modulo \(p^{2s}\), where the phase lifts and \((g_{ij}-a\theta_{ij})^2=0\). Then \((g_{ij}^3-a^3)^2=0\) as well, so
\[
 (g_{ij}^2)^3=2a^3g_{ij}^3-a^6 .
\]
Thus the cubes of the **squared** root table are additive in this quotient. Its phase frame is conjugate, with \(\omega\) replaced by \(\omega^2\), and its deviations also square to zero. Apply the earlier linear cancellation to both tables. This gives
\[
 \sum g_{ij}\equiv3a,\qquad
 \sum g_{ij}^2\equiv3a^2\pmod{p^{2s}} .
\]
The first implies \(a\equiv r\bmod p^{2s}\), so every such place divides the **same** positive integer
\[
 C=3r^2-\sum g_{ij}^2=\sum g_{ij}(r-g_{ij}).
\]
The Lean wrapper starts with the phase at depth \(s\) and supplies the lift. The real estimate \(\sum g_{ij}^2\ge r^2\) follows from \(\sum(3g_{ij}-r)^2\ge0\), so \(0<C\le2r^2\le18Z^2\). For an arbitrary selection of actual full phase centers, possibly at different cells,
\[
 \boxed{\quad \prod_p p^{2s_p}\mid C,\qquad \prod_p p^{2s_p}\le18Z^2 .\quad}
\]
This eliminates the previous height exponent counting how many separate cells were used. Its hypotheses are the full phase frame and a unit center at that place. A single divisible mark alone supplies no quadratic congruence. [Square-zero cancellation](../lean/WholeSquareCofactorStepPhase.lean) · [Conjugate moments and uniform product](../lean/WholeSquareCofactorCenterMoment.lean)

At \(p=7\) the moment can have exactly the stated depth. In \(\mathbb Z/343\mathbb Z\), use \(\omega=18\) and \(x_{ij}=7(\mathbf1_{i=1}+\mathbf1_{j=1})\). The marked representatives \(\theta_{ij}(1+x_{ij}/3-x_{ij}^2/9)\) have cubes \(1+x_{ij}\) and \((\sum g)^2-3\sum g^2=147\bmod343\). The kernel certificate checks both equalities. Hensel at these unit roots gives the same obstruction on exact \(7\)-adic cubes. This specialization concerns local roots, with no rational-grid assertion. [Depth certificate](../lean/WholeSquareCofactorCenterMoment.lean)

If the selected equal-depth packets cover the after-inert cofactor, its depth is at most \(6s_p\) at each such prime. The displayed quadratic estimate then gives a uniform degree-six upper bound for that covered factor. The existing quartic lower bound would need an upper estimate of degree below four to cut off height by powers alone. Control of sparse masks outside the full phase frame and a stronger real or arithmetic estimate for the actual shared divisor remain open. [Earlier coverage and lower bound](WholeSquareCofactorCenterCRT.md) · [Pinned audit](../evidence/WholeSquareCofactorCenterMasks.kernel.log)
