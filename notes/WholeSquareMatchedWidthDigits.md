# Axial conductors and normalized width

Let \(g\) be a sorted positive primitive full grid. Put \(M=g_{00}\), \(Z=g_{22}\), and \(N=(Z-M)/D\), where \(D>0\) divides all root differences. Write \(d_H(p),d_V(p)\in\{0,1,2\}\) for the orders modulo three of the two products of three axial cube gaps. Define
\[
 P=\prod_{d_H=d_V\ne0}p,\qquad
 Q=\prod_{d_H\ne d_V}p,\qquad T=PQ .
\]
Thus \(P\) is the common support invisible in \([L]\), \(Q\) is the support of \([L]\), and \(T\) is the union of the axial supports. The physical transfer to these two classes uses the nine roots. The proofs below use sorted rows, columns and exact additivity. Neither transversal tie changes these hypotheses. [Physical class transfer](../lean/WholeSquareMatchedCommonStep.lean) · [Earlier common-support bounds](WholeSquareMatchedCommonSupport.md)

## A width divisor of the conductors

Divide the first row's two adjacent cube gaps by \(D\) to obtain \(a,b>0\), and the first column's to obtain \(c,e>0\). Put \(H=a+b\) and \(V=c+e\). Additivity at the four outer corners gives the exact equality
\[
 H+V=N(Z^2+ZM+M^2).
\]
For \(p\mid N\) with \(p\nmid 3M^2\), the quadratic factor is a unit. Suppose \(p\nmid ac\), let \(n=v_p(N)>0\) and \(k=v_p(H)>0\), and put \(\ell=v_p(V)\). Then \(\ell>0\), \(\min(k,\ell)\le n\), and
\[
 d_H(p)=k\bmod3,\qquad d_V(p)=\ell\bmod3,\qquad
 \ell=k\quad(k<n),\qquad \ell=n\quad(k>n).
\]
When \(k=n\), the formula permits cancellation. The digit identities hold in that case too. They remove a factor \(D^3\) from each unscaled axis product, and \(b,e\) are units since \(a,c\) are units. In the first strict comparison a nonzero digit contributes to \(P\). In the second comparison the digit of the relative class is \(n-k\bmod3\) for the convention \([D_V/D_H]\). [Exact width, depth and digit identities](../lean/WholeSquareMatchedWidthDigits.lean)

Let \(R\) be the product of all primes \(p\ge5\) satisfying those width and unit conditions with \(n=1\). At each such prime at least one of \(k,\ell\) equals one. Hence \(R\mid N\) and \(R\mid T\), including the cases \(k=\ell=1\) and one axis with a depth that is a positive multiple of three. Conversely, for any prime with \(p\mid H,V\), additivity routes it to \(N\) or \(Z^2+ZM+M^2\). At an inert prime \(p\equiv2\bmod3\) with unit pivot the quadratic factor is a unit. For a split prime outside \(3MN\) on the other branch, \(Z/M\) is a nonidentity cube root of unity modulo \(p\). This routing concerns the two outer gaps. Other colliding gap pairs and width primes with neither outer gap divisible are possible cases left by the identities. [Simultaneous divisor of width and representatives](../lean/WholeSquareMatchedWidthCredit.lean)

For the positive cubefree axial representatives \(u_H,u_V\), use \(E_u:y^2=x^3+16u^2\). For \(p\ge5\) the displayed discriminant has order \(4v_p(u)<12\) and is minimal. The reduction is good at digit zero and additive otherwise since \(j=0\). The conductor exponent at an additive prime \(p\ge5\) is two. Therefore \(R^2\) divides the lcm of the two elliptic conductors and \(R^4\) divides the lcm of the two absolute minimal discriminants. A prime with two nonzero digits contributes instead to the corresponding gcds. These are unconditional lower divisors. Their size in terms of \(Z\) depends on the portion \(R\) of the physical width selected by the hypotheses. [Local reduction and conductor formula, Silverman, Advanced Topics, IV §10](https://doi.org/10.1007/978-1-4612-0851-8) · [The physical Weierstrass model](WholeSquareMatchedDiscriminantHeight.md)

## A minor divisor for the relative and common supports

Write \(K>0\) for the mixed root minor. For any set of primes \(S\) away from three, select primes dividing \(D\), or inert primes at which all nine roots are units. Set
\[
 B_S=\prod_{p\in S}p^{d_H(p)+d_V(p)} .
\]
Then \(D^6 B_S\mid K\) and \(4D^4B_S<N^2\). At a step prime, primitivity forces all roots to be units with an identical residue. On both types of primes the full six-gap valuation divides \(K\). The contribution of each axis is at least \(3v_p(D)\) plus its cubefree digit, so distinct primes multiply after cancelling \(D^6\). The archimedean estimate comes from \(4K\le(\operatorname{outer}g)^2<(DN)^2\). One may take \(S\) entirely inside the support of \(N\) or disjoint from it. The estimate includes one-sided digits and unequal nonzero digits, so it controls the corresponding part of \(Q\) as well as that of \(P\). At \(p\ge5\), \(B_S^4\) is the corresponding factor of the product of the two absolute minimal discriminants. [Weighted prime product](../lean/WholeSquareMatchedWidthCredit.lean) · [Exact step credit](../lean/WholeSquareAffineMinorExact.lean)

If every selected digit sum is at least two, then \(2D^2\prod_{p\in S}p<N\). In particular, a squarefree \(N\) cannot have all its prime factors eligible with digit sum at least two. This excludes a width profile even when some of the digits differ. The squarefree width test alone gives a digit on at least one axis and therefore leaves a one-sided case. The bound \(Z^2<N^3\) is a lower bound for \(N\) at a given \(Z\); combining it with the upper bound on \(B_S\) still leaves unrestricted widths carrying few selected primes. [Two-digit cutoff](../lean/WholeSquareMatchedWidthCredit.lean) · [Global width inequality](../lean/WholeSquareAffineMinorUnitGrid.lean)

## Conditional control of additional relative primes

Use the separate threefold blowups, the two bounded-degree instances of Vojta and the height allowance \(36\log Z+O(1)\) from the earlier argument. A new one-sided charge applies at primes of \(R\) where all nine cells are units. Locally put the deepest gap of each axis between indices \(0,1\). The depth of each gap ratio \(\theta,\phi\) is positive, since \(a,c\) and the complementary scaled adjacent gaps are units. All reads \(R_i=\theta F_{i2}/F_{i1}\) and \(C_j=\phi F_{2j}/F_{1j}\), with \(F_{ij}=g_{ij}^3\), inherit those positive depths. Each pair of colliding rows then has \(F_{0j}/F_{1j}\equiv1\bmod p\), and the corresponding column quotients are also one modulo \(p\). This gives the direction-line congruence in each packet by taking the uniformizer cube ratios already used for the common primes. Even if one axis has digit zero, the other axis is ramified and pays at least \(\tfrac13\log p\) on its second blowup. The same charge is available at each active prime of \(D\) away from the fixed bad places. There all roots have the same unit residue, so the active packet has a direction-line congruence without a depth condition on the other axis. [Contact at unit cells](../lean/WholeSquareMatchedSupportBudget.lean) · [Direction and height arguments](WholeSquareMatchedDiscriminantHeight.md)

Let \(P_{\rm both}\) be the product over both-nonzero digits, and let \(A_1\) be the product of the above additional primes outside \(P_{\rm both}\) and the fixed bad set. For packets avoiding the Vojta exceptional set the strengthened inequality is
\[
 \frac23\log P_{\rm both}
 +\frac23\sum_{d_H(p)=2}\log p
 +\frac23\sum_{d_V(p)=2}\log p
 +\frac13\log A_1
 \ \le\ 36\epsilon\log Z+C_\epsilon .
\]
In particular, at every fixed \(\eta>0\), the contribution of the covered relative primes, the common support, and the unit-cell part of \(R\) are all \(O_\eta(Z^\eta)\). Any residual support apart from the fixed bad primes has digits \((1,0)\) or \((0,1)\), is outside \(D\), and does not qualify for the added width charge. These two types belong entirely to \([L]\); the inequality supplies no bound on their product. A power-sized covered part gives a height cutoff with the supplied Vojta constant. The same argument applies to either tie where both packets avoid the exception. The earlier exceptional-curve analysis gives no effective bound on the rotation-invariant exceptional surfaces or the remaining low-genus profiles with diagonal branching and a rational pole lift. [Budget with an explicit extra contact input](../lean/WholeSquareMatchedSupportBudget.lean) · [Exceptional-curve analysis](WholeSquareMatchedDiscriminantHeight.md#what-remains-on-exceptional-curves)

## Variable support and the missing height inequality

At a fixed \(P,Q\) there are \(2^{\omega(P)}6^{\omega(Q)}\) possible digit pairs. Prescribing the nonzero relative digits reduces the factor \(6\) to \(3\). For a given union \(T\) with arbitrary roles there are exactly \(8^{\omega(T)}\) assignments. Each axial cubefree representative is at most \(T^2\). For \(m\ge1\) put \(A=8^m\). Primes \(\ge A\) each pay a factor \(A\) in \(T\), and fewer than \(A\) smaller primes can occur. Thus \((8^{\omega(T)})^m\le A^A T\). Summing over \(T\le B\) bounds the number of menus by \(B\lceil8^{8^m}B^{1/m}\rceil\). This controls a growing number of primes and places no upper size restriction on individual primes beyond \(T\le B\). The finite-class theorem gives finitely many primitive grids at bounded \(T\), using the stated curve and Mordell–Lang inputs. It does not bound the largest height effectively. [Counts and cutoff](../lean/WholeSquareMatchedSupportBudget.lean) · [Two-class finiteness](WholeSquareMatchedPointSurface.md)

A sufficient extra bound would be a uniform effective \(Z^r\le C(PQ)^j\) for fixed \(r,j>0\). If \(P^j\le A_0Z^u\) and \(Q^j\le B_0Z^v\), with \(u+v<r\), then \(Z^{r-u-v}\le CA_0B_0\). In particular, simultaneous subpower bounds would suffice with that extra height estimate. The width and minor estimates only compare selected conductor factors with \(N\). Neither yields the required reverse height inequality. A bound for the number of points at fixed twists also leaves their largest height undetermined. [Conditional height transfer](../lean/WholeSquareMatchedSupportBudget.lean)

## A fixed-twist obstruction before the full pole test

On \(X^3-Y^3=7\), the point \((2,1)\) is nontorsion and its multiples are dense on the connected real elliptic curve. The nonconstant map \(T=Y^3/X^3,\ W=Y/X^2\) gives \(T(1-T)=7W^3\), with \([T]=1\) and \([1-T]=[7]\) on the positive locus. The map extends to the projective curves and takes the Fermat point at infinity to the flex \(T=1,W=0\). With these origins it is an isogeny, so the images of the nonzero multiples are nontorsion. Choose three disjoint compact intervals inside \((0,1)\) with nonempty interiors and take one reading in each. All three heights can grow without bound while their real positions stay separated. The exact four-mark reconstruction from these three points has fixed horizontal twist and infinitely many relative classes, by the finite two-class theorem and the rational inverse for the three readings. In this example \(P\mid7\), while \(Q\) is unbounded on the four-mark locus. The construction provides no common rational pole producing nine cubes. [Nontorsion and density](single_gap_limits.md) · [Fermat four-mark family and rational pole condition](WholeSquareMatchedPointSurface.md)

There is also a primitive arithmetic example for the single-axis conductor claim. Clear the denominators of \(X,Y\) to \(x/z,y/z\) with \(\gcd(x,y,z)=1\). The three positive values \(7z^3,y^3,x^3\) satisfy the additive gap relation and are pairwise coprime. A common prime of two values divides all three; if it divides \(x,y\), then \(p^3\mid7z^3\) implies \(p\mid z\), contradicting primitivity. Their product has fixed cubefree representative \(7\), yet their heights grow without bound at fixed real proportions bounded away from zero. This disproves a positive power lower bound on the conductor from the primitive additive gap equation alone. In a full grid the gaps must additionally be cube differences from the same physical roots. [Fixed class identity](../lean/WholeSquareMatchedSupportBudget.lean) · [Primitive full-grid class conditions](../lean/WholeSquareMatchedAxisBridge.lean)

## Verification

The Lean modules check the normalized width identity, depth and digit statements, simultaneous width divisor, minor and width bounds, quantitative menu counts, arithmetic height transfers, and fixed-twist identity. The conductor interpretation, density and isogeny argument, and additional direction contacts on the blowups use the written geometric arguments. The full-grid effective height bound remains open. [Pinned compiler, SHA-256 and axiom transcript](../evidence/WholeSquareMatchedWidthDigits.kernel.log)
