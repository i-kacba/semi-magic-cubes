# Both score discriminants and the information in a nine-root lift

Let \(T_\sigma\) be the product of the three roots of a transversal and \(G_T=\gcd_\sigma T_\sigma\). The six **primitive scores** are \(T_\sigma/G_T\). In the native ordering \(k=k^*=T_{\rm id}/G_T,\ k<p\le q<u\le v<r\), with \(u,v\) the cycles. In another chart choose \(k\) on either parity, \(r\) on the opposite parity, and \(p\le q\) as its remaining two scores. There are 18 marked charts. They all satisfy
\[
 kuv=pqr,\qquad k^3+u^3+v^3=p^3+q^3+r^3.                       \tag{1}
\]
The two discriminants, including their common product class, recover the individual score pairs up to divisibility and cube extraction. All these conditions hold in an unbounded family of primitive rational score shapes with \(v/u\to1\) and \(q/p\to\infty\). At the exact tie an additional nine-root parameter \(K\) gives a symmetric system of six cube equations. A finite set of \(K\)'s suffices for finiteness of the lifted grids.

## The two branch equations

Set \(g=\gcd(u+v,r,pq)>0\) and \((Q,R,X)=((u+v)/g,r/g,pq/g)\). These three positive integers have gcd one. Define
\[
 \Delta=k(Q^3-R^3)-3QXR,\quad F=k^4+\Delta g^3,\quad
 W=X^3-k^2\Delta,\quad C=W/X^3.
\]
Then \(kuv=g^2XR\) and \(F=k(p^3+q^3)\). In particular
\[
 \boxed{d^2=k(kQ^2-4XR),\qquad y^2=F^2-4k^2(gX)^3},\quad
 d=k(v-u)/g,\quad y=k(q^3-p^3).                              \tag{2}
\]
Indeed \(g^2\mid (k(v-u))^2\) implies \(g\mid k(v-u)\). Choose the sign of \(d\) to order \(u,v\), and \(y\ge0\). Conversely require \(2k\mid g(kQ\pm d)\) and take the two positive quotients for \(u,v\). Require \(F>0\), \((F-y)/(2k)=p^3\) for an integer \(p>0\), and \(p\mid gX\). Then \(q=gX/p\) satisfies \(q^3=(F+y)/(2k)\). With \(r=gR\) this gives (1). For primitive ordered sextuples impose gcd one and the desired inequalities. In particular a square value of the second discriminant alone only supplies the two **cubes as rational numbers** before the cube extraction. [Integral branches and converse](../lean/WholeSquareScoreDoubleBranch.lean)

The actual odd pair discriminant is recovered on the cubic trace cover. For \(H=p+q\), one has \(H^3-3gXH=F/k\) and
\[
  y^2=k^2(H^2-4gX)(H^2-gX)^2,\qquad H^2-4gX=(p-q)^2.
\]
The residual factor \(H^2-gX=p^2+pq+q^2\) is strictly positive in this chamber. [Odd pair discriminant](../lean/WholeSquareScoreDoubleBranch.lean)

The first cover branches along \(k(kQ^2-4XR)=0\) on this affine parameter space. For the second, the discriminant of the quadratic in \(g^3\) is \(16k^4X^3 W\). The discriminant of the sextic in \(g\) is
\[
 2^{12}3^6\Delta^4 k^{28}X^9W^3 .
\]
To see this, write the sextic \(a(g^3-t_1)(g^3-t_2)\), \(a=\Delta^2\); the two cubic discriminants are \(-27t_i^2\), the squared resultant is \((t_1-t_2)^6\), and \(a t_1t_2=k^8\). For \(kX\Delta W\ne0\) there are six simple branch points and two unramified points over infinity, giving genus two. The first discriminant has a simple divisor linear in \(X\) for generic \(k,Q,R\); over the algebraic closure of their rational function field with \(X\) adjoined, the simple roots in \(g\) still obstruct a square of the second. Thus the generic simultaneous extension has degree four. These statements about the covers precede the integral square and cube conditions.

If \(\Delta=0\) the sextic drops to a cubic, but \(p^3+q^3=k^3\) has no positive solution. If \(W=0\) the sextic is a square and \(p=k\) or \(q=k\). Indeed
\[
 C=(1-(k/p)^3)(1-(k/q)^3).
\]
Different parities are disjoint in the strict native chamber. Here \(C\ne0,1\) for every marking. At \(u=v\) the even discriminant vanishes. Simultaneous \(p=q\) in the native chamber is excluded by the cubic-progression argument. [Degenerate ties](WholeSquareBalancedCorner.md)

For nine actual roots let \(P_9=\prod x_{ij}\). Both parity triples partition the nine cells, so
\[
  P_9/G_T^3=kuv=pqr=g^2XR .
\]
Its square class is \([XR]\). The unnormalized product has class \([G_T XR]=[PE XR]\) because \(G_T=G^2PE\). Retaining that raw class also retains the common width and residual factor that was removed from every score. Off the two ties there is the more symmetric expression
\[
 \frac{(u-v)^2}{uv}\frac{(p-q)^2}{pq}
   =kr\left(\frac{(u-v)(p-q)}{kuv}\right)^2 .
\]
The quotient of the two left-hand factors has the same square class \([kr]\) as their product. The normalized nine-root product gives the same class on every lift of a fixed profile. It adds no independent branch condition to (1).

## A common genus-four curve, including the exact tie

In every chart the two pairs
\[
 (A,B)=(k/p,k/q),\qquad (D,E)=(r/u,r/v)
\]
lie on the same curve \((1-x^3)(1-y^3)=C\). In the other direction the ratios of \(u,v,p,q,r\) to \(k\) are
\[
 \left(\frac{E}{AB},\frac{D}{AB},\frac1A,\frac1B,\frac{DE}{AB}\right).
\]
For \(C\ne0,1\), \(y^3=(x^3+C-1)/(x^3-1)\) has three simple zeros and three simple poles. The smooth projective curve is connected of genus four by Riemann–Hurwitz. For fixed \(k,Q,R,X\) the genus-two branch curve is its quotient under the free action \((x,y)\mapsto(\zeta x,\zeta^{-1}y)\). Indeed \(p=k/x,q=k/y\) give \(g=pq/X,\ y_{\rm disc}=k(q^3-p^3)\); the invariant functions recover \(p^3,q^3,pq\). Freeness follows since no pair of fixed coordinates in \(\{0,\infty\}^2\) lies on the smooth bidegree \((3,3)\) curve. This supplies both the cubic lift and the second rational point needed in the score problem. [Pair reconstruction and conditional finite-union argument](../lean/WholeSquareScoreDoubleBranch.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

A finite menu of \(C\)'s containing the value in **some** chart for each profile yields finitely many primitive profiles, even for varying \(k\). Apply Faltings to each curve, choose both ordered points from its finite list, clear denominators and divide by the common gcd. The genus-82 fibre then gives finitely many normalized rational grids. Finite height of some \(C\), or fixed prime support of both \(C\) and \(1-C\) in some chart, suffices by Northcott or the two-term \(S\)-unit theorem. The 18 charts give nine values, since exchanging the two marked scores preserves \(C\). This is a finite-menu result with no effective global height. [Transversal fibres](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Torus quotient and rational lifting conditions](WholeSquareRectangleTorus.md) · [Faltings](https://doi.org/10.1007/BF01388432)

At \(u=v\) in the native chart put \(t=r/u\). Then \(C=(1-t^3)^2\) and \(1-C=t^3(2-t^3)\). The following restrictions each suffice independently, with arbitrary \(k,q/p\).

- Fix any one ratio between scores of opposite parity. If it involves \(u=v\), mark its odd score as \(r\), which fixes \(C\). Otherwise fix \(A=k/d\) for an odd score \(d\) and mark \(d\) as \(p\). Then \((1-A^3)(1-B^3)=(1-t^3)^2\), where \(t\) uses the newly marked odd score. The cubic cover \(B^3=1-(1-t^3)^2/(1-A^3)\) has six distinct finite simple zeros and no branch at infinity because \(0<A<1\). Its genus is four. Each rational pair determines both points on the common curve.
- Fix the class of \(1-C\) modulo rational fourth powers, in the native chart. On \(cY^4=t^3(2-t^3)\) the orders at the five marked points are \(3,1,1,1,-6\). The ramification contributions are \(3+3+3+3+2=14\) on the connected fourfold cover, so \(2g-2=6\). Faltings gives finitely many \(t,C\). A finite menu of classes suffices. By contrast the square class alone leaves the elliptic double cover of \(t(2-t^3)\). [Diagonal score identity](../lean/WholeSquareScoreDoubleBranch.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

There is a criterion depending only on the numerator of the *reduced* binary cubic defect. Write \(t=A_0/B_0\) in lowest terms, \(h=\gcd(r,u)\), and let \(n=2B_0^3-A_0^3>0\). Then
\[
  h^3n=p^3+q^3-k^3.
\]
If the fourth-power-free part of \(n\) lies in a fixed finite set, write \(2B_0^3-A_0^3=c z^4\) for one of those \(c\). Darmon–Granville applies to the primitive generalized Fermat equation of signature \((3,3,4)\), since \(1/3+1/3+1/4<1\). There are finitely many reduced pairs, hence finitely many \(t,C\) and grids. This condition imposes no support restriction on \(A_0 B_0\). A bounded \(n\) itself also gives a finite union of ordinary Thue equations. If \(k\) is bounded along an exact-tie escape, then \((k/p)^3\le1-C\le2(k/p)^3\) and \(2-t^3=(1-C)/(1+\sqrt C)\). Thus \(t\to\sqrt[3]2\), but both \(n\) and its fourth-power-free part must escape every finite menu. [Conditional finite-slope reduction](../lean/WholeSquareScoreDoubleBranch.lean) · [Darmon–Granville](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/paper.pdf)

## Minimum over all markings and canonical height

Let \(N\) be the largest primitive score and \(B_*=\min_{\rm 18\ charts}\max(k,Q)\). For **each** chart
\[
  g<2k^3Q^4,\qquad N<3k^3Q^5,\qquad N<3B_*^8,\qquad B_*\le2N.       \tag{3}
\]
Here \(X\le kQ^2\) follows from \(kuv=g^2XR\) and \(u+v=gQ\). The useful integer divisor is
\[
  (\Delta p^3-kX^3)q^3=kX^3(p^3-k^3).
\]
If \(k<p\), its positive first factor is at least one, \(\Delta\ge1,\ p^3<2kX^3,\ q^3<2k^2X^6\), hence \(g<2kX^2\). If \(p<k\), changing signs gives \(q^3<k^4X^3,\ g<k^3\). All odd scores are at most \(k+u+v\) by (1). The sharper native bound \(u+v<2k^3Q^3\) still holds in its original chamber. [Every-chart bound](../lean/WholeSquareScoreDoubleBranch.lean) · [Native estimate](../lean/WholeSquareBalancedReduced.lean)

For actual primitive grids let \(G\) be the gcd of the eighteen opposite-cell products, \(M\) their maximum divided by \(G\), and \(Z\) the largest root. With the canonical height \(H_K=ZM\), let \(L=G_T/G^2=P E\), where \(P\) is the product of all six shared widths and \(E\) the residual gcd. The true nine-root bound is
\[
 LZN\le M^2,\qquad B_*\le \frac{2M^2}{LZ}\le\frac{2M^{3/2}}L .
\]
The last comparison uses \(M\le Z^2\). It applies regardless of which marking realizes the minimum and even when \(k^*\) grows. The score defined with only \(G^2\) would be \(Lk^*\). In the reverse direction, write \(T=\operatorname{den}(1-(x_{00}/x_{10})^3)\). The three rectangle ratios in the marked bound all have reduced denominator at most \(N\), by their representation as ratios of primitive scores. Hence \(Z^3<2N^{12}T^4<2\cdot3^{12} B_*^{96}T^4\). Controlling \(T\) remains necessary for this effective reverse inequality; bounded \(B_*\) alone gives qualitative finiteness through genus 82. [Physical budget](../lean/WholeSquareScoreDoubleBranch.lean) · [Canonical metric and gcd](WholeSquareCanonicalPrimitive.md) · [Marked height lemma](../lean/WholeSquareHesseCuspMarked.lean) · [Six common widths](WholeSquareBalancedCorner.md)

A symmetric integer measures the score height. Write \(E_i\) for the three cubed even scores, \(O_j\) for the cubed odd scores, in the native parity orientation. Set \(I=e_2(E)-e_2(O)\) and \(P_*=kuv\). The cubics with roots \(E_i\) and \(O_j\) have the same trace and constant term and their difference is \(I z\). Thus
\[
 \prod_j(O_j-E_i)=I E_i,\quad
 k^3 I=(g^3R^3-k^3)g^3W,\quad
 \frac{27}{4}N^3<I<N^6
\]
where the displayed \(k,r\) have native parity, and the final bound is taken in the native ordered chart. For the lower bound each \(x^3-k^3>3k^2\) for integers \(x>k\), giving \(I>9k(r^3-k^3)\) and \(I>27k^3\). For the upper bound replace each positive difference by the larger cube and use \(pqr=kuv\), \(u,v<r\). For grid cubes \(x_{ij}^3=s_i+t_j\), expansion gives
\[
 G_T^6 I=\prod_{i<i'}(s_{i'}-s_i)\prod_{j<j'}(t_{j'}-t_j).
\]
In particular a constant bound on this product **divided by \(G_T^6\)** is equivalent to boundedness of the primitive profiles. Knowing its class modulo sixth powers does not bound its size. [Vandermonde identity, homogeneity and height](../lean/WholeSquareScoreDoubleBranch.lean)

For the chart marking \(E_i,O_j\), write \(C_{ij}\) for its complement. Then
\[
 1/C_{ij}=(E_i^{-1}-O_j^{-1})/(I/P_*^3),\qquad
 \prod_{i,j} C_{ij}=(I/P_*^2)^6 .
\]
The first formula follows by dividing the marked-pivot product by the two unmarked odd cubes, the second by multiplying all nine pivot formulas. At the physical cell \((s,t)\) shared by the marked permutations, \(C_{ij}\) is also
\[
 \frac{\prod_{a\ne s}(s_s-s_a)\prod_{b\ne t}(t_t-t_b)}
 {(\prod_{a\ne s}x_{at}\prod_{b\ne t}x_{sb})^3}.
\]
Multiply the two rectangle complements which share this cell to obtain the expression, pairing the two remaining rows with the two remaining columns. These are indexing conventions by **physical cells**. The different cyclic marking of the existing twist descent should be tracked when comparing classes. The two full cubic discriminants likewise have difference divisible by \(I\): if their common trace and product are \(S,T_0\) and middle coefficients \(b,v\), their discriminant difference divided by \(b-v\) is \(S^2(b+v)-4(b^2+bv+v^2)+18ST_0\). All these identities factor through the six scores. [Cubic discriminant difference](../lean/WholeSquareScoreDoubleBranch.lean) · [Earlier twist descent](WholeSquareTwistMenuDescent.md)

At \(u=v\) put \(a=k^3,\ b=u^3\). The odd signature cubic is \((z-a)(z-b)^2-Iz\) and its discriminant is
\[
 I\{4b(b-a)^3+(a^2-20ab-8b^2)I+4I^2\}.
\]
It is the square of the Vandermonde of \(p^3,q^3,r^3\). A prime dividing \(I\) to odd order must therefore divide \(2u(u^3-k^3)\): otherwise the bracket is a unit. This constrains the square class of the normalized six-gap integer on the tie, with prime support still depending on the unbounded \(u\). [Discriminant and specialization identities](../lean/WholeSquareScoreDoubleBranch.lean)

A second identity determines the class itself from each odd score and yields a finite criterion for bounded \(k^*\). Evaluating the even signature cubic at any odd cube \(s^3\) and setting \(v=u\) gives the exact equality
\[
 I=(1-(k/s)^3)(s^3-u^3)^2\qquad (s=p,q,r).                  \tag{6}
\]
In particular all three factors \(1-(k/s)^3\) represent \([I]\). This identifies the common square class of \(s(s^3-k^3)\) from the earlier quadratic-unit descent with the class of the normalized axial Vandermonde. The previous note already gives the fixed-\(k,D\) case of the following criterion. [Earlier common class and finite integral quartic](WholeSquareBalancedCorner.md) Suppose \([I]\) belongs to a fixed finite set and at least one of the three reduced fractions \(k/s\) has numerator supported on a fixed set of primes \(S\). Put \(x=s/k>1\), an \(S\)-integer. For one of finitely many squarefree \(D>0\) write \(I=D e^2\). Equation (6) gives
\[
 D y^2=x(x^3-1),\qquad y=e x^2/(s^3-u^3).
\]
The right hand side is \(S\)-integral, so \(y\) is integral outside \(S\) and primes of \(D\). The quartic has four simple roots and smooth genus-one completion. Siegel gives finitely many such \(x\) on each fixed twist. A single fixed opposite-parity ratio on the tie then gives finitely many complete grids, as above. Bounded \(k^*\) guarantees the numerator-support hypothesis. The same proof allows \(k^*\) to vary through integers supported on \(S\), or even arbitrary \(k^*\) when one reduced numerator has the stated support. Thus a bounded-identity sequence escaping on the exact tie must have unbounded squarefree part of the normalized six-gap integer. [Opposite pivot and quartic twist](../lean/WholeSquareScoreDoubleBranch.lean) · [Siegel's theorem on integral points](https://doi.org/10.1007/978-0-387-09494-6)

## Unbounded primitive controls on the score variety

For an integer \(m\ge2\) take the smooth plane cubic with variables \((p:q:k)\)
\[
 (m^3-1)p^3+7q^3=(8m^3-1)k^3,
 \qquad (k,u,v;p,q,r)=(k,mp,2q;p,q,2mk).                    \tag{4}
\]
It has rational sections \((p/k,q/k)=(2,1),(1,m)\). The second can serve as origin. At \(m=2\), \(p^3+q^3=9k^3\) maps to \(Y^2=X^3-34992\) by \(X=108k/(p+q),\,Y=324(p-q)/(p+q)\). The two sections give opposite points. At \(P=(36,-108)\) the tangent and chord give \(2P=(252,3996)\), \(3P=(73,-595)\). If \(P\) were torsion, so would be \(3P\); its nonzero ordinate is divisible by 5 while \(4\cdot0^3+27(-34992)^2\) is a 5-unit, contrary to Nagell–Lutz. Thus the difference of the two sections, \(2P\) up to sign, is nontorsion in this fibre. For \(1\le n\le12\) the vanishing locus of \(n\) times the section difference is closed on the smooth base and misses \(m=2\), hence finite. Mazur's torsion theorem shows that all but finitely many integer \(m\) have a nontorsion difference. The real cubic is connected: the affine real curve is the graph of a continuous cubic root over the whole real axis, with one real point at infinity. Its real Lie group is a circle, so the rational points are dense. [Control identity and Mordell coordinates](../lean/WholeSquareScoreDoubleBranch.lean) · [Mazur](https://doi.org/10.1007/BF02388639) · [Elliptic-curve group law and Nagell–Lutz](https://doi.org/10.1007/978-0-387-09494-6)

At \(mp=2q\), \((p/k)^3=8(8m^3-1)/(15m^3-8)\in(1,8)\). Near this point on the side \(mp<2q\), the strict ordering holds: \(1<p/k<2,\ p\le q<mp,\ q<mk\), also for \(m=2\). Choose infinitely many rational points in an arbitrarily short such interval. Their representatives with positive integer \(k\) and \(\gcd(k,p,q)=1\) give primitive sextuples since \(k,p,q\) themselves occur. The denominators \(k\) are unbounded on each fixed interval with bounded coordinates. Moreover all three pairwise gcds of \(k,p,q\) are bounded in terms of \(m\): in each case their cube divides the coefficient of the third variable, which is coprime to this gcd. In any chart \(g\mid\gcd(r,p'q')\), where \(p',q',r\) on the opposite parity consist of one multiple of each of \(k,p,q\), with multipliers dividing \(2m\). Thus every chart gcd stays bounded at fixed \(m\), and every \(Q\) grows with \(k\). Choosing \(k\) sufficiently large in shrinking one-sided intervals as \(m\to\infty\) gives
\[
 v/u\to1,\qquad q/p\sim m/2\to\infty,\qquad
 \min_{\rm charts}k\to\infty,\qquad \min_{\rm charts}Q\to\infty .
\]
This construction satisfies both exact branch equations, their cube and congruence conditions and every product identity above.

There is a positive ordered real lift with the explicit labels
\[
 x=\begin{pmatrix}a&b&c\\d&e&f\\h&i&z\end{pmatrix},\qquad
 (k,u,v;p,q,r)\ \propto\ (aez,bfh,cdi;bdz,afi,ceh).
\]
The four anchored ratios are \(k/p,q/v,q/u,k/r\). They satisfy the determinant and the strict ordered chamber of the torus quotient: \(k/r<\min(q/v,q/u)\le\max(q/v,q/u)<k/p\), by (4). The real lifting theorem applies. A rational lift with these labels would have \(af/(dc)=q/v=1/2\), so genus four gives finitely many projective rectangles \((a,c,d,f)\), hence finitely many \(c/a\). But \(az/(ch)=k/r=1/(2m)>a/c\), since \(z>h\). This forces \(2m<c/a\) and excludes all sufficiently large \(m\) for this labelling.

Even when the order labels of the two cycles or the adjacent swaps may be interchanged, at fixed \(m\) the two distinct pairs \((q,v)\) and \((k,r)\) give two separate fixed rectangle ratios. The existing two-rectangle theorem gives only finitely many rational complete grids for each labelling. One may discard these finitely many points when choosing a sequence in (4). For the displayed labelling the two fixed rectangles share the top edge in columns 0 and 2. Two genus-four lists determine these columns up to scale. The three remaining cubed cells have the form \(t+s_i\) for distinct fixed \(s_i\); adjoining the three cube roots ramifies at their three separate zeros and at infinity, with index three. The connected cover has degree 27 and genus ten. Thus the contrast between the primitive score equations and the rational nine-root condition already occurs with profiles that pass the real ordering test. These controls have varying \(k\) and approach the tie without asserting an infinite family on the tie. [Real lifting theorem](WholeSquareRectangleTorus.md) · [Two fixed rectangle ratios](../lean/WholeSquareTwoRectangleLines.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

## The additional nine-root condition on the exact diagonal

Normalize \(x_{00}=1\), let \(d_i=x_{i0}/x_{0i}\), and put \(t=1-x_{10}^{-3}\). Equality of the two cycles is equivalent to \(d_jx_{ij}=d_ix_{ji}\) for all \(i,j\): the axial and diagonal equalities are automatic, and the remaining equality is precisely the tie. Cubing and using additivity gives
\[
 (d_j^3-1)(x_{i0}^3-1)=(d_i^3-1)(x_{j0}^3-1).
\]
Consequently the **same** rational parameter \(K\) works on all cells:
\[
 K=\frac{1-x_{0j}^{-3}}{1-x_{j0}^{-3}}=\frac{L_{11}}{t^2}
 \quad (j=1,2),\qquad
 (1-K)(d_jx_{ij})^3=(d_i d_j)^3-K,\quad d_0=1.               \tag{5}
\]
Here \(L_{11}=1-(x_{00}x_{11}/(x_{01}x_{10}))^3\). On distinct ordered grids \(K>0,\ K\ne1\); \(K=1\) would identify the two off-diagonal axial roots. Conversely take nonzero rational \(d_i\), \(d_0=1,\ K\ne1\). If the six values \(((d_i d_j)^3-K)/(1-K)\), \(0\le i\le j\le2\), have rational cube roots \(y_{ij}=y_{ji}\), put \(x_{ij}=y_{ij}/d_j\). Then \(x_{00}=1\), all rectangles are additive in cube coordinates, and both cycles are equal. Impose order, positivity and pairwise distinctness for the eligible chamber, and clear the common denominators. Thus (5) is a necessary and sufficient **rational** lift model on the tie. At fixed \(K\ne0,1\), the diagonal equations put each \(d_i\) on the fixed genus-four curve \((1-K)y^3=d^6-K\). There are finitely many \(d_i\) by Faltings and at most one grid for each pair \((d_1,d_2)\). For the inner adjacent swap \(s\), equations (5) and (6) give \(I=K\{t(s^3-u^3)\}^2\). Thus \([K]_2=[I]_2=[L_{11}]_2\) already belongs to the scores, while the rational representative \(K\) specifies lift data through \(t\). The Siegel criterion above applies directly to a finite menu of physical marker square classes. [Kernel-checked symmetry, both implications and finite-menu reduction](../lean/WholeSquareScoreDoubleBranch.lean)

There is an archimedean cost in this moving marker. Restore the original absolute integral scale and let \(a=x_{00}\), \(b=x_{01}\), \(d=x_{10}\), \(m_0=\min(b,d)<M_0=\max(b,d)\), and let \(s=T_{(01)}/G_T\), either \(p\) or \(q\). At the outer rectangle on indices 0 and 2 the two axial complements \(U=1-(a/x_{02})^3,\ V=1-(a/x_{20})^3\) are in \((0,1)\). Their product is \(L_0=1-(k/r)^3\) and \(U/V=K\). Consequently
\[
 L_0<K<1/L_0,\quad L_0<1/K<1/L_0,\qquad
 |K-1|,\ |1/K-1|<k^3/(r^3-k^3).
\]
Both \(K\) and \(1/K\) belong to \((L_0,1/L_0)\), so for \(K=A/B\) reduced the positive integers \(A,B\) both exceed \((r/k)^3-1\). The inner pair has the same marker and obeys
\(a^3(m_0^{-3}-M_0^{-3})=|K-1|(1-(a/d)^3)<k^3/(r^3-k^3)\).
Also \((k/s)^3=a^3x_{11}^3/(m_0M_0)^3\), with \(x_{11}^3=b^3+d^3-a^3<2M_0^3\). Combining the inequalities gives
\[
 (r^3-k^3)(1-(m_0/M_0)^3)<2s^3,\qquad
 r^3-k^3<2s^3(1+m_0),\qquad k(r^3-k^3)<6a s^4 .
\]
For the last two estimates use \(M_0\ge m_0+1\), \(m_0<2as/k\), and \(k\le as\). In particular \(s/r\le q/r<k/p\) since \(pqr=kuv\) and \(u,v<r\). Thus along a possible exact-tie escape with bounded \(k\) and \(p\to\infty\), the two inner roots must approach one another relatively even for unbounded \(q/p\). The bound involves their absolute scale; integral roots can have arbitrarily small nonzero relative differences. [Marker interval and inner-gap calculation](../lean/WholeSquareScoreDoubleBranch.lean) · [Earlier physical scale inequalities](WholeSquarePhysicalTransversalBridge.md)

Finite-prime support on \(1-C\) also cannot follow from local diagonal lifting alone. In (5) take \(K=3,\ (d_i^3)=(1,2,s)\), \(s=9/5+h\). For any prime \(\ell>5\), \(\ell\equiv2\bmod3\), and \(h=\ell^n,\ n\ge1\), the \(d_i^3\) and all six right-hand cube values are \(\ell\)-adic units. Reduction at \(h=0\) gives the six numerators \(1-3,2-3,9/5-3,4-3,18/5-3,81/25-3\), all units. Cubing is bijective on these units by Hensel, giving all nine local rational roots. With the above labelling \(z_0=(r/u)^3=(3-s)/(2s-3)\), whence
\[
 1-C=z_0(2-z_0)=\frac{25h(6-5h)}{(3+10h)^2},\qquad v_\ell(1-C)=n .
\]
This allows arbitrary new support and arbitrary depth, even at fixed rational \(K\) locally. It makes no claim of global rational lifts of these local examples. [Exact rational identity](../lean/WholeSquareScoreDoubleBranch.lean)

The square class in (6) can itself pick up a new prime while every root is a unit. Set \(d=(1,2,3)\), fix \(\ell>5\), \(\ell\equiv2\bmod3\), and take positive integers \(B\equiv1+\ell\bmod\ell^2\), with \(K=1-1/B\). Then \(v_\ell(K)=1\) and \(1-K\) is a unit. Every \(d_i\) and every radicand \(((d_i d_j)^3-K)/(1-K)\) is a unit, hence is a cube in \(\mathbb Z_\ell\). The physical cubed grid is
\[
 \xi_{ij}=\frac{d_i^3-K/d_j^3}{1-K}.
\]
Its six-gap product is
\[
 K^3\left(\frac{7\cdot26\cdot19}{216(1-K)^3}\right)^2 .
\]
Indeed the row differences have numerators \(7,26,19\); each matching column difference gains \(K/(d_i d_j)^3\). All displayed constant factors are units at the indicated primes. Thus \(v_\ell(I)=3\) and all nine roots and six projective scores are units there. The same radicands have positive real roots, the axes strictly increase, and the nine values are distinct: for \(0<K<1\), every entry of one row precedes every entry of the next. Taking \(B\to\infty\) also gives the real marker limit \(K\to1\). This exhibits local and real realizability together, without asserting a rational point on the moving cover. Local primitive cancellation alone cannot supply fixed support for \([I]\).

## Remaining input and verification

The unrestricted global height question remains open here. On the score variety (4) rules out a uniform bound for the minimum of the primitive \((k,Q)\) charts coming from (1), the two branch tests and the nine-root product. On actual grids a uniform menu of some \(C_{ij}\), or a bound on the normalized six-gap integer \(I\), would suffice. On the diagonal a uniform menu of \(K\), or a bound on the fourth-power class specified above, suffices; the pinching estimate instead gives a growing lower bound on the numerator and denominator of the reduced marker fraction. At bounded \(k\) an unbounded actual sequence must still have \(p\to\infty\). At \(v=u\) the earlier strip forces \(p\le u^{1/3+o(1)}\) and hence \(q/p\to\infty\). No fixed Thue equation with bounded right-hand side for that moving family follows from these reductions. [Prior strip and ray descent](WholeSquareBalancedCorner.md) · [Rational four-cube lift on moving fibres](WholeSquareFibreArithmetic.md)

The Lean module checks (1)–(2) in both directions with the sign and cube inputs, the nine-product identity, the two-point reconstruction and finite-menu reduction, all-chart height and the physical budget, the six-gap polynomial and its bounds, diagonal lift and converse, the marker inequalities, and the algebraic identities for both controls. Kummer theory, genus calculations, Faltings, Siegel, Darmon–Granville, the \(S\)-unit theorem, elliptic specialization via Mazur's torsion bound, real density and the class/height deductions are written arguments. [Module](../lean/WholeSquareScoreDoubleBranch.lean) · [Toolchain pins, source hash and kernel axiom audit](../evidence/WholeSquareScoreDoubleBranch.kernel.log)
