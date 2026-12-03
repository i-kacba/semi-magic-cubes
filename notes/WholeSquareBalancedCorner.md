# The balanced corner of the primitive transversal coordinates

Write \(G_T=\gcd_\sigma T_\sigma\) for the gcd of the six transversal products of the nine positive integral roots. Throughout this note \(k=T_{\rm id}/G_T=k^*\), \(u\le v\) are the two cycles divided by \(G_T\), \(p\le q\) the two adjacent swaps, and \(r\) the reverse. For each fixed \(K,\epsilon>0\), only finitely many primitive grids satisfy
\[
 k\le K,\qquad (1+v-u)^2 u^{1+\epsilon}\le p^3 .
\]
This covers a variable-width neighbourhood of \(v=u\). If \(q\le Jp\) and \(k\le K\), then outside a finite set \(1+v-u\gg_{K,J,\eta}u^{1/4-\eta}\) for every \(\eta>0\). On each exact positive rational ray \(v/u=n/m\), the sextuples with bounded \(k,q/p\) form an effectively enumerable finite set. The first finiteness result uses Schmidt and Faltings and supplies no numerical height bound. [Real estimates](../lean/WholeSquareBalancedApprox.lean) · [Exceptional planes](../lean/WholeSquareBalancedSubspace.lean) · [Grid transfer](../lean/WholeSquareBalancedGrid.lean) · [Rational-ray descent](../lean/WholeSquareBalancedRay.lean)

## What primitivity cancels

Let \(G\) be the gcd of the eighteen opposite-cell products, \(P\) the product of the six shared row and column widths and \(c_{ij}\) the residual cell factors. The exact identities are
\[
 T_\sigma=G^2P\prod_i c_{i,\sigma(i)},\qquad G_T=G^2P E,\qquad
 E=\gcd_\sigma\prod_i c_{i,\sigma(i)} .
\]
The earlier identity score \(T_{\rm id}/G^2\) equals \(PEk\). The nine-chart calculation further identifies \(E=\prod_{ij}\Gamma_{ij}\). The primitive scores are coprime as a sextuple. Since the cube-sum and product equations are homogeneous, all earlier integer Runge estimates apply again at this normalization, including \(u\le (100\cdot24^8+1)\max(k,ku-pq)^{96}\). In the balanced corner \(ku-pq=ku(1-v/r)\) can be of order \(u\) at fixed \(k\). [Primitive normalization](../lean/WholeSquareBalancedPrimitive.lean) · [Six widths and nine residual charts](WholeSquarePrimitiveTransversalCharts.md) · [Previous pole and finite-place analysis](WholeSquareHesseCusp.md)

The difference between the normalizations is visible even on the nine local cube roots. At a prime \(\ell>3\), \(\ell\equiv2\bmod3\), away from \(1,9,10,12\), take a corner with roots \(\ell^h(1,10;9,12)\). The cubed rectangle closes because \(1^3+12^3=10^3+9^3\). Assign the exterior cube values at \((0,2),(2,0)\) to be \(1,8\) and complete the array additively. The five outside entries are units in cube coordinates, with the far corner congruent to \(9\). Every such unit has a unique cube root in \(\mathbb Z_\ell\). Each row and column contains a unit and two exterior units are in opposite positions. Thus \(G,P\) are units. Every matching hits the corner and some hit it only once. Relabel columns to make the identity one of the latter. The valuations of \(E,T_{\rm id}/G^2,k\) are \(h,h,0\). This is a local model for cancellation and asserts no positive rational grid.

## Two linear forms on the balanced strip

The ordered scores satisfy
\[
 0<k<p\le q<u\le v<r,\quad kuv=pqr,\quad
 k^3+u^3+v^3=p^3+q^3+r^3.
\]
Write \(\alpha=\sqrt[3]2,\ S=u+v,\ h=v-u,\ M=1+h,\ t=r/\alpha,\ \delta=p^3+q^3-k^3\). Set \(L=t-S/2\), \(W=t+\alpha pq/k-S\). Two exact identities give different orders of approximation,
\[
 8(t^3-(S/2)^3)=3Sh^2-4\delta,\qquad
 tW=(t-u)(t-v)=L^2-h^2/4.
\]
If \(v\le2u,\ \theta\ge1,\ \theta M^2u\le p^3\), then
\[
 \theta M^2|L|\le 4k^3,\qquad \theta S|LW|\le420k^9 .
\]
Indeed \(p^2\le pq<ku\), giving \(\theta^2M^4\le k^3u\). Also \(\theta M^2\delta\le 2k^3u^2\) since \(p^3q^3<(ku)^3\). The cubic identity gives \(|L|u^2\le 2uh^2+\delta\). For the second estimate, \(t\ge u/2,\ S\le3u\), so \(S|W|\le 6(L^2+h^2)\). These inequalities give both displayed constants. [Kernel proof](../lean/WholeSquareBalancedApprox.lean)

Fix \(k\) and put \(\theta=u^\epsilon\) on the claimed strip. The bound on \(M^4\) forces \(v\le2u\) for large \(u\), even if this condition was not assumed. The integer vector \((S,r,pq)\) has max-norm \(\asymp_k u\) since \(r<2v\) and \(pq<ku\). The forms \(S,L,W\) are independent with real algebraic coefficients, their matrix being triangular with diagonal \(1,1/\alpha,\alpha/k\). Their absolute product is \(O_k(u^{-\epsilon})\). The ordinary archimedean Subspace Theorem puts these vectors in finitely many proper rational planes, absorbing the constant with exponent \(\epsilon/2\) and adding the finitely many small vectors. It applies to arbitrary integer vectors here. Dividing by a positive common factor only decreases the product and compares to a smaller norm, and every plane is homogeneous. [Schmidt, *Norm form equations*](https://doi.org/10.2307/1970824)

For a plane \(AS+Br+C pq=0\) the exact equation becomes
\[
 0=(S/2)(2A+B\alpha+Ck/\alpha)+(B\alpha-Ck/\alpha)L+(Ck/\alpha)W.
\]
The first coefficient is nonzero for every nonzero rational normal by the degree of \(\sqrt[3]2\). The two errors are bounded in terms of \(k\) alone. For instance \(h^2\le k^2u,\ t\ge u/2\), and \(|L|\le4k^3\) give \(|W|\le32k^6+2k^2\). Consequently each exceptional plane bounds \(S\). Bounded \(u\) bounds all six coordinates by \(r<2u^2\). The established genus-82 fixed-projective-sextuple theorem then gives only finitely many primitive grids. This last step also handles permutations lost when sorting the two pairs. Lean states the standard finite-plane input as \(\mathrm{PlaneCover}\), with \(\theta^N\ge u\), and the fixed-fibre input as \(\mathrm{TransversalFinite}\). Taking \(1/N\le\epsilon\) gives the advertised strip. Finally \(pq=kuv/r>ku/2\). If \(q\le Jp\) then \(p^3>(ku/(2J))^{3/2}\), yielding the stated \(1/4-\eta\) separation. [Plane elimination](../lean/WholeSquareBalancedSubspace.lean) · [Primitive fibre theorem](../lean/WholeSquareBalancedGrid.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

## Using the gcd of the three approximation coordinates

Write \(g=\gcd(u+v,r,pq)\), \(Q=(u+v)/g,\ H=(v-u)/g\). This gcd can survive the primitive normalization of all six scores. In the window \(v\le2u\), for each \(K,\epsilon>0\) the following two simultaneous inequalities also select only finitely many primitive grids:
\[
  k\le K,\qquad (1+H)^4\le Q^{1-\epsilon},\qquad (1+H)^2Q^{1+\epsilon}\le p^3 .
\]
This test can discard additional near-diagonal points when a large common factor divides the three approximation coordinates. Indeed the earlier cubic identity gives \(|L|/g\ll_k H^2/Q+Q/p^3\), using \(\delta\le2(ku/p)^3\). On this strip the right side is \(O_k(Q^{-\epsilon}/(1+H)^2)\). The second identity gives \(Q|W|/g\le6((L/g)^2+H^2)\). Thus the product of the three forms on the primitive **triple** \((Q,r/g,pq/g)\) is \(O_k(Q^{-\epsilon})\). Their height is comparable to \(Q\); both \(|L|/g,|W|/g\) are bounded, so the same exceptional-plane proof bounds \(Q\).

In fact all six integers have an elementary effective bound from \(k,Q\) alone, valid even outside the balanced window. Put \(R=r/g,\ X=pq/g,\ \Delta=k(Q^3-R^3)-3QXR\). The cubic identity gives \(\Delta g^3=k(p^3+q^3-k^3)>0\). Substituting \(pq=gX\) yields the positive integer divisor
\[
  (\Delta p^3-kX^3)q^3=kX^3(p^3-k^3)>0.
\]
We have \(\Delta p^3<2kX^3\) since \(p\le q\), and the parenthesized positive factor is at least one. Consequently
\[
 p^3<2kX^3,\quad q^3<2k^2X^6,\quad g<2kX^2,\quad
 u+v=gQ<2k^3Q^3 ,
\]
where \(X=pq/g<ku/g<kQ\). Together with \(r<2v\) these give the claimed bound. Also \(kH^2=kQ^2-4XR\), so the reduced denominator \(b\) of \(H\) satisfies \(b^2\mid k\). On \(v=u\), outside finite sets, \(p^3<Q^{1+\epsilon}\) for \(0<\epsilon<1\). The common divisor gains an explicit factor compared with using \(u\) alone. A global bound on \(Q\) is still missing. [Integer divisor and effective height](../lean/WholeSquareBalancedReduced.lean) · [Normalized separation identity](../lean/WholeSquareBalancedApprox.lean) · [Exceptional-plane elimination](../lean/WholeSquareBalancedSubspace.lean)

## Other fixed algebraic directions

There is a four-form version in narrower strips. Fix \(c\ge1\) real algebraic, let \(\rho^3=1+c^3\), \(\rho>0\), and write \(s=u,\ s'=v/c,\ H=|v-cu|,\ z=r/\rho,\ w=(s+c^3s')/(1+c^3)\). In a fixed compact positive ratio window around \(c\) the equations give
\[
 L_c=z-w=O_c(H^2/u+\delta/u^2),\qquad
 W_c=z+\rho pq/(kc)-s-s'=(z-s)(z-s')/z .
\]
Indeed \(z^3=(s^3+c^3s'^3-\delta)/(1+c^3)\). Expand around \(w\). The first-order weighted errors cancel and the quadratic and cubic errors are \(O_c(uH^2)\). Dividing by \(z^2+zw+w^2\gg_c u^2\) proves the estimate. Also \(\delta\le2(ku/p)^3\). Under \((1+H)^3u^{1+\epsilon}\le p^3\), we have \(H\ll_{k}u^{1/6}\), \(L_c=O_{k,c}(H^2/u+u^{-\epsilon}/(1+H)^3)\) and \(W_c=O_{k,c}((1+H)^2/u)\). The four linear forms \(u,v-cu,L_c,W_c\) are independent on \((u,v,r,pq)\). Their product is \(O_{k,c}(u^{-1/6}+u^{-\epsilon})\), since \((1+H)^5/u\ll_k u^{-1/6}\). Any unbounded family in the resulting exceptional planes must have a rational plane containing its limiting direction \([1:c:\rho:kc/\rho]\).

For rational \(c=n/m>0\) in lowest terms, \(\rho\) has degree three by Fermat's theorem at exponent three. The only possible plane is \(v=cu\). There \(L_c=O_{k,c}(u^{-\epsilon})\) and \(zW_c=L_c^2\), so three independent forms on \((u,r,pq)\), namely \(u,L_c,W_c\), have product \(O_{k,c}(u^{-3\epsilon})\). No exceptional rational plane in three coordinates contains the limiting direction. For irrational algebraic \(c\) with \(1,c,\rho,c/\rho\) rationally independent, the four-form argument already gives finiteness of the entire strip. One example is \(c=\sqrt 2\), since the norm of \(1+2\sqrt2\) is \(-7\), a noncube, so \(\rho\) has degree three over \(\mathbb Q(\sqrt2)\). These written extensions have constants depending on the specified direction. The diagonal three-form proof improves the exponent of \(1+H\) from three to two. [Subspace Theorem](https://doi.org/10.2307/1970824)

## Integral descent on an exact rational ray

Let \(u=mU,\ v=nU\) with fixed coprime positive \(m,n\). Take \(t=\gcd(r,U)>0,\ a=r/t,\ b=U/t,\ D=kmn\). The product identity gives \(a\,pq=b^2Dt\), hence \(s=Dt/a\) is a positive integer and \(pq=b^2s\). The cube equation becomes
\[
 t^3 E=p^3+q^3-k^3,\qquad E=(m^3+n^3)b^3-a^3>0.
\]
Primitivity is exactly \(\gcd(k,t,p,q)=1\) since \(\gcd(u,v,r)=t\). Successively removing \(q\) and \(t\) yields
\[
 s^3\big[p^3a^3((m^3+n^3)b^3-a^3)-D^3b^6\big]
 =D^3p^3(p^3-k^3).
\]
The displayed equation together with \(U=bt,\ r=at,\ Dt=as,\ pq=b^2s\) and the score ordering recovers both original equations. It parametrizes the residual **score** family with a varying \(p\); realizing all nine roots is a further condition. [Both directions in Lean](../lean/WholeSquareBalancedRay.lean)

* If \(k,m,n,p\) are fixed, \(s^3\) divides an explicit nonzero integer. For each possible \(s\) the sextic binary form takes a fixed nonzero value. In \((a/b)^3\) it has two nonzero distinct roots since the discriminant is \(p^6(m^3+n^3)^2-4p^3D^3>0\) by \(m^3+n^3\ge2(mn)^{3/2}\) and \(p>k\). Thus it has six distinct linear factors over an algebraic closure. Standard effective binary decomposable-form bounds (or a finite splitting-field unit-equation reduction) enumerate every \(a,b\), including for reducible sextics.
* Independently, the integer gap satisfies \(0<p^3E\le2(kmb)^3\). This follows by multiplying \(t^3E\le2q^3\) by \(p^3\) and cancelling \(t^3\) using \(pq<kmU=kmbt\). Hence for \(\beta=\sqrt[3]{m^3+n^3}\), \(0<\beta-a/b\ll_{k,m,n}p^{-3}\). Two distinct such fractions for the same ray obey \(bb'\gg_{k,m,n}\min(p,p')^3\) by their integer determinant. For fixed \(k,m,n\), Roth's theorem on the algebraic irrational \(\beta\) gives \(p^3\ll_{\eta,k,m,n} b^{2+\eta}\) for every \(\eta>0\); since \(U/s=ab/D\) with \(a\asymp_{m,n} b\), this means \(p^3\ll_{\eta,k,m,n}(U/s)^{1+\eta}\) after changing \(\eta\). This height saving is ineffective and retains the actual reduced denominator. [Numerator bound](../lean/WholeSquareBalancedRay.lean) · [Roth, *Rational approximations to algebraic numbers*](https://doi.org/10.1112/S0025579300000644)
* If \(k,m,n\) and \(q/p\le J\) are bounded with the ray fixed, \(q^2\le Jb^2s\), \(b\le a\), and \(t^3E\le2q^3\). Squaring the last inequality, inserting \(Dt=as\), and cancelling \(b^6s^3\) gives \(s^3 E^2\le4D^6J^3\). This leaves a finite effective menu of cubic Thue equations \((m^3+n^3)b^3-a^3=E\). Their form is irreducible by Fermat at exponent three. The product \(b^2s\) gives all \(p,q\) by factorization, and \(Dt=as\) gives \(t\). [Exact cubic bound](../lean/WholeSquareBalancedRay.lean) · [Baker, binary forms](https://doi.org/10.1098/rsta.1968.0010) · [Evertse–Győry, *Unit Equations in Diophantine Number Theory*](https://doi.org/10.1017/CBO9781316160749)

## Two points on the exact equal-cycle fibre

Put \(P=(p/k)^3,\ Q=(q/k)^3,\ R=(r/k)^3\) and \(X=2P-1,\ Y=2Q-1,\ Z=2R-1\). For \(u=v\) one has \((P+Q+R-1)^2=4PQR\). In particular \((Z-XY)^2=(X^2-1)(Y^2-1)\). The positive branch is forced by \(1<X\le Y<Z\), since \(XY-\sqrt{(X^2-1)(Y^2-1)}\le Y\). The numbers
\[
 U_1=X+\sqrt{X^2-1},\quad U_2=Y+\sqrt{Y^2-1},\quad
 U_3=Z+\sqrt{Z^2-1}=U_1U_2
\]
belong to one real quadratic field and have norm one. The field is genuinely quadratic even at general \(k\). A square discriminant would make \(1-(k/p)^3\) a rational square, yielding a point of \(y^2=x^3+1\) with \(-1<x<0\), excluded by its known rational points. [Rank-zero curve 36a1](multiplicative_normalization.md) · [Cayley identity at unit identity](../lean/WholeSquareBalancedTrace.lean)

There is at most one rational cube on the two sheets at fixed \(k,p,q\). Viewing the equation as a monic quadratic in \(R\), the product of the roots is \((P+Q-1)^2\). In unscaled variables the other candidate would satisfy \((rr')^3=A^2\), \(A=p^3+q^3-k^3=2u^3-r^3>0\). Then \(A=(A/(rr'))^3\) is a rational cube. Together with \(u^3,r^3\) this gives a nonconstant rational cubic arithmetic progression. The same proof applies to the reflections in either of the other odd scores. In particular \(p=q\) is impossible on \(u=v\) for every positive \(k\), since the second root at \(P=Q\) is \(R'=1\). [Exclusion of a second cube](../lean/WholeSquareBalancedTrace.lean) · [Rational cube progressions](../lean/CubeProgressions.lean)

The finite places matter here. For any prime \(\ell\mid k\), at least one of \(p,q,r\) is an \(\ell\)-unit. Otherwise \(2u^3\) is divisible by \(\ell^3\), forcing \(\ell\mid u\) even at 2, contrary to primitivity. At that unit score \(d\), the trace \(4(d/k)^3-2\) has negative valuation \(v_\ell(4)-3v_\ell(k)\). Hence \(\ell\) splits in the common quadratic field. At a nonsplit place the two inverse conjugates would have equal valuation, hence zero. Away from the prime divisors of \(k\) all three traces are integral, so the three numbers are norm-one units there. For \(2\mid k\), the absolute valuations of nonunit elements at either split place are all \(1\bmod3\), because a nonintegral trace has depth \(3(v_2(k)-v_2(d))-2\). Since the third signed valuation is the sum of the first two, all three cannot be nonzero. The two nonzero depths coincide, two of the three scores are odd and the third is divisible by \(2^{v_2(k)}\). These restrictions leave split finite places for \(k>1\).

A common squarefree integer \(D>1\) represents the square class of \(d(d^3-k^3)\) for each \(d=p,q,r\), since \(X_d^2-1=4d^2\cdot d(d^3-k^3)/k^6\). Thus every score satisfies \(D y_d^2=d(d^3-k^3)\) with integral \(y_d\). For fixed \(k,D\) this is a fixed nonsingular quartic of genus one, so Siegel gives finitely many integral \(d\). Equivalently, on any unbounded sequence at bounded \(k\) the primes of this *common* square class must escape every fixed finite set. Every odd prime ramifying in this quadratic field and prime to \(k\) has all three norm-one residues equal to signs, since conjugation fixes the residue field. Multiplication of the signs leaves exactly two possibilities. Either all three cubes \(d^3\) are \(k^3\bmod\ell\), or exactly two scores vanish and the remaining cube is \(k^3\bmod\ell\). [Square-class product](../lean/WholeSquareBalancedTrace.lean)

At \(k=1\) there are no finite denominators. The positive real values of norm-one quadratic units form a discrete subgroup of \(\mathbb R_{>0}\), since trace takes integer values and bounds the units in a bounded interval away from zero. The subgroup generated by \(U_1,U_2\) is cyclic. For its generator \(w>1\) write \(U_1=w^i,\ U_2=w^j,\ U_3=w^{i+j}\), with \(i,j>0,\ (i,j)=1\). For \(n=i,j,i+j\) and its score \(d_n=p,q,r\), respectively,
\[
 \operatorname{Tr}(w^n)+2=4d_n^3 .
\]
This gives several restrictions independent of \(q/p\).

* If \(3\mid n\), write \(l=\operatorname{Tr}(w^{n/3})>2\). Then \(4d_n^3=(l+2)(l-1)^2\). Write \(a/b=d_n/(l-1)\) in lowest terms. Then \((4a^3-b^3)(l-1)=3b^3\), and \(0<4a^3-b^3\mid12\). This is a finite effective list of irreducible binary cubic Thue equations.
* If \(4\mid n\), let \(l=\operatorname{Tr}(w^{n/4})>2\). Then \(4d_n^3=(l^2-2)^2\), so \(d_n=x^2\) for an integer \(x>0\) and \((2l)^2=(2x)^3+8\). Integral points of this fixed Mordell curve are effectively bounded. In both cases \(p\le d_n\) is bounded and the preceding sextic reduction bounds all six scores.
* If an odd prime \(\ell\ge5\) divides \(n\), then \(4d_n^3=T_\ell(l)+2\) with \(l=\operatorname{Tr}(w^{n/\ell})\), \(T_0=2,T_1=X,T_{j+2}=XT_{j+1}-T_j\). From \(T_\ell(y+y^{-1})+2=y^{-\ell}(y^\ell+1)^2\), the polynomial has a simple root at \(-2\) and \((\ell-1)/2\) other distinct double roots. Infinity also branches on the degree-three cover because \(3\nmid\ell\). Riemann–Hurwitz gives genus \((\ell-1)/2\). For each fixed such prime Faltings bounds the menu of rational \(l,d_n\), then the sextic applies. [Elementary trace identities and Thue divisor](../lean/WholeSquareBalancedTrace.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432)

There is a further restriction on the generator itself. For the two odd indices \(m,n\) among \(i,j,i+j\), set \(S_n=w^{(1-n)/2}(w^n+1)/(w+1)\). It is an algebraic integer fixed by conjugation, hence an integer. The two values \(S_m,S_n\) are coprime. Modulo a prime ideal above a common prime, if \(w\ne-1\), one would have \(w^m=w^n=-1\); coprimality and oddness give \(w=-1\) (in characteristic two, \(w=1=-1\)). At \(w=-1\) the alternating geometric sum reduces to \(\pm n\) or \(\pm m\), again impossible. Since \(d_n^3=((\operatorname{Tr}(w)+2)/4)S_n^2\), prime valuations give \((\operatorname{Tr}(w)+2)/4=a^3\) for a positive rational \(a\). Its cube denominator divides four, so \(a\) is an integer. If the unique even index were two, \(4d_2^3=(\operatorname{Tr}w)^2\) would give \(\operatorname{Tr}(w)/2=b^3\) for a positive integer \(b\), hence \(1+b^3=2a^3\), impossible since \(w>1\). Also \(|i-j|=1\) would make the forbidden reflected score a cube by the generator formula. Thus the even index exceeds two and the two indices cannot be consecutive. [Cubic progression theorem](../lean/CubeProgressions.lean)

## Residual family and verification

For a hypothetical unbounded sequence of primitive grids with \(k\le K\), the bounded nonidentity-coordinate theorem forces \(p\to\infty\). On \(v=u\), the strip theorem gives \(p\le u^{1/3+o(1)}\), and \(pq>ku/2\) then forces unbounded \(q/p\). Every exact rational slope still subject to the ray descent must allow the growing coefficient \(p\) in the sextic, and congruence and divisibility at the nine roots remain necessary for any lift. At \(k=1,\ v=u\), outside finite sets, the unique even index is \(2\bmod4\) and the least odd prime dividing \(ij(i+j)\) escapes every fixed finite list. These are restrictions on possible sequences, not constructions of score sextuples or grids. The estimates leave the wider balanced region, including approaches to slope one slower than the displayed strip, and do not give a global height cutoff. [Bounded nonidentity coordinates](WholeSquareProjectiveTransversalFiniteness.md)

The Lean files check primitive cancellation, the two real identities and their explicit product bound, rational-plane elimination, the finite-union lift conditional on the two named theorem inputs, integral ray decomposition and reconstruction, the integer divisor and height bound at fixed reduced triple, the Vieta exclusion and the triple- and fourfold-trace identities. The strengthened strip with variable gcd, general-direction estimates, quadratic-unit reduction, genus calculation and applications of effective Diophantine bounds are written proofs. [Source hashes, toolchain pins and kernel axiom audit](../evidence/WholeSquareBalancedCorner.kernel.log)
