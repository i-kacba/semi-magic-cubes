# The exact global gcd at the four-arm tie

The admissible directed pair \(R=r^3,\ S=s^3\) satisfies \(R,S\ne0,1\), \(R\ne S\), \(1-R=du^3,\ 1-S=ev^3\). Take the fixed class representatives \(d,e\) to be positive cube-free integers. If \(b\ne0\) is the normalized middle root, its equation has the signs
\[
 b^3=R+\frac{(1-R)^2}{S-R},\qquad
 (1-b^3)(R-S)=(1-R)(1-S).
\]
The following calculation works in the aligned order for both the equal cycles and the equal adjacent swaps. [Aligned full lift](WholeSquareMixedCubicTieGeometry.md) · [Lean](../lean/WholeSquareMixedCubicTieContent.lean)

## The single gcd

Use primitive integer coordinates \((A,U,C),(B,V,D)\), with \(r=A/C,\ u=U/C,\ s=B/D,\ v=V/D\) and \(C,D>0\). Then \(C^3-A^3=dU^3,\ D^3-B^3=eV^3\). Put
\[
 \Delta=A^3D^3-B^3C^3,\qquad
 Q=C^3D^3-2A^3D^3+A^3B^3.
\]
Thus \(R-S=\Delta/(CD)^3,\ b^3=-Q/\Delta\), and \(Q+\Delta=de(UV)^3\). The reduced denominator of \(b^3\) is the cube of the reduced denominator of \(b\). Consequently
\[
 |\Delta|=\gcd(|\Delta|,de|UV|^3)\operatorname{den}(b)^3.
\]
This exact identity includes the primes of the marked coefficients and the prime three.

Extract \(M=\gcd(|U|,|V|)>0,\ U=MU_0,\ V=MV_0\). Then
\[
 N=e(CV_0)^3-d(DU_0)^3,\qquad \Delta=M^3N,\qquad
 \boxed{\,|N|=G\operatorname{den}(b)^3,\quad G=\gcd(|N|,de M^3)\,}.
\]
Initially the second argument of the reduced gcd is \(de M^3|U_0V_0|^3\). If a prime divides \(U_0\), it divides neither \(C\) nor \(V_0\): the first follows from primitive Fermat coordinates, and the second from taking out \(M\). The \(p\)-order of \(N\) is then exactly that of \(e\), because \(e\) is cube-free and the other term has order at least three. Likewise, at a prime of \(V_0\) the order is exactly that of \(d\). The extra factors \(U_0,V_0\) therefore leave the gcd unchanged. This argument also applies at primes of \(de\).

In \(\mathbb Q^\times/\mathbb Q^{\times 3}\) one has \([R-S]=[G]\). Write \(\operatorname{cf}_3(G)=\prod_p p^{\nu_p(G)\bmod3}\) for its positive cube-free representative. In projective logarithmic heights,
\[
 \log\operatorname{cf}_3(G)\le\log G\le \log(de)+3\log M
 \le \log(de)+3\min(h(A:U:C),h(B:V:D)).
\]
This upper estimate still depends on the moving heights. A finite prime support for the nonzero residues of \(G\) suffices for a finite menu, since every retained exponent is at most two. [Global and normalized denominator formulas](../lean/WholeSquareMixedCubicTieContent.lean)

## Which exceptional intersections contribute

At \(p\nmid 3de\), a nonzero residue of \(\nu_p(G)\bmod3\) requires \(p\mid\Delta\) and \(p\mid UV\). If \(p\mid U\), then \(A,C\) are units. The condition \(p\mid\Delta\) forces \(D\) to be a unit and \(S\equiv R\equiv1\), so \(p\mid V\). The other implication follows by exchanging the factors. Thus every contributing prime specializes to the product of the two flex divisors over \(R=S=1\). With a flex as origin, each of these flex points is three-torsion. In the other simultaneous branch reductions \((0,0)\), \((\infty,\infty)\), \((0,\infty)\), respectively \(Q,Q,\Delta\) are units. They do not contribute.

At a contributing prime, \(\nu_p(1-R)=3\nu_p(U)\) and \(\nu_p(1-S)=3\nu_p(V)\). Unequal depths give \(R-S\) the smaller of these two cubical orders. For equal depths \(m=\nu_p(U)=\nu_p(V)\), write \(\nu_p(R-S)=3m+k\). Then \(k\ge0\), and the good-prime exponent of \(G\) is \(\min(k,3m)\). When \(k>3m\), \(1-b^3\) has negative order \(3m-k\), and the same is true of \(b^3\), forcing \(k\equiv0\pmod3\). The endpoints \(k=0,3m\) also have residue zero. Thus a nonzero residue requires
\[
 m\ge1,\qquad 0<k<3m,\qquad 3\nmid k .
\]
At these primes \(\nu_p(b)=0,\ \nu_p(1-T)=k,\ \nu_p(L)=3m-k\), by the reconstruction formulas. The marked coefficients must also have cubically equal residue classes at \(p\), since cancellation requires \(d(U/C)^3\) and \(e(V/D)^3\) to have the same leading coefficient. [Valuation implications in Lean](../lean/WholeSquareMixedCubicTieContent.lean)

Here is the assignment to divisors of the resolution. After an unramified extension at such a prime, use \(1-R=x^3,\ 1-S=y^3\) at the flex pair. The first blowup has exceptional \(E_0\). Along the direction \(w=y/x\equiv\zeta^i\), take \(t=1-w^3\), so \(\nu_p(x)=m\), \(\nu_p(t)=k\). The two branch equations after removing the common factor \(x^3\) are \(t\) and \(t+x^3w^3\). Three more blowups use \(t/x,\ t/x^2,\ t/x^3\) respectively. Denote the strict exceptional curves of these blowups by \(E_{i,1},E_{i,2},E_{i,3}\). The orders of \(R-S\) along \(E_0,E_{i,1},E_{i,2},E_{i,3}\) are \(3,4,5,6\). The branch ratio \(b^3\) has order zero along each of these exceptional components.

For \(0\le k\le3m\) the local intersection multiplicities of the section with the strict \(E_{i,1},E_{i,2}\) are
\[
 \lambda_1=\min(k,(2m-k)_+),\qquad
 \lambda_2=\min((k-m)_+,(3m-k)_+).
\]
Indeed for \(0<k<m\) the section meets \(E_0\) and \(E_{i,1}\), with depths \(m-k,k\) in the chart \(t,x/t\). For \(m<k<2m\) it meets \(E_{i,1},E_{i,2}\) at depths \(2m-k,k-m\) by using \(t/x\) in place of \(t\). For \(2m<k<3m\) it meets \(E_{i,2},E_{i,3}\) at depths \(3m-k,k-2m\). At the common endpoints only the indicated exceptional at its full depth remains. The other directions and unequal-depth cases give both \(\lambda_i=0\). If \(k>3m\), the section approaches the strict pole from \(E_{i,3}\), and its strict-pole contribution is divisible by three.

The retained good-prime exponent is exactly \((\lambda_1+2\lambda_2)\bmod3\). The only exceptional divisors that enter are the first two of the three later blowups in each of the three directions at each of the nine flex pairs over \((1,1)\). A uniform bound on the sum of their local intersection heights after this weighted reduction modulo three would supply the missing menu. The full heights of these two sets of exceptional divisors would be a sufficient, stronger input. [Blowup charts](WholeSquareMixedCubicTieGeometry.md#general-type-and-the-pencil-obstruction) · [Checked weights modulo three](../lean/WholeSquareMixedCubicTieContent.lean)

## What the four axial roots add

Let \(a_1,a_2,c_1,c_2\) be the four roots with cubes \(1-X,\ 1-TX,\ 1-Z,\ 1-TZ\), where \(XZ=L\). Their two signed differences give the exact identity
\[
 (a_2^3-a_1^3)(c_2^3-c_1^3)
   =(1-T)^2L
   =\left(\frac{b^2}{r}\right)^3(R-S).
\]
The signed physical gaps \(g(TX)-g(X),g(TZ)-g(Z)\) differ from these differences only by cube factors, including the sign. Thus the product of the two gaps on the complementary card has precisely the class of \(G\). The class of \(L\) is \([d]^2/[G]\), so a finite menu for \(G\) modulo cubes also marks one card of the unmarked block and completes a band by the existing rank-one rule. [Physical gap and fifth-card reduction](WholeSquareMixedCubicStars.md#the-exact-axis-condition-and-the-remaining-cube-equations) · [Exact product in Lean](../lean/WholeSquareMixedCubicTieContent.lean)

The four axial cubics allow all the good-prime exceptional residues in the stated window. Fix \(p\nmid3de\) where \(d/e\) is a local cube, choose \(m\ge1,\ 0<k<3m\), and take \(a=dp^{3m},\ t=p^k,\ R=1-a,\ S=1-a(1+t)\) over \(\mathbb Q_p\). Hensel gives the two marked cubic roots and the two auxiliary roots, using \(u=p^m\) and \(v=p^m(d/e)^{1/3}(1+t)^{1/3}\). The remaining quantities are
\[
 T=(1-a)(1+t),\qquad L=\frac{a}{(1-a)t},\qquad b^3=1-a-a/t .
\]
In particular \(T,b^3\in1+p\mathbb Z_p\). Set \(X=-p^{-3}\) and \(Z=L/X\). The two first radicands are \(p^{-3}(1+p^3)\) and \(p^{-3}(T+p^3)\). The other two lie in \(1+p\mathbb Z_p\). They all have cube roots. When \(3m-k\ge2\), the choice \(X=p\) makes all four radicands principal units. The equality of the transversals, both prescribed classes, the middle cube, and all four axial cubes thus coexist locally with arbitrary \(k\) in the window. All primes \(p\equiv2\pmod3\) outside the fixed support qualify. These conditions persist under small local perturbations. Weak approximation on the rational parameters \(R,S,X\) imposes them at finitely many chosen primes alongside either strictly ordered real chamber from the existing real controls. The construction certifies local roots at those places.

The gcd formula isolates the exact arithmetic bound needed for the paired four-arm case. The height estimate and the full local lifts leave the weighted exceptional contribution undetermined for genuine rational grids. A uniform bound for that contribution, or a finite fixed set of primes containing it, would close this case without Bombieri–Lang. The pinned Lean module checks the identities, denominator reduction, valuation window, gap product and congruence weights. The geometric interpretation of the weights and the local lifting argument use the blowup charts and Hensel's lemma in the written proof. [Lean](../lean/WholeSquareMixedCubicTieContent.lean) · [Pinned kernel log](../evidence/WholeSquareMixedCubicTieContent.kernel.log)
