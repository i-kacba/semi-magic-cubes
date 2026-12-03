# An integer certificate for the outer-slope height

Write the primitive integral corners of a sorted positive perimeter as \((A,A+u;C,C+v)\), and let \(M=C+v\). The four ordinary slopes are \(s_0=p/q,\ s_2=r/n,\ t_0=a/b,\ t_2=c/d\), with positive denominators and \(0<s_2<s_0<1,\ 0<t_2<t_0<1\). These strict inequalities hold for actual sorted positive additive cube grids. Put

\[
\begin{aligned}
K_1 &=r q^3(r-n)(r^2-rn+n^2),&
K_2 &=9q^2n^2(pn-rq),\\
L &=d^3(b-a)^3-b^3(d-c)^3,&
R &=d^3a^3-b^3c^3 .
\end{aligned}
\]

The symbolic certificate is
\[
u\ \big|\ K_1K_2^4L^8R^8,\qquad
4M\ \le\ (qn+4bd+4)\,\lvert K_1K_2^4L^8R^8\rvert.
\]
Every coefficient factor is nonzero under the strict order hypotheses. The divisibility is informative even when the height bound is loose. The calculation uses the three perimeter cubic equations, so the centre may be missing. [Modular certificate](../lean/WholeSquareOuterSlopeCertificate.lean) · [Height theorem](../lean/WholeSquareOuterSlopeCertifiedHeight.lean)

## Integer elimination at the collision

Define \(P(X,T)=3X^2+3XT+T^2\) and \(P_{m,k}(X,T)=3k^2X^2+3kmXT+m^2T^2\). The first two outer cubics are \(uP(A,u)=vP(C,v)\) and
\[
p n^3uP_{p,q}(A,u)=r q^3vP_{r,n}(C,v).
\]
These follow by expanding the two differences of cubes, including the roots obtained by interpolation with the ordinary slopes.

Modulo \(u\) both \(vP(C,v)\) and \(k v P_{r,n}(C,v)\) vanish, with \(k=rq^3\). Put \(W=3nC+(r+n)v\). Two polynomial identities give
\[
\begin{aligned}
P_{r,n}(C,v)-n^2P(C,v)&=(r-n)vW,\\
3n^2P(C,v)-W(W+(n-2r)v)&=(r^2-rn+n^2)v^2 .
\end{aligned}
\]
Multiplying by the indicated factors shows \(u\mid K_1v^4\). For \(g=\gcd(u,v)\), Bézout also gives \(u\mid K_1g^4\), since \(g\) is a multiple of \(v\) modulo \(u\).

Take the combination of the two horizontal equations that cancels the terms with \(vP(C,v)P_{r,n}(C,v)\). Cancelling the remaining factor \(u\) over the integers and then reducing modulo \(g\) gives \(K_2 A^2C^2=0\bmod g\). This division is performed before reduction, because \(u>0\). The vertical cubic becomes
\[
d^3((b-a)A+aC)^3-b^3((d-c)A+cC)^3=0\bmod g.
\]
Thus modulo \(g\), \(LA^3\) is a multiple of \(C\) and \(RC^3\) is a multiple of \(A\). Squaring these relations gives \(K_2 L^2 A^8=K_2 R^2 C^8=0\bmod g\). The primitive corner condition implies that \(A,C\) generate the unit ideal modulo \(g\), as do their eighth powers. Consequently \(g\mid K_2L^2R^2\). Together the two divisibilities prove the displayed certificate. [Polynomial and Bézout identities](../lean/WholeSquareOuterSlopeCertificate.lean)

## Ordinary height from the top span

The outer cube gap equality forces \(v\le u\) for \(0<A<C\). The common first cube-gap ratio is \(\kappa=s_0 P(A,s_0 u)/P(A,u)=s_2 P(C,s_2v)/P(C,v)<s_2\). Since \(s_0(1-s_0)\le 1/4\), expanding the first expression gives
\[
(s_0-s_2)A\le (s_0-\kappa)A\le u/4 .
\]
If \(E=A+t_0(C-A)\) and \(F=A+u+t_2(C+v-A-u)\) are the two vertical midpoints, the vertical cubic gives \(F>E\). Subtracting the two interpolations yields \((t_0-t_2)(C-A)=u-(F-E)-t_2(u-v)\le u\). Finally \(qn(s_0-s_2)\) and \(bd(t_0-t_2)\) are positive integers. Combining these inequalities with \(M=A+(C-A)+v\) gives \(4M\le(qn+4bd+4)u\). [Ordered height inequalities](../lean/WholeSquareOuterSlopeCertifiedHeight.lean)

For a full grid, clear the four rational outer midpoints by \(N=\operatorname{lcm}(q,n,b,d)\). The ninth root is rational by hypothesis and its cube is integral after this scaling, so it too is integral. Taking the primitive representative then gives \(Z\le NM\). [Clearing scale](WholeSquareOuterSlopeDenominators.md#least-clearing-factor-and-the-resultant) · [Integral cube recovery](../lean/WitnessEightCubeCertificate.lean)

## Specialization and the smaller exponent

The primitive upper corners stay distinct modulo any prime outside the divisors of \(K_1K_2LR\). The bad-prime list includes the horizontal denominator factors, the endpoint slope factors \(r,r-n\), the cube phase factor \(r^2-rn+n^2\), the horizontal slope difference and the two vertical differences of cubes. At primes dividing a slope denominator one must use the integral equations with denominators cleared. The divisibility is valid at those primes as well. If \(u=0\) in characteristic zero and the slopes are strictly ordered, the outer cube equation forces \(v=0\) over the positive reals. The vertical interpolation then gives \(A=C\), the constant point. The cancellation of \(u\) is performed on the strictly ordered points before specializing at any prime. [Complex boundary calculation](WholeSquareOuterSlopeFibers.md#the-corner-fibre-is-finite-in-both-ranks)

A smaller exponent follows by keeping track of which corner can vanish at a prime. Fix a prime \(\ell\mid u\) and let \(e=\nu_\ell(u), f=\nu_\ell(v), x=\nu_\ell(A), y=\nu_\ell(C)\). Put \(k_i=\nu_\ell(K_i)\), \(\lambda=\nu_\ell(L)\) and \(\rho=\nu_\ell(R)\). The three congruences in the certificate imply
\[
e\le k_1+4f,\qquad
\min(e,f)\le k_2+2x+2y .
\]
When \(x=0\), the vertical congruence gives \(\min(e,f,y)\le\lambda\). When \(y=0\), it gives \(\min(e,f,x)\le\rho\). If \(f>0\), primitivity gives \(\min(x,y)=0\).

For any prime, if \(\nu_\ell(T)>\nu_\ell(X)\), then \(\nu_\ell(P(X,T))=\nu_\ell(3)+2\nu_\ell(X)\), because the first term has strictly smaller valuation than the others. If both \(X,T\) are nonunits, then \(\nu_\ell(P(X,T))\ge\nu_\ell(3)\). In particular these comparisons include \(\ell=3\). Now split into four cases.

- If \(f=0\), then \(e\le k_1\).
- If \(f>0\) and \(x=y=0\), the outer equation gives \(e=f\), so \(e\le k_2\).
- If \(f>0\), \(x>0\) and \(y=0\), the outer equation gives \(e\le f\). If \(x\ge e\) then \(e\le\rho\). If \(x<e\), then \(x\le\rho\) and \(e\le k_2+2\rho\).
- If \(f>0\), \(x=0\) and \(y>0\), the outer equation gives \(f\le e\). If \(y\ge f\), then \(f\le\lambda\) and \(e\le k_1+4\lambda\). If \(y<f\), then \(y\le\lambda\) and \(e=f+2y\le k_2+4\lambda\).

Thus \(u\mid K_1K_2L^4R^2\). In fact \(u\) divides \(\operatorname{lcm}(|K_1|,|K_2|)\operatorname{lcm}(|L|^4,|R|^2)\). The polynomial size estimates \(|K_1|\le q^3n^4,\ |K_2|\le 9q^3n^3,\ |L|,|R|\le(bd)^3\) now give
\[
Z\le (81/4)q^8 n^9(bd)^{20}.
\]
Transposing gives \(Z\le(81/4)b^8 d^9(qn)^{20}\). For \(Q=qnbd\) the product of the two inequalities yields \(16Z^2\le 81^2 Q^{29}\). It would suffice globally to establish \(Q\ll Z^\alpha\) for a fixed \(\alpha<2/29\). The inequalities from the perimeter do not provide such an upper bound on \(Q\). [Perimeter controls](WholeSquareOuterSlopeDenominators.md#ordered-integer-controls-with-a-missing-middle-cube)

The least common multiples give the sharper bound, formalized for the full grid below. Use \(H=\operatorname{lcm}(q,n)\) and \(V=\operatorname{lcm}(b,d)\), and let \(p',r',a',c'\) be the slope numerators after rewriting the fractions with those denominators. Put \(N=\operatorname{lcm}(H,V)\), \(\delta_s=p'-r'>0\) and \(\delta_t=a'-c'>0\). Clear each cubic by its common denominator cubed, once. In particular the entire horizontal equation is \(p'uP_{p',H}(A,u)-r'vP_{r',H}(C,v)=0\). The elimination and valuation arguments have the same polynomial identities with the factors
\[
\begin{aligned}
K_1'&=r'(r'-H)(r'^2-r'H+H^2),&
K_2'&=9H^2\delta_s,\\
L'&=(V-a')^3-(V-c')^3,&
R'&=a'^3-c'^3 .
\end{aligned}
\]
In particular \(u\) divides \(\operatorname{lcm}(|K_1'|,|K_2'|)\operatorname{lcm}(|L'|^4,|R'|^2)\). The first lcm is at most \(9H^6\delta_s\). Since \(|L'|,|R'|\le 3V^2\delta_t\) and each is divisible by \(\delta_t\), the second lcm is at most \(3^6 V^{12}\delta_t^4\). Keep the exact Archimedean comparison \(M\le(H/(4\delta_s)+V/\delta_t+1)u\). Multiplying these three bounds and using \(\delta_s\le H,\ \delta_t\le V\) gives \(M\le(59049/4)H^7V^{16}\). After clearing by \(N\), multiply the resulting bound for \(Z\) by its transpose:
\[
16Z^2\le 59049^2\,N^2(HV)^{23}.
\]
This implies \(Z\le(59049/4)N^{24}\) and \(16Z^2\le59049^2Q^{25}\). The corresponding sufficient power savings are \(N\ll Z^\alpha\) with fixed \(\alpha<1/24\), or \(Q\ll Z^\alpha\) with fixed \(\alpha<2/25\).

## The full-grid Lean theorems

The full-grid bridge `normalized_perimeter` starts from `SortedRootGrid g` and `Primitive g`, and uses the grid's own canonical slope denominators. It divides the four corners by their gcd \(m\), obtains the Bézout identity of the reduced corners, and proves \(m\mid Ng_{ij}\) for the eight exterior roots by interpolation. The additive cube equation gives \(m^3\mid (Ng_{11})^3\), hence \(m\mid Ng_{11}\). Primitivity then gives \(m\mid N\). This yields an integral scale bounded by \(N\), including the centre. The fallback theorem gives \(4Z\le59049N^{130}\) by the earlier coarse symbolic certificate. [Grid bridge](../lean/WholeSquareOuterSlopeGrid.lean) · [Fallback theorem](../lean/WholeSquareOuterSlopeGridBound.lean)

The kernel theorem `sharp_dvd` uses the prime case split with the common-denominator factors \(K_1',K_2'\). For the two vertical cubics it keeps \(|L'|/\delta_t\) and \(|R'|/\delta_t\) as quadratic coefficients, so the divisor takes only four powers of \(\delta_t\) in total. The proof of the quadratic valuation treats 3 uniformly with the other primes. The theorems `whole_grid_joint`, `whole_grid_lcm` and `whole_grid_product` check the composition with both choices of axis and yield the displayed sharp inequalities. These statements use no external geometric or resultant theorem. [Prime valuation](../lean/WholeSquareOuterSlopePrime.lean) · [Sharp full-grid bounds](../lean/WholeSquareOuterSlopeSharpGrid.lean)

An explicit remaining global assumption is the existence of a single \(K\) such that \(N(g)^{25}\le K Z(g)\) for every sorted primitive full grid \(g\). The kernel theorem `global_height_of_uniform_n25` shows that this would give \(4Z(g)\le59049(59049K)^{24}\) for every such grid. The uniform denominator estimate itself remains open. [Global implication](../lean/WholeSquareOuterSlopeSharpGrid.lean)

Lean 4.33.1 in the original environment checked all ten printed whole-grid declarations with only `propext`, `Classical.choice` and `Quot.sound`. The transcript records all four source SHA-256 hashes, FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. [Full-grid kernel transcript](../evidence/WholeSquareOuterSlopeSharpGrid.kernel.log) · [Earlier corner kernel transcript](../evidence/WholeSquareOuterSlopeCertifiedHeight.kernel.log)
