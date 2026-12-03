# The Mordell curve of a positive additive cube grid

**PROVEN.** The curve, the six marks, the cross denominators and one relation in the dual-isogeny quotient have exact formulas. The proposed absolute gap fails for general integral points in the indicated normalization, with both signs of the discriminant and even with compatible principal cube-root branches. The replacement gap depends on the square factor of the discriminant and, at the imaginary place, on an angle.

**CHECKED.** The four available marks are independent in the actual 3-isogeny quotient on each of 400 different positive eight-cube grids. The valuation obstruction to producing ideal classes from these marks varies, and one control has a certified trivial class group despite its four independent descent classes.

**OPEN.** A stronger estimate using all nine cube equations, universal separation of the six classes, and a contradiction for the full positive grid.

## 1. The normalization

**PROVEN.** Write the additive grid as \(C_{ij}=P_i-Q_j\). With indices in \(\mathbf F_3\), the map \(C_{rs}=M_{1+r+2s,r+s}\) converts a semi-magic square \(M\) to an additive grid, over any characteristic-zero field. An additive grid has constant transversal sums for the six transversals coming from rows and columns of \(M\), since each uses every \(P_i\) and every \(Q_j\). Conversely, the six row and column conditions on \(M\), with a free common sum, have rank four. Indeed the three row sums and three column sums have only their total-sum dependence, and the equal-all-sums line lies in their five-dimensional image. Additive grids form a five-dimensional subspace by the single common-translation freedom in \((P,Q)\). This proves the equivalence. If \(C_{ij}\) are integers, take \(P_i=C_{i0}\) and \(Q_j=C_{00}-C_{0j}\). Every other presentation is a common translation.

**PROVEN.** For monic \(f=\prod(T-P_i)\) and \(g=\prod(T-Q_j)\),
\[
h=g-f=ST^2-E_2T+E_3,\qquad
(S,E_2,E_3)=(e_k(P)-e_k(Q))_{k=1,2,3}.
\]
In particular \(S=\sum P_i-\sum Q_j\) is the common sum in \(M\), or one third of the sum of all the cells. Put \(D=E_2^2-4SE_3\), \(m(T)=2ST-E_2\). Then \(m(T)^2-D=4Sh(T)\). Also
\[
h(P_i)=\prod_j C_{ij},\qquad h(Q_j)=\prod_i C_{ij}.
\]
The minus sign in \(h(Q_j)=-f(Q_j)\) accounts for the three factors \(Q_j-P_i\). When \(S\ne0\), the change of variables
\[
X=4Sy,\quad Y=4Sm(T),\qquad
y=X/(4S),\quad T=(Y/(4S)+E_2)/(2S)
\]
identifies \(y^3=h(T)\) with \(Y^2=X^3+K\), \(K=16S^2D\). It is an elliptic curve if \(D\ne0\). For \(D=0\) the displayed Weierstrass curve is cuspidal. For \(S=0\) the change is undefined and \(h\) has degree at most one. A positive grid gives \(S>0\). The algebraic identities hold without the sign assumption.

**PROVEN.** For a line with \(h(T)=v^3\), its mark is \(R_T=(4Sv,4Sm(T))\). In a full grid \(v\) is the product of the three cell roots. On a rational eight-cube grid with nonzero cells and exactly one noncube, the two lines through that cell have a noncube product, because the two other entries on each are nonzero cubes. The other four lines give rational marks. Integral cells give integral marks because an integer that is a rational cube is an integer cube. The six marked ordinates are distinct for a full positive distinct grid, since the six \(T\)'s are distinct and \(S\ne0\). On a cross pair \(Y(A_i)-Y(B_j)=8S^2 C_{ij}\). A common translation by \(b\) gives \(h_b(T+b)=h(T)\), \(E_{2,b}=E_2+2Sb\), and leaves \(m,D,X,Y\) unchanged.

**PROVEN.** Scaling every cell root by \(k\in\mathbf Z_{>0}\), with \(T\) scaled by \(k^3\), scales \(S,v,m,D,K,X,Y\) by \(k^3,k^3,k^6,k^{12},k^{18},k^6,k^9\), respectively. These weights follow from the elementary symmetric polynomials. The two elliptic curves are isomorphic over \(\mathbf Q\) by that change in \(X,Y\). If a semidenominator is \(d_0\) for the original coordinates, it is \(d_0/\gcd(d_0,k^3)\) on the scaled equation. This follows by reducing \(k^6 X\).

**PROVEN.** There is a generic K3 statement with a specified choice of origin. For squarefree \(f,g\) with disjoint roots over characteristic zero, the cyclic cover of \(\mathbf P^1_{T}\times\mathbf P^1_{(t:s)}\) branched over the bihomogeneous divisor \(t^3g-s^3f=0\) is smooth. Away from the zeros of \(stfg\), differentiation in \(t/s\) proves smoothness. At \(t=0\) or \(s=0\), the roots of \(f\) or \(g\) are simple. This is the cyclic cover from the line bundle \(\mathcal O(1,1)\). The canonical bundle formula gives \(K_X=0\), and the pushforward of \(\mathcal O_X\) is \(\mathcal O\oplus\mathcal O(-1,-1)\oplus\mathcal O(-2,-2)\), so \(H^1(X,\mathcal O_X)=0\). The six sections have distinct \(T\)-coordinates. For generic \(f/g\), ramification has four simple branch values. Over their lifts in \((t:s)\) the fibres are irreducible cuspidal cubics, and other fibres are smooth. Choose any one section as zero. Shioda's height formula with \(\chi=2\), no reducible-fibre correction and pairwise disjoint sections gives height 4 on the diagonal and 2 off it for the other five. This is a rank-five matrix for five differences. The natural origin in the Mordell slice \(t=s\) is at infinity there, and the height calculation does not prove a rank statement on that slice. [Schütt–Shioda, *Elliptic Surfaces*, Section 11](https://arxiv.org/abs/0907.0298).

**CHECKED.** The given [relations.py](../relations.py) eliminates all nonzero coefficient vectors in \([-2,2]^6\) on its finite-field samples. This rules out a relation on that class of finite-field configurations. Specialization to the positive integral nine-cube locus would require an additional argument.

## 2. Denominators, reduction and the isogeny

Write \(a=c_{ij}>0\) for the cross-cell root, \(v=aV\) and \(w=aW\) for the two line products, and \(H=V^2+VW+W^2\). The formulas below assume \(S D\ne0\) and that both lines consist of nonzero integer cubes. In particular they apply to each of the four cross pairs of rational marks on an eight-cube grid.

**PROVEN.** For \(V\ne W\), the slopes of the chords which compute \(A_i-B_j\) and \(A_i+B_j\), respectively, are
\[
\ell_-=\frac{2H}{a},\qquad \ell_+=\frac{2Sa^2}{V-W}.
\]
Indeed \(m_A-m_B=2Sa^3\), and dividing the difference of the two equations \(m^2-D=4Sv^3\) by \(2Sa^3\) gives \(m_A+m_B=2(V^3-W^3)\). The formulas follow by using \(Y_A+Y_B\) and \(Y_A-Y_B\) against \(X_A-X_B=4Sa(V-W)\). The \(X\)-coordinate of the result is \(\ell_\pm^2-4S(v+w)\). If \(V=W\), the same identity gives \(A_i=-B_j\), the sum is \(O\), and the difference is a doubling. In that case \(m_A=Sa^3\) and the tangent slope is exactly \(6V^2/a=2H/a\).

**PROVEN.** On the displayed integral model, for \(d(R)\) the positive square root of the reduced denominator of \(X(R)\), these give
\[
d(A_i-B_j)=\frac{a}{\gcd(a,2H)},\qquad
d(A_i+B_j)=\frac{|V-W|}{\gcd(V-W,2Sa^2)}\quad(V\ne W).
\]
Squaring a reduced rational slope and subtracting an integer does not change its squared denominator. The formulas give the exact valuation at every prime, including \(2,3\) and primes of \(SD\), and require no primitivity. In fact no cancellation in the first formula occurs at any \(p\nmid 2D\) with \(p\mid a\). If \(p\mid H\), then \(m_A+m_B=2(V-W)H\equiv0\bmod p\) and \(m_A-m_B\equiv0\bmod p\). For odd \(p\), this gives \(m_A=m_B=0\bmod p\) and then \(D=0\bmod p\). The same argument with \(V-W\) in place of \(H\) rules out \(p\mid\gcd(a,V-W)\) for \(p\nmid 2D\). Thus at \(p\nmid 2SD\) the second formula has valuation \(v_p(V-W)\), equal to the valuation of \(4S(w-v)/a\). This is one precise interpretation of the claimed \(W(A+B)\) comparison. At good primes dividing \(a\), the marks reduce to the same nonzero 3-torsion point with \(X=0\), but the exact exponent comes from the slope.

**PROVEN.** The notation \(W\) in the note needs a definition. Stange's normalized rank-two elliptic net has \(\Psi_{(1,1)}=1\) and \(\Psi_{(1,-1)}=X(B)-X(A)\), as rational functions at \((A,B)\). It is different from the semidenominator of a group sum. Over a field containing \(\omega\), the endomorphism \([\omega]\) is \((X,Y)\mapsto(\omega X,Y)\). Its \(1-\omega\) kernel consists of \(O\) and the two points \((0,\pm\sqrt K)\), so the division function with divisor \((0,\sqrt K)+(0,-\sqrt K)-2(O)\) can be normalized to \(X\). This is a function of the input. Directly from the chord,
\[
X((1-\omega)R)=-\frac{\omega^2(X(R)^3+4K)}{3X(R)^2}\qquad(X(R)\ne0).
\]
The unconditional factorization in the coordinates is
\((Y_A-Y_B)(Y_A+Y_B)=\prod_{k=0}^2(X_A-\omega^k X_B)\).
No equality of its three factors is required. [Stange, Proposition 3.8](https://arxiv.org/pdf/0710.1316).

**PROVEN.** Component means the component in the Néron model at the prime. Given a local minimal Weierstrass model, a point belongs to \(E_0(\mathbf Q_p)\) exactly when its reduction on that equation is nonsingular, including \(O\). Two points are in the same component exactly when their difference is in \(E_0(\mathbf Q_p)\). At \(p=2,3\) this gives an exact criterion after an actual minimal change of variables \([u,r,s,t]\). For an affine integral reduction in the new coordinates the test is that at least one of
\[
3x^2+2a_2x+a_4-a_1 y,\qquad 2y+a_1x+a_3
\]
is nonzero modulo \(p\). This follows by differentiating the minimal Weierstrass equation. A point with nonintegral \(x\) on that equation reduces to \(O\). The raw model reduces every mark to the singular \((0,0)\) when \(p\mid S\), which by itself gives no minimal-model component assertion. [Voutier–Yabuta, Section 4](https://arxiv.org/pdf/1305.6560).

**PROVEN.** For \(p\ge5\), put \(n=v_p(K)\), \(e=\lfloor n/6\rfloor\), replace \(X,Y,K\) by \(X/p^{2e},Y/p^{3e},K/p^{6e}\), and let \(k=n\bmod 6\). The resulting model is minimal because its Weierstrass discriminant has valuation \(2k<12\), and further integral minimization would lower this by a positive multiple of 12. Tate's algorithm gives \(I_0,\mathrm{II},\mathrm{IV},I_0^*,\mathrm{IV}^*,\mathrm{II}^*\) for \(k=0,1,2,3,4,5\). For \(k=2,4\), the nonidentity components are labeled by the roots of \(U^2-K/p^n\) in the residue field and a singular integral mark has label \(Y_{\min}/p^{k/2}\bmod p\). For \(k=3\) the labels are the roots of \(U^3+K/p^n\) and the label is \(X_{\min}/p\bmod p\). These are the residual quadratic and cubic in the \(\mathrm{IV}\), \(I_0^*\) and \(\mathrm{IV}^*\) steps of Tate's algorithm. They are separable at \(p\ge5\), so distinct roots distinguish components. Types \(\mathrm{II}\) and \(\mathrm{II}^*\) have only the identity component. This includes \(p\mid D\) whether or not \(p\mid S\). At \(p\parallel S\), \(p\nmid E_2\) one has \(n=2\), all the marks are singular on the minimal model, and every label is \(-4(S/p)E_2\ne0\bmod p\). This proves the common-component statement with these hypotheses. At \(p\parallel S\), \(p\mid E_2\), \(p\nmid E_3\) one has \(n=3\), with labels \(4(S/p)v\bmod p\) and \(v^3\equiv E_3\bmod p\). Distinct cube roots can give distinct labels. [Voutier–Yabuta, proof via Tate's algorithm and references](https://arxiv.org/pdf/1305.6560).

**CHECKED.** For \(P=(0,4118877,235655784)\), \(Q=(-373248,-1520875,-132651)\), one has \(S=241801435\), \(5\parallel S\), \(v_5(D)=2\). The four rational marks have two different labels 2 and 3 in \(\mathrm{IV}^*\) at 5. There is also an \(I_0^*\) example at 19 with \(19\parallel S\), where \(P=(0,6061608,1689037623)\), \(Q=(-373248,-34645976,-7762392)\). The latter has three cross-component pairs of marks. These are counterexamples to the component inference from the displayed normalization, on positive eight-cube grids. [Exact inputs and tests](local.gp).

### 2.1 The actual Kummer class

**PROVEN.** Let \(L=\mathbf Q[\sqrt D]\) mean the quadratic étale algebra, with its sign involution. If \(D\) is a nonzero square, use \(\mathbf Q\times\mathbf Q\), or one factor with the norm condition allowing recovery of the other class. Choose \(c=4S\sqrt D=\sqrt K\), and let \(\phi:E_K\to E'=E_{-27K}\) denote the 3-isogeny with kernel \(X=0\) and its identity. Its dual has \(X,Y\) coordinates
\[
\widehat\phi(u,z)=\left(\frac{u^3-108K}{9u^2},\frac{z(u^3+216K)}{27u^3}\right)
\quad(u\ne0).
\]
The descent homomorphism on this target is
\[
\delta(R)=[Y(R)-c],\qquad
\delta(R_T)=[4S\,\mu_T],\qquad \mu_T=m(T)-\sqrt D=2S(T-\rho),
\quad \rho=\frac{E_2+\sqrt D}{2S}.
\]
Its kernel is \(\widehat\phi E'(\mathbf Q)\). Its values have cube norm. At \(O\) use the identity class. At a split flex, interpret vanishing factors via \(Y-c=X^3/(Y+c)\) or its conjugate, with classes \([(2c)^{-1}]\) and \([2c]\) for the two factors at \((0,c)\). The two classes invert at the other flex.

For the homomorphism, the product of \(Y-c\) at the three points on a nonvertical chord \(Y=\ell X+b\) is \((b-c)^3\), by substituting into the monic cubic for the three abscissae and evaluating at \(X=(c-b)/\ell\). The identity at a horizontal chord is immediate and vertical chords give the norm identity. At a zero factor use the same local factorization at the flex. Equivalently this is the descent function with divisor \(3(0,c)-3(O)\). For the kernel, if \(Y-c=a^3\), let \(b=\bar a\), so \(ab=X\) by taking norms. Put \(H_0=a^2+ab+b^2\), \(u=3H_0\), \(z=9H_0(a+b)/2\). Then \(2c=(b-a)H_0\), so \(u\ne0\), \(z^2=u^3-27K\) and the displayed isogeny returns \((X,Y)\). Conversely
\[
Y(\widehat\phi(u,z))-c=\left(\frac{z-9c}{3u}\right)^3
\]
by \(z^2=u^3-27K\). In the split-flex case use \(a=0\) in the vanishing factor and its corresponding \(b\) with \(b^3=2c\); a preimage exists exactly when the nonzero factor is a cube. The map is the standard dual since its composition with \((X,Y)\mapsto((X^3+4K)/X^2,Y(X^3-8K)/X^3)\) is multiplication by \(3\). [Bhargava–Elkies–Shnidman](https://arxiv.org/abs/1610.05759).

**PROVEN.** \(N(T-\rho)=v^3/S\), \(N(\mu_T)=4Sv^3\) and \(N(4S\mu_T)=(4Sv)^3\). The first is obtained by evaluating \(h(T)/S\) and the other two by multiplying by the rational factors. In particular the norm of the representative written in the note need not be a cube. Omitting \(4S\) preserves the test for equality of classes of two original marks but changes the test for inverse and trivial classes unless \(4S\) is a cube. One has \((P_i-\rho)-(Q_j-\rho)=C_{ij}\) and \(\prod_i(P_i-\rho)=\prod_j(Q_j-\rho)\) from \(f(\rho)=g(\rho)\). Multiplying both triple products by the common normalization gives
\[
\sum_i\delta(A_i)=\sum_j\delta(B_j),\qquad
\sum_i A_i-\sum_jB_j\in\widehat\phi E'(\mathbf Q).
\]
It does not give a relation in the group of points itself.

### 2.2 Ideal factorization

**PROVEN.** In the nonsplit case put \(F=\mathbf Q(\sqrt D)\). Away from primes dividing \(2SD\) the proposed factorization into cell ideals holds, with the part of each norm supported away from \(2SD\). For a prime \(p\mid c_{ij}\) outside that set, \(P_i=Q_j\bmod p\), and this common residue is a simple root of \(h\). Thus \(p\) splits in \(F\), and the sign of \(\sqrt D\) that gives \(\mu_T=0\bmod p\) specifies one prime \(\mathfrak p\) over \(p\), common to both lines. Attach \(\mathfrak p^{v_p(c_{ij})}\) to the cell. The conjugate prime does not divide \(\mu_T\) as \(\mu_T-\overline{\mu_T}=-2\sqrt D\). The norm identity then assigns the valuation \(3v_p(v)\) at \(\mathfrak p\), the sum of the three cubed cell valuations along the line. This proves both incident product formulas locally.

**PROVEN.** At every prime, \(\lambda_T=4S\mu_T\) is integral and has cube norm. At a nonsplit rational prime every valuation of \(\lambda_T\) is divisible by 3 since the sole residue degree is 1 or 2. At a split prime the two valuations sum to \(3v_p(4Sv)\), and a single valuation modulo 3 records the obstruction. For \(p\mid S\) with \(p\nmid 2E_2\), \(m\equiv-E_2\bmod p\) for every mark and exactly one factor of \(\mu_T\) is a unit. The other has valuation \(v_p(4S)+3v_p(v)\) by the norm, with the same choice of prime for all marks. For \(p\mid 2SD\) in general the exact valuations are \(v_{\mathfrak p}(4S(m-\sqrt D))\), using the chosen local square root when split. For \(\mu_T\) at a nonsplit prime of residue degree \(f\) the exact valuation is \((v_p(4S)+3v_p(v))/f\). This accounting uses the field discriminant for splitting and allows primes dividing the square factor of \(D\).

**CHECKED.** In the \(p=5\) component counterexample, 5 splits and the pairs of valuations of \(\mu_T\) at the two primes are \((3,1),(1,3),(1,3),(3,1)\) in mark order. Indeed \(v_5(m)=v_5(\sqrt D)=1\), the residues of \(m/5\) and the two square roots of \(D/25\) are units, and \(v_5(N\mu_T)=4\) for each mark. The varying valuations modulo 3 rule out a common \(\mathfrak S\) even for these four lines. Another positive eight-cube control has \(P=(0,3056473,296392473)\), \(Q=(-1685159,-54010152,-10941048)\) and \(c_{00}=119\). Its field discriminant is \(-203821132460725397591\equiv6\bmod 7\), so 7 is inert. A cell ideal of norm 119 is impossible because \(v_7(119)=1\) and every ideal norm has even 7-adic valuation. Both incident products are rational cubes. [Local tests](local.gp).

## 3. The exact gap and its limits

### 3.1 Equality of two mark classes

**PROVEN.** Let \(S,E_2,E_3\in\mathbf Z\), \(S>0\), \(D=E_2^2-4SE_3\ne0\), \(T_s,T_t\in\mathbf Z\) and \(v_s,v_t\in\mathbf Z_{>0}\), with \(m_i=2ST_i-E_2\) and \(m_i^2-D=4Sv_i^3\). Write \(D=q^2d\) for \(q>0\) integral and \(d\) squarefree (also allow \(d=1\) for the split algebra). Let \(N=v_s v_t\). If the two mark classes coincide, there is an algebraic integer \(\gamma\) with norm \(N\) such that
\[
\gamma^3=\frac{\mu_s\overline{\mu_t}}{4S}
 =\frac{m_s m_t-D+(m_s-m_t)\sqrt D}{4S}
 =v_t^3+(T_s-T_t)\frac{m_t+\sqrt D}{2}.
\]
Indeed equality of classes says \(\mu_s/\mu_t\) is a cube, and multiplying it by \(v_t^3\) gives the displayed expression. Its cube root has norm \(N\). The right side is integral since \(m_t\equiv E_2\bmod 2\) and \(m_t^2\equiv D\bmod4\). A root of a monic polynomial over the ring of integers is integral. This also applies componentwise in the split algebra.

Writing \(\gamma=(r+b\sqrt d)/2\) with \(r,b\in\mathbf Z\) gives
\[
r^2-db^2=4N,\qquad
b(3r^2+db^2)=4q(T_s-T_t),\qquad
T_s-T_t=\frac{b}{q}(3N+db^2).
\]
The formulas are coefficient comparisons in the cube. For distinct ordinates \(b\ne0\). Conversely equality of classes is equivalent to the cube condition on the displayed element, so it can also be decided by the norm and trace of an integral candidate \(\gamma\).

**PROVEN.** For \(D>0\) and distinct ordinates, this gives \(|T_s-T_t|>3N/q\), regardless of their signs. This includes the split case. The factor \(1/q\) records the integral lattice of the *maximal* order. The order of discriminant \(D\) cannot be imposed on \(\gamma\) from \(\gamma^3\) belonging to it. In the first example in Section 3.2, \(\gamma=300+130\sqrt 2\) and its radical coefficient is outside that order.

**PROVEN.** For \(D<0\), choose the complex embedding with \(\sqrt d=i\sqrt{|d|}\), and write \(\gamma=\sqrt N e^{i\theta}\). The exact formula is
\[
\frac{|T_s-T_t|}{N}=\frac{|b|}{q}\left|3-4\sin^2\theta\right|.
\]
To state a branch condition, put \(\alpha_i=\arg(m_i-i\sqrt{|D|})\in(-\pi,0)\), and let \(\beta=\alpha_s-\alpha_t\in(-\pi,\pi)\). The possible arguments of \(\gamma\) are \(\beta/3+2k\pi/3\), \(k=0,1,2\). The branch compatible with taking principal cube roots of both \(\mu_i\) is \(\theta=\beta/3\). For \(F\ne\mathbf Q(\sqrt{-3})\) only one root of the cube equation can lie in \(F\), and its being principal requires a hypothesis. For \(F=\mathbf Q(\sqrt{-3})\) all three roots lie in \(F\) once one does, so the principal choice is available. If the ordinates are distinct, the principal choice lies in \(F\), and \(|\beta|\le\beta_0<\pi\), then
\[
|T_s-T_t|\ \ge\ \bigl(3-4\sin^2(\beta_0/3)\bigr)N/q .
\]
In particular the bound is \(2N/q\) if \(|\beta|\le\pi/2\), as when both \(m\)'s have the same weak sign. On the full principal wedge the factor tends to zero as \(|\theta|\to\pi/3\). Distinct ordinates ensure it is nonzero for the particular pair. The exact formula also applies to the actual algebraic branch when it is different from the principal branch. A branch-free lower bound for distinct ordinates is \(\min(N/q,\sqrt{2N/|D|})\). Indeed outside \(2N<|d|b^2<4N\) the integer factor \(|3N-|d|b^2|\) is at least \(N\). Inside that interval the factor is a nonzero integer, and \(|b|>\sqrt{2N/|d|}\). The existence of three complex branches supplies no multiplicity bound within a descent class.

**PROVEN.** These statements apply to two \(A\)'s, two \(B\)'s, and an \(A\) and a \(B\), with no further condition on which lines meet. For a point and the negative of another, use the reflected ordinate parameter \(T_t^*=E_2/S-T_t\), so \(m(T_t^*)=-m_t\) and \(\delta(-R_t)=-\delta(R_t)\). The appropriate separation is \(|m_s+m_t|/(2S)\), which can vanish even if \(T_s\ne T_t\). If \(\delta(R_s)=-\delta(R_t)\), there is \(\gamma\) with norm \(N\) and
\[
\gamma^3=\frac{\mu_s\overline{\mu_{t^*}}}{4S}
    =-\frac{\mu_s\mu_t}{4S}\in S^{-1}\mathcal O_F .
\]
The integrality inclusion follows from \(\mu_i/2\in\mathcal O_F\). With \(L_0=\prod_{p\mid S}p^{\lceil v_p(S)/3\rceil}\), one has \(L_0\gamma\in\mathcal O_F\) by local valuations. Applying the same coefficient comparison to \(L_0\gamma=(r+b\sqrt d)/2\) gives
\[
T_s-T_t^*=\frac{b}{qL_0}\left(3N+d(b/L_0)^2\right).
\]
In the real case with nonzero reflected distance this is at least \(3N/(qL_0)\) in absolute value. In the imaginary case the same angular formula and conditional bounds apply with \(q\) replaced by \(qL_0\) and \(\beta\) computed with the reflected \(m\). If \(T_t^*\) is integral, apply the first argument with \(L_0=1\). If \(m_s=-m_t\), the points are inverses since the positive \(v\)'s then agree. For example, the positive additive table with rows \((1,8,1728),(27,34,1754),(512,519,2239)\) has two fully cubed incident lines with root products both 24, giving inverse marks. This control uses two cube lines.

### 3.2 Counterexamples to a universal constant from Mordell data

**PROVEN.** In both explicit examples below \(S=2\), \(E_2=0\), \(E_3=-D/8\), \(m=4T\), and both standard descent classes are trivial. They satisfy all the two-point Mordell hypotheses used in the gap argument. They do not assert the existence of nine-cube grids.

- For \(D=14000^2\cdot2\), take \(a_1=34-4\sqrt2\), \(a_2=20-10\sqrt2\). Cubing gives \(a_1^3=42568-\sqrt D\), \(a_2^3=20000-\sqrt D\). Their norms are \(1124\) and \(200\). Thus \((T,v)=(10642,562),(5000,100)\), and \(4S\mu_i=(2a_i)^3\). The ratio in the proposed gap is \(5642/56200\).
- For \(D=64^2(-11)\), use \(a_1=8-4\sqrt{-11}\), \(a_2=5-\sqrt{-11}\). Their cubes are \(-3712-\sqrt D\), \(-40-\sqrt D\), and their norms are \(240,36\). Thus \((T,v)=(-928,120),(-10,18)\), and \(4S\mu_i=(2a_i)^3\). Both \(a_i\) have arguments in \((-\pi/3,0)\), since \(\sqrt{11}/2<\sqrt3\) and \(\sqrt{11}/5<\sqrt3\). Both are principal cube roots of the \(\mu_i\). The ratio is \(17/40\).

The scaling in Section 1 multiplies \(\lambda_T\) by \(k^9\) and fixes its class. It divides \(|T_s-T_t|/(v_sv_t)\) by \(k^3\). Thus no positive absolute constant works in these Mordell hypotheses, even in the principal imaginary branch. The real replacement \(3/q\) has the scaling required by the algebraic identity: under scaling \(q\) grows by \(k^6\) and \(b\) in the exact identity by \(k^3\). An argument covering scaled grids with a scale-independent absolute constant would have to prove actual class separation using additional grid arithmetic.

**PROVEN.** The binary cubic correspondence does not identify a same-class pair with two representations by one fixed integral form. For a point \((X,Y)\) the form \(U^3-3XUV^2+2YV^3\) represents 1 at \((1,0)\), has ordinary discriminant \(-108K\), and has Hessian in the integer-matrix normalization \(XU^2-2YUV+X^2V^2\). The content \(\gcd(X,2Y)\) of the Hessian is invariant under integral unimodular change of variables, by covariance and applying the inverse change. On the positive discriminant example above, the two contents are 16 and 800. Thus even with the same descent class and same Mordell parameter the two forms can be inequivalent. For the correspondence with *pointed* forms, put a primitive representation of 1 in the first column of an integral unimodular change of variables. The new form has leading coefficient 1, retains the coefficient divisibilities by 3 in the mixed terms, and an integral shear eliminates the quadratic term in \(U\). The discriminant identity then forces its final coefficient to be even. This recovers the normal form and the point. Forgetting the representation or replacing integral equivalence by a descent class loses data.

### 3.3 The separate positive-grid inequality

**PROVEN.** For distinct same-axis lines, let \(a_j,b_j\) be the smaller and larger root in each column (or row), and \(Z=|T_s-T_t|=b_j^3-a_j^3\). Since \(a_j\ge1\), one has \(Z<(a_j b_j)^3\). Multiplying over all three positions and taking a cube root gives \(Z<v_s v_t\). This only uses the two cube lines.

**PROVEN.** For a cross pair let \(a\) be its common root. The other four roots on the two lines are positive distinct integers. If one is at least \(a\), their product exceeds \(a\). Otherwise select any other row and column of the shared cell. The positive fourth corner \(d_0\) gives \(b^3+c^3=a^3+d_0\), where \(b,c\) are the two neighbors in the chosen rectangle. Hence one of these neighbors exceeds \(a/2^{1/3}\). The other three roots, being distinct positive integers, have product at least 6. The four-root product again exceeds \(a\). Multiplying by \(a^2\) gives \(a^3<v w\). This proof needs positivity of the fourth corner and integer cube roots on the two incident lines. It also applies on the eight-cube controls.

**PROVEN.** Thus for squarefree \(D>0\) no pair of original positive lines shares a class. For squarefree \(D<0\) the same follows for pairs satisfying the principal-branch and \(|\beta|\le\pi/2\) hypotheses. For arbitrary \(D\), the quotient of the actual positive bound by the exact arithmetic bound depends on \(q\) and on the angle when relevant. The grid estimate concerns the original \(T\)'s, whereas inversion changes the gap to a reflected one.

### 3.4 What the classes would imply

**PROVEN.** If the six marks are pairwise distinct and pairwise non-opposite in the quotient, their span has dimension at least 3. A two-dimensional \(\mathbf F_3\)-space has only four nonzero sign pairs and one zero. Mere distinctness of six labels proves dimension at least 2, and multiplicity at most three proves only dimension at least 1. The actual universal triple-product relation bounds the span of six marks above by 5. For any lower bound \(r\) on the quotient dimension, the dual-isogeny Selmer group has dimension at least \(r\) by Kummer. The ordinary \(\mathrm{Sel}_3(E_K/\mathbf Q)\) also has dimension at least \(r\), since \(E_K(\mathbf Q)/3E_K(\mathbf Q)\) maps onto \(E_K(\mathbf Q)/\widehat\phi E'(\mathbf Q)\) and injects into \(\mathrm{Sel}_3(E_K/\mathbf Q)\).

**PROVEN.** Let \(G\) be the span of the mark classes in \(F^\times/F^{\times 3}\) for nonsplit \(D\), and let \(r_{\mathrm{val}}\) be the rank of the valuation map on \(G\) modulo 3. It suffices to take one prime above each split rational prime dividing \(2SD\), by Section 2.2. The classes in its kernel lie in the domain of the exact sequence
\[
1\ \longrightarrow\ 
\mathcal O_F^\times/\mathcal O_F^{\times3}\ \longrightarrow\
\{u\in F^\times:\ \operatorname{div}(u)\in 3\operatorname{Div}(F)\}/F^{\times3}
\ \longrightarrow\ \mathrm{Cl}(F)[3]\ \longrightarrow\ 1 .
\]
The last map sends \((u)=\mathfrak a^3\) to \([\mathfrak a]\); if \(\mathfrak a\) is principal the remaining element is a unit up to cubes, and every ideal class of order dividing 3 has such a representative. Hence the lower bound is
\[
\operatorname{rk}_3\mathrm{Cl}(F)
  \ \ge\ \max(0,\dim G-r_{\mathrm{val}}-u_F),
\quad
u_F=\dim_{\mathbf F_3}(\mathcal O_F^\times/\mathcal O_F^{\times3}).
\]
Here \(u_F=1\) for a real quadratic field or \(F=\mathbf Q(\sqrt{-3})\), and \(u_F=0\) for other imaginary quadratic fields, by the unit theorem. No unconditional class-group rank bound follows from a bound on \(\dim G\) alone without controlling the valuation and unit terms.

**OPEN.** Universal equality or inverse-class exclusions for full grids in the remaining cases, a universal multiplicity-three bound, and unconditional lower bounds of the proposed sizes for the quotient, Selmer groups and quadratic class group. The positive \(\Delta=0\) case has not been ruled out here. Limiting the grid to primitive roots removes the trivial scaling objection on that subfamily but does not restore the asserted integral-form identification or supply the missing inequality.

**PROVEN.** A non-torsion \(P=\widehat\phi(R)\) has canonical height \(3\widehat h(R)\) by functoriality. The Voutier–Yabuta lower bounds are on such non-torsion points, using a sixth-power-free parameter for the isogenous model and its local conditions. They are logarithmic in that parameter and do not supply a lower bound of the shape \(c_0 v_sv_t\) for the mark gap. Canonical height is invariant under the scaling in Section 1 whereas the proposed ratio changes. A height approach would need a separate upper bound for the actual group difference and a separation of torsion cases. [Voutier–Yabuta, Theorem 1.2](https://arxiv.org/abs/1305.6560).

## 4. Exact controls

**CHECKED.** The seed reader follows the enumeration in [classes.py](../classes.py), replacing floating cube roots and Cardano by integer methods. The sample consists of the first 400 distinct multisets of nine positive integer cells with eight distinct cube entries and one noncube, from [seeds-20000.txt](../../../evidence/seeds-20000.txt). The multisets can still include common scalings. This selection differs from the original first-400 sequence. All four marks are rational on each grid, with 275 positive \(D\) and 125 negative \(D\), none with \(D=0\) or square \(D\).

- Every one of the 1,600 cross pairs agrees with the exact two-slope and two-denominator formulas on the displayed equation. Equality \(d(A-B)=a\) holds 13 times. All losses occur at primes of \(2D\). The first grid has \(P=(0,1147627,307173627)\), \(Q=(-373248,-4492125,-236029032)\), for which the \(00\) root is 72 and the two semidenominators are 4 and 2705 for the difference and sum. There are no equal cross line products in the sample.
- The largest original relative gap over 2,400 pairs is \(152551/74414181600=2.0500259\ldots\cdot10^{-6}\). The largest reflected one is \(314094865121/222121463036254848=1.4140681\ldots\cdot10^{-6}\). These are different tests. [Integer calculations](check.py) · [Output](check.log).
- At primes \(p\ge5\) dividing \(S\), PARI/GP with Tate minimization and the nonsingular reduction test gives 847 cases with \(p\parallel S\). In 788 all four marks occupy one nonidentity component, and in 59 they do not. In 783 cases \(v_p(K)=2\), and all 783 have the common component. There are also 188 tame cases with \(v_p(S)>1\), 264 cases at \(p=2\), and 165 at \(p=3\). All 429 wild cases have \(v_p(S)>1\), so they test the minimal-model criterion but do not test \(p\parallel S\). The raw model reduces every one of those marks to its singular point. After minimizing, the four marks have a common nonidentity component in 18 cases at 2 and 7 at 3. [PARI local calculation](local.gp).
- All 1,600 individual classes are nonzero and none of the 2,400 pairs are equal or opposite. In fact every four-mark span has dimension 4. For the exact cube test use either a representative or its conjugate to represent signs, so each product \(z\) tested is integral, with \(N(z)=n^3\) for a positive integer \(n\). If it is a cube, the trace \(r\) of its root is an integer satisfying \(r^3-3nr=\mathrm{Tr}(z)\), and \((r^2-4n)/D\) is a nonnegative rational square. Conversely such \(r\) produces an element of trace \(r\) and norm \(n\), whose cube is \(z\) or its conjugate. For \(z\in\mathbf Q\) one can test the rational cube directly, since the extension has degree two. Integer monotonic searches on the three intervals separated by \(\pm\sqrt n\) exhaust the trace roots. Testing one relation from each pair \(\pm e\), \(e\in\mathbf F_3^4\), suffices, and only the zero relation survives on each grid. The quotient and both Selmer groups therefore have dimension at least 4 on all 400 controls. This does not compute the full Selmer groups. [Integer calculations](check.py).
- The local valuation-map ranks on the imaginary fields are 1, 2, 3 on 55, 63, 7 grids, respectively. Their implied class-group lower bounds are 3, 2, 1. On the real fields those ranks are 1, 2, 3, 4 on 64, 122, 85, 4 grids, giving bounds 2, 1, 0, 0. The calculation uses one exact \(p\)-adic valuation modulo 3 per split prime and rank over \(\mathbf F_3\). In particular the 4-dimensional mark span can map injectively to the valuation obstruction, even with no coincident or opposite classes. [Valuation calculation](local.gp) · [Output](local-summary.log).

**CHECKED.** The eight-cube grid with \(P=(0,101186053696,310287260179)\) and \(Q=(-138991832,-138991832000,-2207155608000)\) has field discriminant \(460599888652481\), four independent mark classes, and a trivial ideal class group. PARI's class-group candidate has no generators, and \(\mathrm{bnfcertify}(B,1)=1\) certifies unconditionally that the actual class group is a quotient of that candidate. The valuation rows at \(7,31,37,61\) may be taken as \((2,1,0,0),(1,1,1,1),(0,0,1,2),(0,0,2,0)\), which already have rank four over \(\mathbf F_3\). This is an explicit counterexample on eight-cube controls to deriving a positive 3-rank from a high rank of the mark classes alone. [Certificate](rankzero.gp) · [Output](rankzero.log).

**OPEN.** The exact 3-ranks of the remaining fields are open in this audit. The controls test four rational marks each. The six-mark class relation is proved algebraically for full grids in Section 2.1.

**CHECKED.** Reproduction, with Python 3 and PARI/GP 2.19, from this report's directory. The scripts use the stated seed file as a read-only input.

    nice -n 19 python3 -B check.py /path/to/seeds-20000.txt 400
    nice -n 19 python3 -B write_gp.py /path/to/seeds-20000.txt 400 > local-input.gp
    nice -n 19 gp -fq local.gp local-input.gp > local.log
    nice -n 19 python3 -B summarize.py local.log
    nice -n 19 gp -fq controls.gp
    nice -n 19 gp -fq rankzero.gp

## 5. Number-field sanity checks

**CHECKED.** In [rankone.py](../rankone.py) the square over \(\mathbf Q(\sqrt2)\) has nine distinct nonzero cubes, all row and column sums zero, and indeed \(S=E_2=0\) in additive coordinates. The constant \(E_3\ne0\) is the cube of the first line product, by direct calculation. Hence \(h\) is constant and \(y^3=h\) has geometrically three constant-\(y\) components on the affine chart. There is no elliptic curve in the construction on this fibre. Each row sum is zero in both real embeddings, so nonzero entries of a row cannot all have the positive sign in either one. [Exact calculation](controls.gp) · [Output](controls.log).

**PROVEN.** Over a number field of characteristic zero where \(SD\ne0\), the coordinate and divisor identities extend by the same algebra, using the relative quadratic étale algebra for the descent. The integral-lattice comparison over \(\mathbf Q\) uses that \(T_s-T_t\) is a rational integer and an algebraic integer of a quadratic field has a half-integral coefficient of the squarefree radical. For a general base field the latter coefficient lies in the base field and a single embedding need not be bounded away from zero. The positive estimate separately uses the ordering of all the cells and the lower bound \(1\) for an ordinary integer cube root.

**CHECKED.** For the Eisenstein square use \(P=(0,297-216\omega,513+216\omega)\) and \(Q=(1000,489+168\omega,321-168\omega)\). Its nine entries are distinct and the common sum is \(-1000\). The invariants are
\[
(S,E_2,E_3,D)=(-1000,-796176,-185193000,-106875777024),
\qquad D=-8031\cdot3648^2.
\]
Thus the same nonsingular \(E_K\) is defined over \(\mathbf Q\), with six marks over \(k=\mathbf Q(\omega)\). The descent algebra over \(k\) is the biquadratic field \(\mathbf Q(\omega,\sqrt{-8031})\). Its involution fixing \(k\) is not the complex conjugation of the chosen embedding, so the relative norm is not the squared complex modulus used to derive the angle formula. This base field has no ordering with the required positivity, and the six \(\mu_T\)'s do not lie in a common imaginary half-plane. With the positive imaginary choices of both radicals, \(m(P_1)\) has imaginary part \(216000\sqrt 3>\sqrt{|D|}\), while \(m(P_0)\) is real. An exact polynomial-root computation in the biquadratic field gives six nonzero, pairwise distinct and pairwise non-opposite classes, with span dimension 4. The triple-product relation continues to hold. The quadratic subfield \(\mathbf Q(\sqrt{-8031})\) has certified class group \(C_{60}\), of 3-rank 1. The example verifies survival of the algebraic identities and pinpoints why the positive integer argument has no conclusion there. [Square and source](../../../notes/magic_literature_transfer.md#4-signed-and-field-checks) · [Exact calculation](controls.gp) · [Output](controls.log).

## 6. Literature and scope

- **CHECKED.** Mordell's *Diophantine Equations* (1969), Chapter 24, is the classical pointed binary-cubic correspondence. Bennett–Ghadermarzi and the modern statement in Section 3.2 of *Integral points on cubic twists of Mordell curves* give the explicit \(U^3-3XUV^2+2YV^3\) normalization. Their reduced integer-matrix discriminant is \(-4K\), which is the ordinary discriminant divided by 27. The reduction of pointed forms in Section 3.2 above explains why this does not put all equal Kummer classes into the same integral form. [Bennett–Ghadermarzi](https://arxiv.org/abs/1311.7077) · [Chan, Section 3.2](https://arxiv.org/abs/2203.11366).
- **CHECKED.** Delone and Nagell independently bounded the number of representations of 1 by an irreducible integral cubic form of negative discriminant by five. Bennett's general bound is ten for irreducible binary cubic forms. Okazaki proved at most seven for sufficiently large positive discriminant, with an explicit improvement of the range by Akhtari. These are counts for a fixed integral form. For the ordinary discriminant convention in this report its sign is opposite to the sign of \(D\). Several representations of 1 can occur even for a fixed form. [Bennett–Ghadermarzi, introduction and references to Delone and Nagell](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.907.pdf) · [Bennett](https://doi.org/10.1090/S0002-9947-00-02658-1) · [Okazaki](https://doi.org/10.5486/pmd.2002.2531) · [Akhtari](https://arxiv.org/abs/0907.3288).
- **CHECKED.** Voutier–Yabuta prove lower bounds on the canonical heights of non-torsion points of \(Y^2=X^3+b\), with sixth-power-free \(b\) and the Tamagawa cases in Theorem 1.2. Bhargava–Elkies–Shnidman describe the 3-isogeny, norm-one Kummer group, and local solubility and Selmer conditions for the same family. Stange constructs normalized net polynomials from a curve with specified points and gives the exact low-index formulas. None of these theorems supplies the absolute gap. Integrality of the cube root and coefficient comparison give the exact replacement directly. [Voutier–Yabuta](https://arxiv.org/abs/1305.6560) · [Bhargava–Elkies–Shnidman](https://arxiv.org/abs/1610.05759) · [Stange](https://arxiv.org/abs/0710.1316).
- **CHECKED.** Yamamoto's 1970 *On unramified Galois extensions of quadratic number fields*, Part I, constructs two independent ideal classes of order \(n\) in infinitely many imaginary quadratic fields and an ideal class of order \(n\) in infinitely many real ones. His starting identity is \(x^2-Dy^2=4z^n\) with a coprimality condition, and the real argument accounts for units. Craig published families of imaginary quadratic fields and then fields with 3-rank equal to four. Quer reported a quadratic field of 3-rank six and an elliptic curve of rank twelve. I checked Yamamoto in his original paper, Craig in publication records, and Quer through his bibliographic record and Belabas. The latter two original arguments were unavailable in the accessible sources. The precise bridge available here is the valuation-to-ideal-class sequence in Section 3.4. [Yamamoto, Part I](https://doi.org/10.18910/10165) · [Craig, 1978](https://doi.org/10.1090/S0025-5718-1978-0485775-4) · [Craig, 1979](https://doi.org/10.1090/S0025-5718-1979-0521299-4) · [Quer bibliographic record](https://mathscinet.ams.org/mathscinet/relay-station?mr=88j:11074) · [Belabas, p. 914 and reference 18](https://www.numdam.org/item/AIF_1996__46_4_909_0.pdf).
- **CHECKED.** Known magic-square work uses elliptic curves for the cubic arithmetic progression obstruction and gap-dependent curves for translated triples. The local manuscript also develops various additive-grid elliptic constructions and Mordell marks using different parameters. In the surveyed material I did not locate the single \(g-f\) curve with these six line-product marks and cross-denominator formula. The general isogeny, binary cubic correspondence, local reduction and net identities are classical tools. A literature search does not establish priority for the particular assembly. [González-Jiménez](https://arxiv.org/abs/0909.0227) · [Roberts, semi-magic square of cubes](https://unsolvedproblems.org/index_files/SquareofCubes.htm) · [Local manuscript](../../../manuscript/SemiMagicCubes.tex).

## 7. Errors and ambiguities in the note

1. **PROVEN.** The Mordell equation is elliptic only for \(SD\ne0\). A square \(D\ne0\) requires the split quadratic-algebra interpretation in descent.
2. **PROVEN.** The descent representative needs the factor \(4S\). Its omission affects trivial and inverse classes. The triple-product relation survives.
3. **PROVEN.** The norm-\(W\) argument gives no defined valuation identity. The actual denominator and sum formulas are the two slopes and gcds in Section 2. A suitable CM division function can be normalized to \(X\), while Stange's normalized net has different meanings at the sum and difference indices.
4. **CHECKED.** The unconditional \(p\parallel S\) component inference fails on eight-cube controls. The claim with \(p\ge5\) and \(p\nmid E_2\) holds.
5. **CHECKED.** The global common \(\mathfrak S\) and the cell ideals of prescribed norm fail on controls at the bad primes. The good-prime ideal dictionary survives.
6. **PROVEN.** Equality of descent classes does not imply equality of integral binary-cubic orbits. The claimed covolume and absolute constant fail in the two-point setup. There is a square-factor loss and, at the imaginary place, a branch and angular loss.
7. **PROVEN.** A reflected parameter and potential denominator enter the opposite-class test. The sign of \(D\) alone and the number of complex root branches do not give the multiplicity or Selmer dimension asserted in the note. Class-group bounds additionally require valuation and unit control.
8. **PROVEN.** Canonical height functoriality is a separate statement requiring a non-torsion preimage for a positive height lower bound. It does not imply the linear gap in \(T\). The generic K3 height matrix concerns five differences for a chosen origin and does not specialize automatically to the Mordell slice.
9. **CHECKED.** The original class script confirms candidate roots exactly but uses floating Cardano to find them, so a failed candidate search is not an exact noncube certificate. The exact test gives the independence counts above.

**OPEN.** Establishing that all six classes separate for positive full grids would be a genuine further theorem. Any use of that result to force a contradiction also needs an independent reason the six labels cannot occupy their allowed ranks or positions.
