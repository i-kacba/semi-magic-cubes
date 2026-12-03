# Shifted global scores on a fixed parity twist

Fix the surviving cubic class \([K]=[k]\) on either transversal tie. For **each** nonzero rational representative \(d\), only finitely many primitive full grids have \(q^3+2=d w^2\), and only finitely many have \(q^3+2=d w^3\). Here \(q\) can be any of the three opponent root scores divided by the repeated root score. The cubic assertion includes \([d]=[k]\), in particular \([d]=[k]=[24]\). A finite union allows both the score and the exponent to vary between grids. A second result dispenses with \(K\) when the three shifted cubic classes all range over finite menus. These conclusions use global rational score roots and are ineffective. The proofs below use Mordell–Weil, Mordell–Lang and Faltings. [Lean certificate](../lean/WholeSquareParityShiftedScores.lean) · [Kernel replay](../evidence/WholeSquareParityShiftedScores.kernel.log)

## The companion equation with one cubed score retained

Write \(P=p^3,Q=q^3,R=r^3\) and \(P+Q+R=2+PQR\). The cubed score triples are \((P,Q,R)\) and \((1,1,PQR)\). Use the unique frame \((P,Q,R)\mapsto(0,1,\infty)\) and let \(u,v\) be the readings of \(1,PQR\), respectively. Both readings are ordinary and distinct, and each is the function \(f=(1+Y/k)/2\) of a rational point of \(E_k:Y^2=X^3+k^2\). The three harmonic values \(-1,1/2,2\) are excluded by the physical noncubic \(k\). Also \(4u(1-u)=k(-X_u/k)^3\). Permuting the three frame labels preserves the cubic class and permutes these harmonic values. [Physical frames, marked cover and tie coordinates](WholeSquareParityFrameFiniteness.md)

In the homogeneous score chart choose \((x,y,z)=(t,t+1,t+1-u)\). The formulas for \(Q=-(x+z)/y\) and for the singleton reading give
\[
  (Q+2)(t+1)=1+u,\qquad
  v(t+1-u)^2(2t+1)=u t^2(2t+2-u).
\]
Thus every physical triple belongs to the closed incidence
\[
 v(1-u-uQ)^2(2u-Q)=u(u-Q-1)^2(2-uQ).                         \tag{1}
\]
For each ordinary physical pair \(u,v\) this is a nonzero polynomial in \(Q\). At \(Q=-2\) its difference is \(2(v-u)(1+u)^3\ne0\).

Conversely, fix the value \(Q\) of one actual score. Global cubes give \(Q\ne2\) by the rational three-term cube progression theorem applied to \(q^3+0=2\). The physical chart also gives \(Q>0,\ Q\ne1\). Balance gives
\[
 (1-QP)(1-QR)=(1-Q)^2=L .
\]
The two roots \(pq,qr\) give the rational point with \(t=p/r\) and \(y=2Qp^3-t^3-1\) on \(y^2=t^6+(4L-2)t^3+1\). Here \(L\ne0,1\), so the sextic is smooth. Its point recovers \(P=(y+t^3+1)/(2Q)\) and \(R=P/t^3\). Faltings gives finitely many profiles at fixed \(Q\). The full primitive fibre of each profile is finite by the earlier reconstruction. This step uses both other global score roots. [Smooth-sextic input](../lean/WholeSquareShiftFinitenessBridge.lean) · [Full profile fibres](WholeSquareCanonicalPrimitive.md)

## A square class or a nonresonant cubic class

If \(Q+2=d w^2\), then \(d>0\) and \((dq,d^2w)\) lies on \(B_d:Y^2=X^3+2d^3\). This curve cannot be rationally isogenous to a physical \(E_k\). Indeed all geometric CM endomorphisms are defined over \(L_0=\mathbb Q(\zeta_3)\). Over \(L_0\) a nonzero homomorphism between the two curves requires \(2d^3/k^2\) to be a sixth power there. Otherwise an automorphism fixing the CM ring acts on the geometric Hom lattice by a nonidentity sixth root of unity and fixes no nonzero vector. As the ratio is positive and all sixth roots of unity belong to \(L_0\), its positive real sixth root belongs to \(L_0\cap\mathbb R=\mathbb Q\). The equality \(2d^3=k^2 t^6\) gives \(k=4(kt^2/(2d))^3\). This class has no positive physical Mordell abscissa. In particular the argument applies to every square class at \(k=24\). Also \(q^3+2=2w^2\) is impossible for any positive rational \(q\), since \((2q,4w)\) would lie on \(Y^2=X^3+16\). [Fermat exclusion for the class of four](WholeSquareParityCubeSum.md)

If \(Q+2=d w^3\), then \((dqw,d(Q+1))\in E_d(\mathbb Q)\). We may choose \(d>0\). Distinct cubic classes of \(d,k\) give rationally nonisogenous curves by the same CM argument. The class \(d=1\) is impossible even without the grid, since \(w^3+(-q)^3=2\) forces \(-q=1\) by the signed cube progression theorem. [Signed cube progressions](../lean/CubeProgressions.lean)

In either nonisogenous case take the closure of the eligible rational triples in \(E_k^2\times B_d\), or in \(E_k^2\times E_d\). Mordell–Lang gives finitely many abelian translates. One may take their connected directions over \(\mathbb Q\) and translate by rational points, by taking the closure of the eligible rational points. Complete reducibility and the zero cross-Hom split each translate as a product of the two isogeny types. The affine readings satisfy (1) throughout their product open. Keep a physical left pair fixed. Its nonzero cubic in \(Q\) forces the right reading to have finite image on the piece. Finitely many pieces and the fixed-\(Q\) argument give the assertion. [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7) · [Product argument for separate isogeny types](WholeSquareTwistCoupling.md)

## The resonant class

When \([d]=[k]\) scale the cube root to choose \(d=k>0\). The third coordinate is now a point on the very same \(E_k\), with \(Q=Y/k-1\). Besides the physical \(Q\ne1\), the global condition \(Q=q^3\) is used again at the end of the argument.

On \(E_k\) the ordinate of the negative double of the point with reading \(u\) is
\[
 \Phi(u)=-\frac{u(u-2)^3}{(2u-1)^3}.
\]
It follows from the usual tangent slope on the real-scaled model \(y^2=x^3+1\). Write \(A=(1-u-uQ)^2(2u-Q)\). On the entire incidence (1) one has
\[
 A\big((2u-1)^3v+u(u-2)^3\big)
 =u(u-1)(u+1)^3(Q-1)^2\big(2(u-1)^2-uQ\big).              \tag{2}
\]
At \(Q=1\), \(A=(2u-1)^3\). In particular \(v\) and \(\Phi(u)\) agree to order at least two at any point above \(Q=1\) with finite \(u\ne1/2\), provided the readings are regular there. For ordinary \(u\) outside the harmonic values, \(\Phi(u)\) is ordinary by \((2u-1)^3+u(u-2)^3=(u-1)(u+1)^3\).

Suppose a Mordell–Lang piece through a physical point has moving third projection. Choose a rational elliptic direction through this point moving in the third projection. Each of its three coordinates has the form \([m_i]Z+c_i\) with integer \(m_i\) and real rational translation \(c_i\). This uses complete reducibility over \(\mathbb Q\) and \(\operatorname{End}_{\mathbb Q}(E_k)=\mathbb Z\). Let \(B=(\sqrt[3]{3k^2},2k)\). It has infinite order. Under the real scaling to \(E_{24}\) it becomes \((12,48)\), whose double has nonintegral abscissa \(-15/4\), so Nagell–Lutz applies. Write \(\zeta=\zeta_3\) for the automorphism acting on \(X\) by multiplication by \(\zeta_3\). Choose \(Z_0\) mapping to \(\zeta B\) under the third projection, using surjectivity of its nonzero multiplier. Then
\[
 [m_3](Z_0-\overline Z_0)=(\zeta-\zeta^2)B .
\]
The right hand side has infinite order since \(\zeta-\zeta^2\) is an isogeny. At \(Z_0\) we have \(Q=1\). Any other moving projection takes a nontorsion value there, since its difference from its conjugate is a nonzero integer multiple of \(Z_0-\overline Z_0\). Thus a moving first projection and its negative double have ordinary readings and \(2u-1\ne0\). A constant first projection keeps its ordinary nonharmonic physical reading. These facts also show from (1) that \(v\) is finite there.

Now (2) forces the two maps from the direction to the ordinate line, \(v\) and \(\Phi(u)\), to have the same value and tangent at \(Z_0\). The ordinate map is the degree-three quotient by \(\langle\zeta\rangle\) and is étale at each point over that common ordinary value. Align the two elliptic lifts by the unique deck element carrying one value to the other. Their derivatives then agree. The difference of their homomorphism parts has zero derivative, hence is the zero homomorphism in characteristic zero. The affine lifts agree everywhere since they agree at one point. This argument includes a constant first or second map. It forces \(v=\Phi(u)\) at the physical base point.

The physical base excludes all exceptional factors \(u=0,1,-1\), \(2u=1\) and \(Q=1\). Equation (2) would then give \(uQ=2(u-1)^2\), so
\[
 (4u(1-u))^2=(2uq)^3 .
\]
Since \(4u(1-u)\) represents \([k]\), its square being a rational cube forces \([k]=1\). The physical parity excludes this class. Thus the third projection is constant on every contributing piece and there are only finitely many \(Q\). [Twist exclusion](WholeSquareParityMordell.md) · [Identity, first jets and physical contradiction](../lean/WholeSquareParityShiftedScores.lean)

## Three shifted cubic classes with the parity twist free

If all three shifted cubic classes lie in finite menus, choose their three positive representatives \(d_i\). Each \(P_i=q_i^3\) supplies a point on \(E_{d_i}\) as above. Write
\[
 G(P_i)=\frac{P_i+2}{P_i-1}=\frac{Y_i+d_i}{Y_i-2d_i}.
\]
Balance is precisely \(G(P_1)+G(P_2)+G(P_3)=0\). If a rational abelian direction through a physical point moves in one isogeny type, complete reducibility lets the other types stay constant. Identify all occurrences of its cubic class with one curve \(E_d\), preserving \(Y/d\). Each moving term now has argument \([m_i]Z+c_i\) with \(m_i\ne0\) and \(c_i\) real. The poles of \(G\) are simple at \(B,\zeta B,\zeta^2 B\). With the invariant differential \(dX/(2Y)\) their residues are \(d/X_B^2\) times \(1,\zeta,\zeta^2\), respectively.

Pick a pole above \(\zeta B\) of a moving term \(i\). For any other term having a pole there, conjugate its argument as in the previous proof. A pole above \(B\) would force \(m_j=0\) because \((\zeta-\zeta^2)B\) is nontorsion. A pole above \(\zeta B\) forces \(m_j=m_i\). A pole above \(\zeta^2 B\) forces \(m_j=-m_i\). The pullback residues of the functions against the source differential divide by the multipliers \(m_j\). After removing the common nonzero real factor \(d/(m_i X_B^2)\), their contributions are \(\zeta\) and \(-\zeta^2\), with the same strictly positive imaginary part. The nonempty sum cannot vanish. This contradicts the additive identity. Every contributing Mordell–Lang piece is a point. Hence the score profiles and the primitive grids are finite. This argument uses no bound on \([K]\).

## What the swapped products control

For \(\lambda=(y-x)/(y-z)=1/u\), the homogeneous scores give
\[
 (\lambda+1)(y-z)=y(Q+2),\quad (2\lambda-1)(y-z)=-x(P+2),\quad
 (2-\lambda)(y-z)=-z(R+2).
\]
Also \((1+\lambda)G(P)=(1-2\lambda)G(Q)\). The product identity for the aligned twist \(c=4T(T-1)\) is
\[
 [c]\;[(P+2)(Q+2)(R+2)]=[4(2\lambda-1)(2-\lambda)(1+\lambda)] .
\]
It follows by using the two Möbius equations
\[
 (1+\lambda P)(Q+2)=(1+\lambda)(P+2),\qquad
 (1+(1-\lambda)P)(R+2)=(2-\lambda)(P+2).
\]
The exact cube factor on dividing the left representative by the right one is \((-r(Q+2)/(1+\lambda))^3\). The shared square class of \(1-PQ,1-QR,1-RP\) follows from \((1-PQ)(1-QR)=(1-Q)^2\) and its permutations. More particularly,
\[
 (P+2)(R+2)+(2Q+1)(1-PR)=9,\qquad
 (2P+1)(2R+1)+2(Q+2)(1-PR)=9 .
\]

On the aligned chart \(L=XZ\), let \(a^3=1-X,\ b^3=1-TX,\ c_0^3=1-Z,\ d^3=1-TZ\) be the four axial radicands. The middle score has two factorizations
\[
 R+2=3-(1-a^3)(1-d^3)=3-(1-b^3)(1-c_0^3).
\]
The remaining numerators are \((P+2)R=3-(1+2T)L\) and \((Q+2)R=3-(T^2+2T)L\). Thus the two axial pairs impose simultaneous representations of the same shift. [Aligned lift](WholeSquareTieFibreTrace.md)

At any prime \(\ell>3\), a nonzero cubic valuation digit of a shifted score \(Q+2\) requires \(v_\ell(Q+2)>0\). Indeed \(Q=q^3\) makes a negative valuation a multiple of three. Hence \(-2\) is a nonzero residual cube. If \(\lambda\) avoids the three projective harmonic values modulo \(\ell\), all three shifted scores then have the same positive valuation. To see it, label the score of positive depth as \(P\), write \(\lambda=a/b\) in primitive coordinates and reduce at \(P=-2\). The two denominator forms \(b+aP,\ b+(b-a)P\) reduce to \(b-2a,\ 2a-b\), and the shifted numerator factors \(a+b,\ 2b-a\) are also units. This includes \(b=0\bmod\ell\). Relabelling permutes the harmonic set. In particular the three swapped products have unit residue \(-3\) and hence its local square class. **A mismatch of cubic digits among the three shifted scores requires both \(2\) and \(K\) to be local cubes**. For \(K\) use the harmonic residue and Hensel. For \(2\) use the shifted score of nonzero digit. This support statement still allows infinitely many completely split primes. [Harmonic residue criterion](../lean/WholeSquareParityTieHarmonic.lean)

Even one global \(p\), one fixed rational \(\lambda=-125/3\) of global class \([24]\), the shared square class, and all four arms locally allow the three shifted classes to escape together. Given any prescribed finite set of places, choose a fresh good prime splitting completely in a field containing \(\sqrt{-3},\sqrt[3]{-2}\) and cube roots of \(-1,3,5/2,-1/2\); exclude the finitely many nonunit coefficients of the displayed Möbius forms at \(P=-2\). At \(P=Q=R=-2\) the aligned parameters are \(T=-1,L=-3\), and the axial parameter \(X=2\) gives those four nonzero radicands. Perturb \(p\) locally about the cube root of \(-2\) so \(v_\ell(P+2)=1\). The two form identities give \(v_\ell(Q+2)=v_\ell(R+2)=1\). The three score cubes and the four arms lift locally by Hensel, while all three swapped products are local squares. At the prescribed finite places take \(P\) sufficiently close to \(1\), and choose small \(X,L/X\), as in the fixed-\(24\) construction. Weak approximation in the rational coordinates \(p,X\) imposes these conditions together, including the physical real open. Only \(p\) is required to be globally rational in this control. [The real chambers and local reconstruction](WholeSquareParityFrameFiniteness.md#fixed-global-surviving-class-on-normalized-score-values)

## A denominator bound at every harmonic reduction

In the orientation \(u\equiv-1\bmod\ell\), (1) also gives
\[
  (v-1)(1-u-uQ)^2(2u-Q)=(1-u)Q(1+u)^3 .
\]
Let \(e=v_\ell(u+1)>0\) at \(\ell>3\). If the global cube \(Q=q^3\) does not reduce to \(-2\), the two factors \(1-u-uQ,\ 2u-Q\) both have order \(\min(0,3v_\ell(q))\). For integral \(Q\) their residues are \(Q+2,-(Q+2)\). At a pole of \(Q\), dividing each by \(Q\) gives the unit residues \(1,-1\). Consequently
\[
 \frac{v_\ell(v-1)}3=e+v_\ell(q)-3\min(0,v_\ell(q))\ \ge e .
\]
This holds at **every** such harmonic reduction when \(2\) is a local noncube, including \(61\) where \(2^{20}=47\bmod61\). Relabel the frame for the other harmonic branches. On a cube-free model of the fixed twist, \(v_\ell(k)=0\) at a harmonic prime. The repeated reading is an étale parameter about its harmonic centre. The singleton reading minus the flex value has order three there. Thus the local denominator depth of \([3]P_s\) is at least the depth of \([6]P_r\) at these primes, independently of the valuation digit of the aligned twist. [Elliptic depth conventions](WholeSquareParityDenominatorSupport.md)

There is an exact way a shifted numerator can take over this divisibility. When \(d=v_\ell(Q+2)>0\), \(Q\) is a unit. If \(d<e\), the identities \(1-u-uQ=(Q+2)-(u+1)(Q+1)\) and \(2u-Q=-(Q+2)+2(u+1)\) give order \(d\) for both forms, so \(v_\ell(v-1)=3(e-d)\). If \(d\ge e\), the numerator of \(Q+2\) already contains the full \(\ell^e\). Combining both cases with the preceding formula yields
\[
 3e\ \le\ 3\max(0,v_\ell(Q+2))+\max(0,v_\ell(v-1)).
\]
The three global score roots permit this test in each orientation. It bounds the harmonic depth by two moving numerators. Neither has a finite prime support established on the full lifts.

For the specific twist \(k=24\), take \(G=(12,48)\) and the flex \(S=(0,24)\). The double of \(G\) reduces to a nonzero point with ordinate zero at \(61\), so \(\overline G\) has exact order four. A repeated mark \(P_r=[n]G+[a]S\) with \(n\equiv2\bmod4\) reduces to a harmonic point, since its negative double is a flex and its triple is nonzero. For a singleton \(P_s=[m]G+[b]S\) the preceding local rule forces \(4\mid m\). This excludes every other such index pair on a full rational tied grid, even when both pass the common 3-descent class test. The assertion holds inside this explicit subgroup without a generation or rank assumption on \(E_{24}(\mathbb Q)\).

## Simultaneous harmonic contacts at both marks

The distinction between prescribed local lifts and three global cubes holds even if one may choose the mark, permute the frame, and choose one of the three harmonic values separately on every grid. In the models with one global score root \(p\) and fixed global \([K]=[24]\), all **six** harmonic differences \(u-h,v-h\), \(h\in\{-1,1/2,2\}\), can simultaneously acquire a valuation \(1\bmod6\) at six different new primes. The model admits all nine cube roots at these primes and at any prescribed finite set of places. One can include the extra prime detecting all three shifted scores as in the preceding construction. This statement concerns rational cubed-score values with local lifts.

For the repeated mark let \(\lambda=(Y-24)/(Y+24)\) on \(E_{24}\), so \([4\lambda(1-\lambda)]=[24]\) and \(u=1/\lambda\). Start with multiples of the infinite-order \(G=(12,48)\). For each \(h\), a progression of indices keeping earlier local data still supplies infinitely many distinct multiples. Siegel on the elliptic curve with the finite fibre \(u=h\) removed gives a new good prime \(\ell>3\) at which some such multiple reduces to that fibre. Indeed otherwise all these multiples would be integral outside a fixed finite set relative to that divisor. The six harmonic and branch readings are permuted within their respective triples by all frame changes. Each point of the harmonic fibre is ordinary and lies in \(E[6]\), as follows from the duplication formula and translation by a flex. The reduction point has a unique \(6\)-torsion lift inside its residue disk. In the formal group at this lift, \(u-h\) is a uniformizer up to a unit. Multiplication by a positive integer \(m\equiv1\bmod6\) fixes the lift and increases the depth by \(v_\ell(m)\) at a good \(\ell>3\). Take \(m\equiv1\) modulo the earlier reduction periods, including the prime powers needed to preserve exact depths. The fresh \(\ell\) avoids this modulus, so CRT permits any desired nonnegative \(v_\ell(m)\). Choose the new depth \(1\bmod6\), and repeat for the next harmonic value. A progression of indices still preserves the chosen depths at all three primes. Its real points are dense on the connected real elliptic curve, so one can meet a physical real open and avoid any fixed finite list of ordinary exceptions. [Siegel and formal groups](https://doi.org/10.1007/978-0-387-09494-6)

Fix this \(u\) with \(u\notin\{0,1,\infty,-1,1/2,2\}\) and \(\Phi(u)\notin\{-1,1/2,2\}\). For each of the three singleton targets \(h\), choose a geometric root \(t\) of
\[
  \frac{u t^2(2t+2-u)}{(t+1-u)^2(2t+1)}=h .
\]
This degree-three map has critical values \(0,1,\infty,\Phi(u)\). Its derivative numerator is \(-2u(u-1)t(t+1-u)(t+1)(3t+2-u)\). The four critical values follow from (1), (2) or direct evaluation. Thus the roots over \(h\) are simple. They are finite since the value at infinity is \(u\). The three resulting opponent values are finite and nonzero. Their zero and pole locations lie above \(v=0,1,\infty\), and \(P=1\) would give \(3t+2-u=0\). The same holds for \(Q=1,R=1\) away from these coordinate boundaries. Distinct \(u\) and \(h\) also exclude an equal repeated and singleton reading. Choose an axial parameter with all four radicands finite and nonzero. In a finite number field adjoin these algebraic data and cube roots of the three scores and four radicands. A fresh completely split good prime gives an ordinary lift over \(\mathbb Q_\ell\). At this place \(P=-2+(u-2)/t\) is an invertible local coordinate, and \(p\mapsto p^3\) is étale. A perturbation of \(p\) gives \(v_\ell(v-h)=1\) while retaining all seven local cube roots. Use a separate prime for each \(h\).

At the earlier three primes and other prescribed finite places choose \(P\) close enough to \(1\), using that \(u\) avoids the exceptional values over \(\mathbb Q\). The open local choices, the optional prime with three shifted digits equal to one, and the real chamber can all be met by weak approximation in \(p,X\). Every anharmonic transformation is integral and étale at each of the three harmonic residues at these primes. Thus a change of frame preserves the detected depth after relabelling. The construction provides no single pair of global rational roots \(q,r\), or global axial roots.

## Remaining global condition

For a fixed physical \(k\), finiteness of any collection of tied primitive grids is therefore equivalent to a finite menu for at least one of the three shifted square or cubic classes per grid. Whether the three global score roots and the four **rational** axial roots force such a menu, or a harmonic menu directly, remains open at \([24]\) and in general.

The audited source SHA-256 is `a2d89fe2a5fe52bb6dbff969f0132f6c3377d32f007d9a92048974fff0d97963`. Its 60 declarations check (1), (2), duplication, first jets, the noncube contradiction, the real-direction group and residue arithmetic, the shifted-class and valuation identities, and the finite-score and full-lift transfers. The hypotheses of the transfers record the external Mordell–Lang pieces and projection splitting or ordinary tangent comparison, smooth-sextic finiteness, and the fixed-profile fibre. The analytic étaleness, CM isogeny calculation, Chebotarev and approximation steps are the written arguments above.
