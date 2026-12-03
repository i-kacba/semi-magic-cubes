# The three-state chiral Potts curve and three chains of cubes

**PROVEN.** The coordinate identification is exact. The star–triangle scalar lives in a smaller field than the rapidity coordinates. Its determinant formula forces a cube of a fractional ideal on each pair, and a cube norm in \(\mathbf Q\). The first two-chain seed shows that the determinant quotient itself can be a noncube, even in the full coordinate field. The cube class of the pair is a quotient of two single-point classes, as one sees by using the rational point at infinity as the third rapidity.

**OPEN.** I found no obstruction to a third positive integral chain. The three genus-two quotients descend to explicit curves over \(\mathbf Q\) and provide a separate fixed-gap route. Their rational points and ranks were outside the computation in this pass.

## 1. Coordinates and weights

Write \(c=a+b\), and distinguish the grid coordinates \([X:Y:Z:W]\) from the rapidity coordinates \([A:B:C:D]\). Set
\[
k'=\sqrt{a/c},\qquad k=\sqrt{b/c},\qquad
h=(c/a)^{1/6},\qquad g=(b/c)^{1/6},\qquad
L=\sqrt[3]{c},\qquad M=\sqrt[3]{a},\qquad
\omega=e^{2\pi i/3}.
\]
All real radicals here are positive. **PROVEN.** An isomorphism to the chiral Potts curve is
\[
[X:Y:Z:W]\longmapsto[Z:-hY:-hgX:gLW].
\]
Indeed \(A^3+k' B^3=Z^3-Y^3=bW^3=kD^3\) and \(k'A^3+B^3=-k^2 X^3/k'=kC^3\). The inverse undoes the permutation and scalings. On the cubed-coordinate line the coordinate zeros, in the order \(A,B,C,D\), are \(t=-c,-a,0,\infty\), with \(t=X^3/W^3\). In the cross-ratio convention \((r_C-r_B)/(r_C-r_A)\) when \(r_D=\infty\), they give \(a/c=k'^2\). The map to the \(t\)-line has geometric degree 27 with four branch values of index 3, giving \(2g(C_{a,b})-2=27(-2)+4\cdot18=18\). [Perk, §2.3, equations (22)–(23)](https://arxiv.org/abs/1511.08526)

**PROVEN.** Including \(\omega\), the coordinate field for this normalization is
\[
K_{\rm dict}=\mathbf Q(\omega,h,g,L)
  =\mathbf Q\bigl(\omega,\sqrt[3]{a},\sqrt[3]{b},\sqrt[3]{c},
                             \sqrt{c/a},\sqrt{b/c}\bigr).
\]
Here \(L/h^2=M\), \(g^2 L=\sqrt[3]{b}\), and a sixth root is the square root divided by the cube root of the same ratio. All normalized weights descend to \(K=\mathbf Q(\omega,M,L)\), for points with rational grid coordinates.

Use \(p=(x_p,y_p,z_p,w_p)\) and similarly \(q,r\), with \(w_p=1\) for a grid row. For the ordered pair \(pq\) put \(U=x_p y_q,\ V=y_p x_q,\ P=z_p w_q,\ Q=z_q w_p\), and define
\[
E_{pq,j}=Lw_p y_q-\omega^j z_p x_q,\quad
G_{pq,j}=U-\omega^j V,\quad H_{pq,j}=P-\omega^j Q .
\]
The following are weights in the nine roots of the three rows, with indices modulo 3 and empty products equal to one:
\[
W_{pq}(n)=\prod_{j=1}^n\frac{E_{pq,j}}{E_{qp,j}},
\qquad
B_{pq}(n)=\overline W_{pq}(n)
   =\prod_{j=1}^n\frac{M\omega H_{pq,j-1}}{G_{pq,j}}.
\]
The bar in \(\overline W_{pq}\) denotes the second weight. Complex conjugation below is written explicitly. Substituting into the projective weights (22) cancels \(h,g\) using \(L/h^2=M\). Each factor is bilinear in two projective rows, with the displayed phase and radical coefficients. [Perk, equation (22)](https://arxiv.org/abs/1511.08526)

## 2. Star–triangle and its scalar

**PROVEN.** With external spins \(s,t,u\in\mathbf Z/3\), the star–triangle equation in these weights is
\[
\sum_{d=0}^2 B_{qr}(t-d)\,W_{pr}(s-d)\,B_{pq}(d-u)
 =R_{pqr}\,W_{pq}(s-t)\,B_{pr}(t-u)\,W_{qr}(s-u).
\tag{ST}
\]
It is the chiral Potts identity on a dense open set of \(C_{a,b}^3\), then a rational identity after clearing denominators. In particular the identity applies to three generic real cube-root chains on the same curve. Setting the spins to zero gives the exact scalar
\[
R_{pqr}=1+B_{qr}(2)W_{pr}(2)B_{pq}(1)
            +B_{qr}(1)W_{pr}(1)B_{pq}(2).
\]
In each nonconstant term the powers of \(M\) multiply to \(a\). Hence for rational grid points \(R_{pqr}\in K_0=\mathbf Q(\omega,L)\). [Original 1987 solution](https://doi.org/10.1016/0375-9601(87)90065-X) · [1988 projective parametrisation](https://doi.org/10.1016/0375-9601(88)90896-1) · [Au-Yang–Perk, equations (3) and (11), with relabelled lines](https://arxiv.org/abs/1601.01014)

**PROVEN.** Let \(\mathcal D_{pq}\) be the determinant of the circulant \((B_{pq}(i-j))_{i,j=0}^2\), and \(S_{pq}=W_{pq}(1)W_{pq}(2)\). In the conventional determinant normalization,
\[
 f_{pq}^{\,3}=\frac{\mathcal D_{pq}}{S_{pq}},\qquad
 \mathcal D_{pq}=1+B_{pq}(1)^3+B_{pq}(2)^3-3B_{pq}(1)B_{pq}(2),
 \qquad
 R_{pqr}^3=\frac{f_{pq}^{\,3}f_{qr}^{\,3}}{f_{pr}^{\,3}} .
\tag{1}
\]
For the last equality, fix \(s\) in (ST) and take the determinant with row \(t\) and column \(u\). The matrix on the left is a product of two circulants and a diagonal matrix. On the right one circulant lies between two diagonal matrices. Their determinants are the stated \(S\) and \(\mathcal D\). Formulas (1) specify the cube of each \(f\). The displayed spin-zero sum fixes the phase of \(R\). [Baxter, determinant and products in equation (35)](https://arxiv.org/abs/cond-mat/0212075) · [Matveev–Smirnov, normalization-factor proof, publisher abstract](https://doi.org/10.1007/BF01039310)

An equivalent factor formula is useful for valuations. Write \(\lambda_j=\sum_n B_{pq}(n)\omega^{jn}\), and \(J_{p,j}=U-M\omega^j P,\ J_{q,j}=V-M\omega^j Q\), with the ordered pair understood. Fourier transforming the weight recurrence \( (U-\omega^n V)B(n)=M\omega(P-\omega^{n-1}Q)B(n-1)\) gives \(J_{q,j+1}\lambda_{j+1}=J_{p,j+1}\lambda_j\). Therefore
\[
 f_{pq}^{\,3}=\lambda_0^3
 \frac{J_{p,1}^2J_{p,2}\,E_{qp,1}^2E_{qp,2}}
      {J_{q,1}^2J_{q,2}\,E_{pq,1}^2E_{pq,2}} .
\tag{2}
\]
For \(w_p=w_q=1\), put \(t_i=x_i^3\) and \(D_{pq}^{*}=ac-t_pt_q\). The product of either pair of \(J\)-families over all three phases is \(-D_{pq}^{*}\).

**CHECKED.** The companion script uses 100-digit decimal coefficients in the basis \(1,\omega\). With \(a=7,c=19\) and \(x=1,2,4\), it builds \(y=\sqrt[3]{x^3+a},z=\sqrt[3]{x^3+c}\) and checks all 27 spin triples in all six rapidity orders, including (1). The largest absolute residual was \(5.24\cdot10^{-99}\). Replacing the third rapidity by \(\infty=[1:1:1:0]\) gave \(3.71\cdot10^{-98}\). The first integer seed with \(\infty\) gave \(1.50\cdot10^{-96}\). [verify.py](../../vectors/potts/verify.py)

## 3. Valuations and common primes

**PROVEN.** Let \(p,q\) be distinct positive rational affine chains. Then \(D_{pq}^*\ne0\). Otherwise \(x_q^3=ac/x_p^3\), so \( (y_q x_p/z_p)^3=a\) and \((z_q x_p/y_p)^3=c\). A positive gap between rational cubes cannot itself be a rational cube by Fermat's last theorem for exponent 3. The same argument applies to each of \(a,b,c\). Also \(t_p-t_q\ne0\). Thus every factor of the following products is nonzero for distinct such chains:
\[
 \prod_{j=0}^2 E_{pq,j}=\prod_{j=0}^2 E_{qp,j}=D_{pq}^{*},\qquad
 \prod_j H_{pq,j}=t_p-t_q,\qquad
 \prod_j G_{pq,j}=a(t_p-t_q).
\tag{3}
\]
These equalities follow by cubing the two terms in each binomial and hold before imposing rationality. The nonvanishing conclusion uses rationality.

**PROVEN.** For integral chains, (3) gives an exact support test for any prime ideal of \(K\) above a rational prime \(\ell\). At least one \(E\)-factor in either direction vanishes modulo the ideal exactly when \(t_pt_q\equiv ac\bmod\ell\). Some \(H\)-factor vanishes exactly when \(t_p\equiv t_q\bmod\ell\). Some \(G\)-factor vanishes exactly when \(a(t_p-t_q)\equiv0\bmod\ell\). For \(\ell\nmid ac\), the \(E\)-incidence condition has \(t_p,t_q\ne0\) and connects the residue \(t_p\) to \(ac/t_p\). Two such incidences on \(pq,pr\) force \(t_q=t_r\), so the remaining edge has an \(H\)- and a \(G\)-incidence. Three \(E\)-incidences occur exactly when the three \(t\)-residues agree and square to \(ac\). An \(E\)-incidence and an equality incidence at the same vertex force the second \(E\)-incidence. If \(\ell\mid ac\), the \(E\)-incidence means one or both \(t\)-residues are zero. If \(\ell\mid a\), all three edges have a \(G\)-incidence. These rules describe support across the three edges directly on the cubed-coordinate line.

**PROVEN.** The following rule refines support to individual phases and valuations, including bad and ramified primes. For a normalized additive valuation \(v\) at a prime of \(K\), factor any one family as \(F_j=A-\omega^j B\), and let \(m=\min(v(A),v(B))\), \(s=v(1-\omega)\). When the two input valuations differ, every \(v(F_j)=m\). When they agree, each \(v(F_j)\ge m\). The difference of any two factors has valuation \(m+s\). Hence the three valuations are equal, or a unique phase has valuation greater than \(m+s\) and the other two have valuation \(m+s\). Use \(v(A^3-B^3)\) for their sum. The exceptional phase is determined by the congruence \(A/B\equiv\omega^j\) to precision strictly greater than \(s\). Away from 3, it is the unique matching residue phase after removing the common uniformizer power. At 3, the three phases coincide modulo the residue field and \(s=v(3)/2\). This rule applies also to the \(J\)'s in (2). For example, with all inputs units, \(E_{pq,j}=E_{pr,k}=0\) in the residue field implies \(G_{qr,k-j}=0\). With \(\ell\ne3\), vanishing phases of \(G_{pq,j}\) and \(G_{qr,k}\) add to the \(G_{pr,j+k}\) phase when \(x_i,y_i\) are units. The same rule holds for \(H\) when the three \(z_i\) are units.

These congruences use integral reduction at the relevant prime. They allow collisions of two or all three reductions. At each completion an integral positive-rational chain has a \(p\)-adic neighborhood of integral chains, since each nonzero cube remains a cube after multiplying by sufficiently small principal units. Thus local conditions allowing coincident reductions cannot exclude a distinct third local point by themselves.

## 4. Cube classes, norms, and positivity

**PROVEN.** For a rational affine chain define the following element of \(K^\times\):
\[
 A_p^*=(y_p-M\omega)^2(y_p-M\omega^2)
                  (L-z_p\omega)^2(L-z_p\omega^2).
\]
In \(K^\times/K^{\times3}\) one has
\[
 [f_{pq}^{\,3}]=[A_q^*/A_p^*].
\tag{4}
\]
In fact (2) for \(q=\infty\) gives \(f_{p\infty}^{\,3}=\lambda_0^3(-\omega)x_p^6/A_p^*\), and (1) at \(p,q,\infty\) cancels the class of \(-\omega\). All required factors are nonzero: the \(E,J\) products for \(p,\infty\) are signed powers of \(x_p\), and the Fourier recurrence with nonzero \(J\)'s forces either all \(\lambda_j\) nonzero or all zero. The latter is excluded by \(B(0)=1\). This also ensures \(\mathcal D_{pq}\ne0\) on the positive rational pairs.

The two families defining \(A_p^*\) have phase products \(y_p^3-a=x_p^3\) and \(c-z_p^3=-x_p^3\). With the valuation rule above, their three valuations are congruent modulo 3, including at the primes over 3. In the exceptional-phase case, the difference between the high valuation and the two common ones is divisible by 3 since the sum is \(3v(x_p)\). The weighted sums with coefficients \(2,1\) are therefore multiples of 3. By (4) every finite valuation of \(f_{pq}^{\,3}\) in \(K\) is a multiple of 3. Equivalently its principal fractional ideal is a cube. At a prime away from 3, remove that cube of a uniformizer. Adjoining a cube root of the remaining unit is unramified since the polynomial of the unit has separable reduction. The cube-class condition from (ST) for any three pairs telescopes using (4).

**PROVEN, seed counterexample.** The cube of an ideal is weaker than a cube of an element. On \((a,c)=(721,35929)\) take \(p=(2,9,33)\), \(q=(15,16,34)\). At a prime above 379, use the residues \((\omega,M,L)=(51,168,48)\). The cube roots of \(a,c\) are independent over \(\mathbf Q(\omega)\) by their valuations at 7 and 19, so these compatible roots specify a reduction of \(K\). The denominators are units and
\[
 (W(1),W(2),B(1),B(2))=(150,254,93,229),\qquad
 \mathcal D=275,\qquad f_{pq}^{\,3}=333\bmod379 .
\]
Since \(333^{126}=327\bmod379\), the element is a noncube. This reduction extends with \(h=140,g=25\) to \(K_{\rm dict}\). The cube-root radicands \(a,b,c\) have independent supports at \(7,163,19\), respectively. The two square-root ratios are independent over \(\mathbf Q(\omega)\) by the same primes and remain so over the odd-degree cube-root extension. These independences justify the compatible choice of roots for the larger field. A purported cube root of this local unit would be a unit and would give a cube root in the residue field. [verify.py](../../vectors/potts/verify.py)

**PROVEN.** Set \(E=\mathbf Q(\omega)\), \(d=[K:E]\), so \(d\) is 3 or 9 when a positive rational chain exists. Since \(L^3=c\) is a noncube, \(N_{K/E}(E_{pq,j})=(D_{pq}^*)^{d/3}\) for each phase and each direction. Thus \(N_{K/E}(W_{pq}(n))=1\). For \(H_j,G_j\) the quadratic norms from \(E\) of the untwisted factors are \((P-Q)^2,(U-V)^2\). For either twisted phase they are \(P^2+PQ+Q^2,U^2+UV+V^2\). Together with \(N_{K/E}(M)=a^{d/3}\) these give the individual norms of the barred weights. Unit norm of \(W\) does not give integral weights. On the same seed at the prime \((\ell,\omega,L)=(1129,387,666)\) of \(K_0\), the numerator of \(W_{pq}(1)\) is 860 modulo 1129 and the denominator vanishes. Hence \(W_{pq}(1)\) has negative valuation there. [verify.py](../../vectors/potts/verify.py)

**PROVEN.** The pair inversion relation is \(B_{pq}*B_{qp}=\rho_{pq}\delta_0\) for cyclic convolution. For real positive grid chains, \(B_{qp}(n)=\omega^n\operatorname{conj}(B_{pq}(n))\). In particular \(\rho_{pq}=|\lambda_1|^2\). To evaluate it, use (3) to write \(B(2)=\omega^2 (U-V)/(M(P-\omega^2 Q))\), and \(B(1)=M\omega(P-Q)/(U-\omega V)\). In the coefficient at zero the result simplifies to
\[
 \rho_{pq}=\frac{3(P^2V^2+PQUV+Q^2U^2)}
                 {(P^2+PQ+Q^2)(U^2+UV+V^2)} .
\]
The denominator minus the numerator is \((P-Q)(U-V)(UP+2UQ+2VP+VQ)\). For positive chains, \(z\) and \(x/y\) are both increasing in \(t=x^3\). Thus \(0<\rho_{pq}<1\) on distinct positive chains. The first seed gives \(\rho_{pq}=77633427/79356823\). [Au-Yang–Perk, equations (5)–(10)](https://arxiv.org/abs/1601.01014)

Here \(\mathcal D_{pq}\in E\) for rational grid points because the phase \(M\mapsto\omega M\) permutes the Fourier eigenvalues. The determinant of the inversion relation and complex conjugation give \(N_{E/\mathbf Q}(\mathcal D_{pq})=\rho_{pq}^3\). Combining with (1) yields
\[
 N_{K/\mathbf Q}(f_{pq}^{\,3})=\rho_{pq}^{3d},
 \qquad
 N_{K/\mathbf Q}(R_{pqr})=
  \left(\frac{\rho_{pq}\rho_{qr}}{\rho_{pr}}\right)^d .
\]
The latter formula also holds in \(K_0\) with exponent 3. In particular \(f_{pq}^{\,3}\) lies outside the algebraic integers for every distinct positive rational pair. For the scalar, write \(u=\log(P/Q)\), \(v=\log(U/V)\) for an increasing pair. Then \(\rho=3(1+2\cosh(u-v))/((1+2\cosh u)(1+2\cosh v))\) strictly decreases in each positive variable. For example its logarithmic derivative in \(u\) is \(h'(u-v)-h'(u)<0\) where \(h(x)=\log(1+2\cosh x)\) is strictly convex. If \(q\) is an extreme of the three ordered roots, the longer of \(pq,qr\) contains the interval \(pr\). Thus \(0<N(R_{pqr})<1\) in that orientation, which again excludes algebraic integrality. The rational cube norm of \(f_{pq}^{\,3}\) is compatible with the noncube residue example.

At the positive real choices of \(M,L\), the determinant has modulus \(\rho_{pq}^{3/2}\) and \(|S_{pq}|=W_{pq}(2)^{3/2}\). Thus the usual complex modulus of the scalar satisfies
\[
  |R_{pqr}|^2=
  \frac{(\rho_{pq}/W_{pq}(2))(\rho_{qr}/W_{qr}(2))}
       {\rho_{pr}/W_{pr}(2)} .
\]

**PROVEN.** The usual physical positivity condition requires ordered phases on the unit circle. Here the two standard affine rapidity coordinates are \(\xi=A/D=z/(gL)>1\) and \(\eta=B/C=y/(gx)>1\). The positive grid lies outside that regime. More directly \(W(2)=|W(1)|^2>0\), but \(W(1)\) is real only when \(y_p z_p/x_p=y_q z_q/x_q\). Cubing gives \(t_p=t_q\) or \(t_pt_q=ac\), both excluded on distinct positive rational chains. Its phase lies in \((-\pi/3,\pi/3)\) since each binomial \(L y-\omega z x\) has phase in \((-\pi/3,0)\), so a spin-character twist by \(\omega^m\) cannot make \(W(1)\) positive either. **CHECKED.** For the real sample in §2, \(R=1.123839534831-0.000019452874\,\omega\) to the displayed precision. There is no positive-real summation argument for (ST) in this normalization. [Baxter, physical regime after equation (3)](https://arxiv.org/abs/cond-mat/0212075)

## 5. Which other exact results reach the arithmetic?

**Inversion relations — PROVEN.** The pointwise reflection \(W_{pq}(n)W_{qp}(n)=1\) and the circulant inversion already account for the determinant/norm identities above. They involve two rapidities and hold over the generic curve. The nontrivial consequences for positive rational points are the norm range and the failure of algebraic integrality. Their sign proof uses actual ordering of roots. Any use as a three-point obstruction requires an additional global arithmetic statement. [Au-Yang–Perk, §3](https://arxiv.org/abs/1601.01014)

**Transfer matrices — PROVEN as algebraic identities.** Chiral Potts fusion and the \(T\widehat T,\tau^{(2)}T\) relations compare transfer matrices at related spectral parameters. One rapidity can be fixed and the other varied on the curve or a quotient. These identities apply to arbitrary complex rapidities on their domain and supply no new condition on three rational points. Even their eigenvalues need not descend to the field of the matrix entries. [Baxter, generalized transfer relations](https://arxiv.org/abs/cond-mat/0409493) · [Roan, §§3–6](https://arxiv.org/abs/cond-mat/0410011)

**Hyperelliptic parametrisation and descent — PROVEN.** Roan describes three degree-nine unramified genus-\(N-1\) quotients, and Baxter uses hyperelliptic or elliptic functions to express combinations of rapidities and observables. Matveev–Smirnov's publisher abstract confirms a normalization proof, a period matrix, theta decomposition and Picard–Fuchs equations on the associated \(N=3\) model. Their full text was inaccessible. On the grid twist the three degree-nine genus-two maps descend directly to \(\mathbf Q\). For \(v=xy/z,\ xz/y,\ yz/x\), respectively, the equations after eliminating \(t=x^3\) are
\[
\begin{array}{c|l|l}
 v & v^3 & H^2\\ \hline
 xy/z & t(t+a)/(t+c) & v^6+(4c-2a)v^3+a^2\\
 xz/y & t(t+c)/(t+a) & v^6+(4a-2c)v^3+c^2\\
 yz/x & (t+a)(t+c)/t & v^6-2(a+c)v^3+b^2 .
\end{array}
\]
In the first two rows \(H=2t+a-v^3,\ 2t+c-v^3\), respectively. In the third \(H=2t+a+c-v^3\). These identities are the discriminants of the quadratic equations for \(t\). Over \(\overline{\mathbf Q}\) the associated cyclic cubic covers of the \(t\)-line branch at all four places, giving genus two and quotient degree nine. A rational quotient point lifts to a positive rational chain exactly when recovered \(t,t+a,t+c\) are positive rational cubes, with the positive \(v\) given by the formula. Integral lifts additionally require all three roots integral. A fixed-fiber rational-point computation on any one quotient would therefore test the third-chain question. The complex parametrisation alone supplies no count of rational lifts. [Roan, equations (26)–(27)](https://arxiv.org/abs/cond-mat/0410011) · [Baxter, §3](https://arxiv.org/abs/cond-mat/9808120) · [Matveev–Smirnov, publisher abstract](https://doi.org/10.1007/BF01039310)

**Rapidity automorphisms — PROVEN for the deck and Klein symmetries.** The diagonal cube-root actions are invisible on the cubed line. For a positive affine rational chain, another member of such a deck orbit is rational only if the projective point is unchanged. The three nontrivial Klein permutations of the branch points act on \(t\) as \(ac/t,\ -a(t+c)/(t+a),\ -c(t+a)/(t+c)\). Substituting the resulting \(t'\) into \(t',t'+a,t'+c\) shows respectively that rational cube values require \(a,c\), or \(a,b\), or \(b,c\) to be cubes. For the second map, for example, \(t'=-a(z/y)^3\) and \(t'+c=b(x/y)^3\). The exponent-three gap argument excludes these lifts from a positive rational chain. Rapidities related by lattice symmetries therefore provide no missing positive rational chain through these actions. [Roan, equations (1.1)–(1.3) and §3](https://arxiv.org/abs/1301.5260)

**Quantum groups — CHECKED in the cyclic-representation literature.** The Bazhanov–Stroganov construction uses cyclic root-of-unity representations of the six-vertex Yang–Baxter algebra to obtain the chiral Potts intertwiners. The restriction on central parameters pertains to existence of the representations/intertwiners over the complex spectral curve. It is an algebraic relation on the parameters and has no built-in restriction to rational cube roots or lattice points. An integral-form argument would need an extra property beyond existence of the rational-function intertwiners. Equations (2)–(4) show the limitation of a determinant-only attempt. [Bazhanov–Stroganov](https://doi.org/10.1007/BF01025851) · [Roan, §§2–3](https://arxiv.org/abs/cond-mat/0410011) · [Finite cyclic representations and form factors](https://arxiv.org/abs/1309.4701)

**Superintegrability — PROVEN exclusion for this slice.** In Roan's special rapidity \(\lambda_p=(D_p/C_p)^3=1\). On the positive grid \(\lambda_p=-k'c/t_p<0\), independently of the third-root phase choices. The superintegrable spectral degeneracies therefore concern a different choice of rapidity, with no restriction on three rational grid points. [Roan, after equation (35)](https://arxiv.org/abs/cond-mat/0410011)

**Free energy and order parameter — CHECKED in the derivations.** The former comes from a selected thermodynamic eigenvalue and analytic continuation of inversion and functional relations. Baxter's spontaneous order parameter is \(k^{j(3-j)/9}\) for \(j=1,2\), depending on the modulus alone. The generalized order parameter with a broken rapidity line does depend on special rapidity variables, and Baxter's \(N=3\) parametrisation expresses a function occurring in the derivation. These formulas concern analytic or thermodynamic data. They give no integer-valued observable of three arbitrary positive grid rapidities that can be compared with the norm bounds. [Baxter, inversion/free energy](https://arxiv.org/abs/cond-mat/0212075) · [Order parameter, equation (36)](https://arxiv.org/abs/cond-mat/0510683) · [Generalized \(N=3\) order parameter](https://arxiv.org/abs/cond-mat/0601325)

## 6. Controls, literature, and judgment

**CHECKED.** Recovered two positive chains with \(z\le20{,}000\) for each of the 6,355 input pairs. For each divisor \(d=y-x\) of \(a\) with \(d^3<a\), \((6x+3d)^2=12(a/d)-3d^2\) determines the only candidate. A table of cubes tests \(x^3+c=z^3\). All 6,355 controls satisfied \(D_{pq}^*\ne0\), the product identities checked in the script and \(0<\rho_{pq}<1\) by exact integer and fraction arithmetic. The noncube and nonintegral-weight counterexamples both come from the first control. [verify.py](../../vectors/potts/verify.py)

**CHECKED, literature scope.** The generalized Fermat identification itself is established. Matveev–Smirnov explicitly call the curve generalized Fermat. Roan identifies the family over the rapidity modulus with a degree-six Fermat surface and treats its automorphisms and quotient fibration. Carvacho–Hidalgo–Quispe §6.3 study the exact type \((3,3)\), obtaining four genus-one and three genus-two quotients and a splitting into elliptic factors over \(\mathbf C\). Over \(\mathbf Q\) the four genus-one and three genus-two quotient maps are available directly on the grid twist. The further elliptic splittings over \(\mathbf C\) require care with their field of definition. Davies–Neeman's publisher record identifies a study of the algebraic geometry of the three-state curve. I checked the publisher abstract only. [Matveev–Smirnov](https://doi.org/10.1007/BF01039310) · [Roan, §3](https://arxiv.org/abs/1301.5260) · [Carvacho–Hidalgo–Quispe, §6.3 and Theorem 6.2](https://arxiv.org/abs/1507.02903) · [Davies–Neeman](https://doi.org/10.1007/BF02773383)

**CHECKED, adjoining arithmetic literature.** Searches found work on arithmetic models and fields of moduli of generalized Fermat curves, and finite-field point counts for related plane models. The type \((3,3)\) model here admits the elementary count \(\sum_{t\in\mathbf F_\ell}n_3(t)n_3(t+a)n_3(t+c)+\gcd(3,\ell-1)^2\) at \(\ell\nmid3abc\), where \(n_3(u)\) counts cube roots in the field. For \(\ell\equiv2\bmod3\) this equals \(\ell+1\). The Mahler-measure link for a chiral \(sl(n)\) Potts free-energy integral is another verified contact with number theory. It involves a Laurent polynomial and no chain of cubes. [Reyes-Carocca, field of moduli](https://arxiv.org/abs/1609.04898) · [Fanali, finite-field results in a related class](https://doi.org/10.1142/s1793042112500650) · [An integral arising from the chiral \(sl(n)\) Potts model](https://arxiv.org/abs/1208.3345)

**OPEN, priority.** Targeted arXiv and Crossref searches for chiral Potts plus arithmetic, Diophantine, rational points and cubes, and for arithmetic of generalized Fermat curves, did not locate a paper connecting (ST) to this same-gap cube problem. Search coverage is limited, especially older articles and results indexed under other names. The verified prior literature supports the geometric identification and quotient constructions. It does not settle whether the integral-grid use has appeared before. [arXiv arithmetic query](https://arxiv.org/search/?query=%22chiral+Potts%22+arithmetic&searchtype=all) · [arXiv Diophantine query](https://arxiv.org/search/?query=chiral+Potts+Fermat+Diophantine&searchtype=all) · [Exact problem](https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes)

**Judgment.** The pair coprimality ideas reduce to the equality and reciprocal congruences in (3). The scalar's cube obstruction reduces to a quotient of single-point classes, and its norm defeats an algebraic-integer bound. Physical positivity fails even for the untwisted real grid slice. These are concrete dead ends for an obstruction from (ST) alone. For a fixed \((a,c)\), a tractable quotient Jacobian rank could make a genus-two rational-point or descent calculation effective, followed by the explicit cube-lift test. Turning that fixed-fiber method or the single-point Kummer constraints into a uniform bound of two positive integral chains remains open.
