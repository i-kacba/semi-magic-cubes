# Explicit profile counts for the two spectral denominators

Write the two labelled score triples as \((a,b,c)\) and \((x,y,z)\). The safe chart takes \((k,l)=(x,y)\) or \((y,x)\) and uses
\[
 \rho=-4\Delta/(z^3-l^3)^2\in(-1,0).
\]
Each chart is available on every sorted positive grid. The two values can coincide. A profile is the labelled projective sextuple of scores, so multiplying all six scores by one positive factor preserves it. A primitive grid has one profile, and its height is its largest root. [Physical charts](../lean/WholeSquareSpectralDenominator.lean)

## Two signed points recover the complete profile

Put \(A=k^3, B=l^3, C=z^3\), and take the opposite scores \(s=a,b\). Set
\[
 X_s=k/s,\qquad V_s=(2s^3-B-C)/(B-C),\qquad
 Y_s=(1-X_s^3)V_s.
\]
The equal sums and products of the cubed scores, and the signed second-symmetric difference \(-\Delta\) with this pivot parity, give
\[
 (1-X_s^3)(V_s^2-1)=\rho,qquad
 Y_s^2=(1-X_s^3)(1+\rho-X_s^3).
\]
The score ordering gives \(a<k<b\), so both \(1-X_s^3\) are nonzero and the two reads \(s^3/A=X_s^{-3}\) are different. The two signed ordinates therefore determine the line
\[
 V_s=\frac{2}{(B-C)/A}\frac{s^3}{A}
       -\frac{(B+C)/A}{(B-C)/A}.
\]
Its slope determines \((B-C)/A\) and its intercept determines \((B+C)/A\). The common sum gives \(c^3/A\). Positive cube roots give the normalized labelled sextuple. This uses the first and middle scores of the opposite parity even if \(b=c\), and preserves the chart label even if \(x=y\). The point attached to \(c\) is therefore unnecessary for the upper count. The signs in the chosen pair matter to the reconstruction. [Characteristic identity](../lean/WholeSquareSpectralNorm.lean) · [Physical pair and injectivity](../lean/WholeSquareSpectralCount.lean)

## A monic integral sextic and its exact discriminant

Write \(\rho=-m/n\) reduced, with \(0<m<n\). Put \(U=nX,W=n^3Y\). The curve becomes
\[
 W^2=(U^3-n^3)(U^3-n^2(n-m)).
\]
This model is monic of degree six. Each cubed root value is nonzero and the two values are distinct, so the factors are separable and disjoint. The curve has genus two. For \(F=(U^3-A_0)(U^3-B_0)\) with \(A_0B_0(A_0-B_0)\ne0\), the two factor discriminants are \(-27A_0^2,-27B_0^2\) and the resultant is \((A_0-B_0)^3\). The resulting discriminant here is
\[
 \operatorname{disc}(F)=3^6n^{22}m^6(n-m)^2\le3^6 n^{30}.
\]
Yu–Yuan–Zhou Theorem 1.7(2) at \(d=1,g=2\) gives at most \(10^{13}2^{33}6^{27/2}|\operatorname{disc}(F)|^{13/2}\) affine rational points. Thus with \(C_0=10^{13}2^{33}6^{27/2}3^{39}\) the exact estimate used is
\[
 \#C_\rho^{\mathrm{aff}}(\mathbf Q)
 \le C_0 n^{143}m^{39}(n-m)^{13}
 \le C_0 n^{195}.
\]
The points at infinity are outside the encoding. [Discriminant and integer exponents](../lean/WholeSquareSpectralCount.lean) · [Yu–Yuan–Zhou, Theorem 1.7(2)](https://arxiv.org/html/2602.01820v1)

For either chart and each \(\rho\) the profile count is at most the square of this point count. Summing over both chart labels and all reduced admissible parameters bounds the number of profiles at the smaller denominator at most \(B\) by
\[
 2 C_0^2\sum_{n=2}^{B}\ 
     \sum_{\substack{1\le m<n\\(m,n)=1}}
     n^{286}m^{78}(n-m)^{26}
 \le
 \boxed{\ 10^{26}2^{66}6^{27}3^{78}B^{392}\ }.
\]
For the last inequality use \(m,n-m\le n\le B\) and \(2\sum_{n=2}^B(n-1)=B(B-1)\). This is an upper bound on the number, and uses no bound for the heights of the points on the sextics. [Squared point-count transfer](../lean/WholeSquareSpectralCount.lean)

### A smaller exponent using the rational branch point

The two chosen abscissae avoid \(X=1\), so set \(T=1/(X-1)\) and \(V=nT^3Y\). The degree-five polynomial in the transformed equation is
\[
 F_5(T)=n(3T^2+3T+1)(mT^3+n(3T^2+3T+1)).
\]
It has leading coefficient \(D=3mn\). The equation \((D^2V)^2=D^4F_5(U/D)\) with \(U=DT\) is monic integral. In the original unscaled monic sextic the discriminant is \(3^6m^6(n-m)^2/n^8\) and the derivative at the root \(X=1\) is \(3m/n\). Inverting differences around that root removes its derivative squared from the discriminant. More explicitly, differences among the other five roots \(\alpha_i\) transform to differences of \((\alpha_i-1)^{-1}\), with the denominator canceled by the eighth power of the new leading coefficient. Multiplying the polynomial by \(n^2\) then multiplies the degree-five discriminant by \(n^{16}\). The last rescaling to a monic polynomial multiplies it by \(D^{12}\). Thus the monic odd model has exact discriminant \(3^{16}m^{16}n^{22}(n-m)^2\). [Odd chart in Lean](../lean/WholeSquareSpectralCount.lean)

Theorem 1.7(1) with \(d=1,g=2\) gives at most \(10^{13}2^{27}5^{21/2}3^{72} n^{99}m^{72}(n-m)^9\) points in the odd affine model. Both chosen marks are included. Squaring, bounding by \(n^{360}\) times the squared constant, and summing as before yields the additional profile bound
\[
 \boxed{\ 10^{26}2^{54}5^{21}3^{144}B^{362}\ }.
\]
The two estimates can be used with their minimum. [Yu–Yuan–Zhou, Theorem 1.7(1)](https://arxiv.org/html/2602.01820v1)

## A split genus-two quotient counts the lifts of a supplied profile

Each anchored rectangle ratio is the quotient of two scores sharing the complementary cell. They give the four deficits of a fixed profile. With the notation of the four-cube fibre, set \(L=1-r_{11}^3\) and \(t=1-g_{10}^{-3}\) for the normalized grid \(g_{00}=1\). Here \(r_{11}=a/x\) is the inverse of the first signed abscissa in the chart with pivot \(x\). The four inverse axial cubes are \(1-t,1-kt,1-L/t,1-M/t\). The ratio data and \(t\) determine all four positive roots uniquely and then all nine roots. [Fixed-profile reconstruction](WholeSquareFibreArithmetic.md#reconstruction-and-reciprocal-coordinates)

Take the product of the first and third inverse axial roots to obtain
\[
 u^3=(1-t)(1-L/t),\qquad w=2t-(1+L-u^3),\qquad
 w^2=u^6-2(1+L)u^3+(1-L)^2.
\]
The signed pair \((u,w)\) recovers \(t=(w+1+L-u^3)/2\). It therefore gives an injection of positive primitive lifts of a supplied profile into the affine rational points of this genus-two curve. The whole genus-82 curve maps to it with degree 27, because adjoining the product of two independent cube roots gives a cubic subfield over the \(t\)-line, and \(t\) is a rational function of the signed pair. Positivity avoids multiplying the point bound by the geometric degree. [Genus-82 field and degree](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Quotient and recovery algebra](../lean/WholeSquareSpectralCount.lean)

Write \(r_{11}=p/q\) reduced with \(0<p<q\) and \(e=q^3-p^3\). Scaling by \(U=qu,W=q^3w\) gives the monic integral sextic
\[
 W^2=U^6-2(q^3+e)U^3+(q^3-e)^2.
\]
Its two cubed root values have product \(p^6\) and squared difference \(16q^3e\). They are distinct and nonzero. Its discriminant is \(2^{12}3^6q^9e^3p^{12}\). The same YYZ specialization gives an explicit lift count
\[
  \#\{\text{positive primitive lifts}\}
    \le 2^{78}C_0 q^{117/2}e^{39/2}p^{78}
    \le 2^{78}C_0 q^{195}.
\]
This estimate is computable from one exact profile, including when its fibre has no lifts. It is also possible to use YYZ Theorem 1.2 directly at genus 82 with any certified upper bound for the Jacobian rank. That gives \(10^{13}82^{8}(1+5/(4\sqrt{82}))^{\mathrm{rank}}\) when the fibre has a rational point to choose as origin. The genus-two quotient avoids computing this rank. [Quotient discriminant](../lean/WholeSquareSpectralCount.lean) · [Yu–Yuan–Zhou, Theorems 1.2 and 1.7](https://arxiv.org/html/2602.01820v1)

## Heights, rank hypotheses, and a class criterion

The quotient is always bielliptic over \(\mathbf Q\). Substitute \(u=r_{11}U,w=r_{11}^3V\) to get \(V^2=U^6+sU^3+1\) with \(s=-2(1+L)/(1-L)\). The reciprocal involutions and their two rational degree-two elliptic quotients apply. If one quotient has certified rank zero, its torsion points and their lifts give an effective list. The bielliptic quadratic Chabauty computations in rank two require the rank and the certified local and Mordell–Weil computations in that method. Explicit Manin–Dem'janenko height bounds require low rank relative to independent maps to a common elliptic target. Splitting alone gives no such rank estimate. The original spectral curve also has the rational reciprocal charts when \(1+\rho\) is a rational sixth power. [Quotient maps](WholeSquareSpectralModuli.md#the-exact-map) · [Bianchi–Padurariu](https://arxiv.org/abs/2212.11635) · [Viada](https://arxiv.org/abs/1609.04615)

A sufficient class criterion uses two simultaneous menus. If \(-\rho=dA^2,\ 1+\rho=eB^6\) with \(d,e>0\) in fixed rational menus, then \((dA)^2=d-deB^6\), a fixed squarefree sextic of genus two for each pair of representatives. Faltings gives a finite exact \(\rho\) menu, and the profile and fibre arguments then give qualitative primitive finiteness. In particular a finite square-class menu for \(\Delta\) suffices on the slice with rational sixth-power split parameter \(1+\rho\) in a safe chart. YYZ also counts these parameters effectively: take positive integer representatives, pass to \(K=\mathbf Q(\sqrt{-de})\), divide the ordinate by \(\sqrt{-de}\), and scale \(B\) by \(e\) and that ordinate by \(e^3\). The resulting monic polynomial is \(U^6-e^5\), with coefficients in \(\mathbf Z\), degree six and nonzero discriminant. This gives a count for the parameter menu, while its elements' denominators remain without a bound from this count. One menu for \([\Delta]_2\) by itself leaves \(\rho\) variable on the earlier fixed-\(\Delta\) controls, even with simultaneous cube lifting at any prescribed finite set of primes. [Two class equations](../lean/WholeSquareSpectralCount.lean) · [Fixed-gap controls](WholeSquareSpectralLocal.md)

The explicit \(B\)-bound counts profiles. A supplied uniform bound \(q\le Q\) for their lift quotients would give at most \(2^{78}C_0^3 B^{392}Q^{195}\) primitive grids. Another way to count the lifts uniformly would be a certified rank bound independent of the profiles, using YYZ 1.2. Even a genus-only count of all points would give no height cutoff or terminating list. The monic sextic inputs concern all affine \(\mathbf Q\)-points, and the fixed-coefficient fibre admits arbitrary local denominator depths at new inert primes. If the spectral point sets and then the quotient point sets can be certified effectively for the concrete curves involved, the two injective reconstructions give the exact finite grid list and a height cutoff. With only \(B\), the unrestricted height problem on both stages remains open here. A global bound for the smaller spectral denominator itself is a further input. [Local denominator calculation](WholeSquareFibreArithmetic.md#exact-cancellation-and-the-common-cube-free-part) · [Uniform Mordell and explicit hyperelliptic counts](https://arxiv.org/html/2602.01820v1)

The moving fibre also gives a height control over bounded-degree number fields. Take the positive rational value table \(F_{ij}=s_i-t_j\) with \(s=(1,3,8)\) and \(t=(0,-4,-12)\). For \(v=1/N\) and large integers \(N\), apply \(u\mapsto u/(1-vu)\) to the six marks and renormalize the first cell to one. The new table is
\[
 F'_{ij}=F_{ij}(1-vs_0)(1-vt_0)/((1-vs_i)(1-vt_j)).
\]
It is positive and distinct for sufficiently large \(N\), by strictness at \(v=0\). Every cubed score acquires the same multiplier, which preserves the projective profile and both rational \(\rho\)'s. The eight nontrivial positive cube roots generate a real field of degree at most \(3^8\). The normalized value \(F'_{10}=3(N-1)/(N-3)\) has reduced denominator at least \((N-3)/6\), so the projective root height is unbounded. This control uses the full geometric fibre. A height bound over \(\mathbf Q\) must use rationality beyond those fibre equations. [Möbius fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Seed values](WholeSquareSpectralModuli.md#a-fixed-aggregate-control-with-growing-heights-on-every-card)

### A height cutoff with denominator support on both stages

Suppose in addition that a supplied finite set of primes supports the denominators of the two monic spectral abscissae and of the monic lift abscissa. The ordinate of each is then integral outside the same primes, since its square equals a monic integral polynomial at that abscissa. With \(S\) including the real place, put \(s=|S|\), \(Q_S=\prod_{p\in S,\ p<\infty}p\) and
\[
 A_S(M)=(24s)^{274752s}Q_S^{4320}M^{388800}.
\]
For either monic sextic with coefficients at most \(M^6\), Theorem 2.2 of Bérczes–Evertse–Győry gives logarithmic coordinate heights at most \(A_S(M)\). The spectral sextic satisfies this with \(M=B\) for \(B\ge2\). Undoing its scaling gives a multiplicative height bound \(T=B^3 3^{A_S(B)}\) on both coordinates of both marks. [Bérczes–Evertse–Győry, Theorem 2.2](https://arxiv.org/html/1301.7168v1#S2)

Writing \(H\) for multiplicative rational height, use \(H(fg),H(f/g)\le H(f)H(g)\) and \(H(f\pm g)\le2H(f)H(g)\). The two normalized cube reads have height at most \(T^3\), and the ordinates \(V_s\) at most \(T^5\). The recovered normalized difference and sum of the two branch scores cubed have heights at most \(T^{19}\) and \(T^{29}\), respectively. Each normalized cubed score then has height at most \(T^{50}\), hence each score ratio has height at most \(R=T^{100}\). The lift sextic satisfies the coefficient bound with \(M=R\), because \(q\le R\) and \(2(q^3+e)\le4R^3\le R^6\). Undoing its scaling gives \(H(u),H(w)\le J=R^3 3^{A_S(R)}\). The four deficits have heights at most \(R^4\), and \(H(k)\le R^8\) in the four-cube fibre notation. Recovery gives \(H(t)\le J^{12}\). The inverse axial cubes have heights at most \(J^{21}\), and every normalized grid entry then has height at most \(J^{43}\) by the reconstruction formula. Clearing the eight denominators and passing to the primitive grid gives the explicit bound \(Z\le J^{387}\). The stated denominator supports are additional hypotheses at both stages. [Reconstruction](WholeSquareFibreArithmetic.md#reconstruction-and-reciprocal-coordinates)

Lean checks the physical incidence, pair injectivity, the monic transformations, the discriminant identities after the two cubic factors, the parameter count exponent, and the quotient recovery. The point-count theorems, branch degrees, and the fibre and rank arguments use the cited results in the written proof. [Lean module](../lean/WholeSquareSpectralCount.lean) · [Kernel output](../evidence/WholeSquareSpectralCount.kernel.log)
