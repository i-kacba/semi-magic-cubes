# Denominator primes and elliptic images of shifted rows

A prime common to the denominators of two distinct fully cubical shifts proves independence modulo torsion of those **two marks** on each of the three sextic Jacobians and in their trace-zero groups. The prime can be 2, 3 or a prime of bad reduction. Dependence on any one of the three quotients therefore forces the two row widths to be coprime. A single nonintegral shift gives a nontorsion mark on each. The three reciprocal coordinate traces recover the duplication abscissa on one Legendre curve and its two translates by the fixed gaps. The field of one individual abscissa detects the rationality of the ninth root. These implications leave open an effective bound on the individual widths at fixed primitive polar coordinate \(V\). [Denominator transfer](../lean/WholeSquareSexticDenominators.lean) · [Independent formal-group calculation](WholeSquareSexticDenominatorAudit.md)

## The correct targets

Divide all root entries by the content \(d\) of the marked row in a primitive integral grid. The marked roots become integral. For an ordering of columns let \(h=y^3-x^3,\ k=z^3-x^3,\ t=x^3\) in a translated row. The same signed integer gaps work in all rows. The three denominator choices give the three sextics \(C(h,k)\). For \(u=xy/z,\ v=2t+h-u^3,\ \tau^3=h,\ \kappa=4(k-h)/h\), the actual elliptic point and its plus-infinity value are
\[
 P=\left(\frac{\kappa\tau u}{(u+\tau)^2},\frac{\kappa v}{(u+\tau)^3}\right),\qquad
 T=(0,\kappa)\in E[3],\qquad E:Y^2=X^3+(3X-\kappa)^2.
\]
Use the isogeny from \(J(C)\) to the connected kernel of the trace from the restriction of scalars of this \(E\) over \(F=\mathbb Q(\tau)\). In particular \(P-T\) is the corresponding Abel image. The reverse quartics \(E_{ij}:w^2=P_{q_i}P_{q_j}\) carry a separate physical character \([-3]\). [Elliptic map, pullback and trace isogeny](WholeSquareShiftCurve.md) · [Six reverse characters](WholeSquareSelmerIncidence.md)

There is no generic geometric homomorphism other than zero from a shifted Jacobian to any of these six reverse elliptic factors. Fix the positive marked row \(1,2,4\) and vary the other two starts independently on the connected covers obtained by adjoining the three cube roots at each start. The nine roots are retained. The shifted \(E\) is constant on this slice and \(J(C)_{\overline{\mathbb Q}}\) is isogenous to \(E^2\). For any pair of row slopes, let the two chosen rows coalesce on the positive branch. Their slopes tend to the same \(q\in(0,1)\); the mixed invariant tends to \(-2\,\mathrm{radSq}(q)\) and the marked cross-ratio invariant \(J\) to 1. For a pair of column slopes, instead let the last row approach the middle one with uniformizer \(s\) in the start. In each column \(1-q=s a(s)\) with \(a(0)\ne0\), by differentiating its nonzero cube root and dividing by its nonzero width. For the other column write \(1-r=s b(s)\). After reflection, the numerator and denominator of \(J\) have leading term \(64a(0)^2 b(0)^2s^4\). Again \(J\) tends to 1. Inside the positive locus the four distinct branch points have \(J\ne1\). The Legendre \(j\) is finite there and has a pole at this degeneration. A generic isogeny would yield a modular polynomial identity, impossible on this slice with constant shifted and varying reverse \(j\). Special fibers may admit isogenies. [Moduli and cross ratios](SlopeQuarticReverseModuli.md) · [Collision calculations](../lean/WholeSquareShiftDisk.lean)

At \(p>3,\ p\nmid hk(k-h),\ p\equiv2\bmod3\), the cubic field has a degree-one completion. There the shift mark above any width pole reduces to \(T\). The odd-order point and every point of the formal kernel are locally divisible by 2. On the rational physical reverse mark \([-3]\) is nonsquare at \(p\). This prevents an aligned local group homomorphism carrying the former mark to the latter. Translations and isolated coincidences at other primes are outside this argument.

## Two marks in the infinity disk

Write \(w_i\) for the common reduced denominator of the three roots in shifted row \(i\). At \(p\mid w_i\) all three root valuations are \(-e_i=-v_p(w_i)\), because their cubes differ by integral gaps. Each of \(xy/z,xz/y,yz/x\) also has valuation \(-e_i\). Put \(s=1/u,\ T_0=t s^3,\ W=v s^3\). The exact identities
\[
 T_0^2+(hs^3-1)T_0-ks^3=0,\qquad
 T_0=(t+k)/(t+h),\qquad W=2T_0+hs^3-1
\]
show that \(T_0\equiv1\bmod p\). The derivative in \(T_0\) at infinity is 1. Implicit coefficient recursion gives \(T_0\in1+s^3\mathbb Z_p[[s^3]]\), hence \(W^{-1}=\sum c_n s^{3n}\) is integral with \(c_0=1\). Distinct starts in this disk have distinct \(s\) because the other root of the displayed quadratic reduces to zero. This also distinguishes the dyadic branch. [Integral chart](../lean/WholeSquareShiftDisk.lean)

Write \(I_0(s)=\int_0^s ds/W,\ I_1(s)=\int_0^s s\,ds/W\). In the integral Weierstrass coordinates \(x_E=\tau^2X/4,\ y_E=\tau^3(Y-3X+\kappa)/8\), subtraction of \(T\) gives a formal parameter \(s\) times a unit analytic on the entire disk. Its elliptic formal logarithm is one convergent series, equal to \(I_0-\tau I_1\) by the differential and its value at zero. This identifies the logarithm also at primes of bad reduction. Two distinct conjugates of \(\tau\) recover both \(I_0,I_1\). [Integral equation, translation and formal parameter](WholeSquareSexticDenominatorAudit.md)

With \(s=pv\), the restricted series \(A(v)=I_0(s)/s,\ D(v)=2I_1(s)/s^2\) lie in \(1+p\mathbb Z_p\langle v\rangle\). Their coefficients of \(v^{3n}\) have valuations at least \(3n-v_p(3n+j)\ge n\) for \(n>0,\ j=1,2\). Thus \(vD/A=v+pH(v)\) with \(H\) integral restricted, hence 1-Lipschitz. It follows that \(2I_1/I_0=sD/A\), extended by zero, preserves distances on \(p\mathbb Z_p\). When both widths contain \(p\), the valuation of the determinant of their log vectors is exactly
\[
 e_1+e_2+v_p(s_1-s_2)-v_p(2).
\]
The two Smith exponents of the column lattice inside \(\mathbb Z_p^2\) in this differential basis are \(\min(e_1,e_2)\) and \(\max(e_1,e_2)+v_p(s_1-s_2)-v_p(2)\). Indeed \(v_p(I_0)=e_i\) and \(v_p(I_1)=2e_i-v_p(2)\ge e_i\), so the first exponent is the minimum entry valuation and the two exponents sum to the determinant valuation. This computes the index of the actual local log span. Relating it to saturation in the global Mordell–Weil lattice requires the image of the whole group under the same logs. Since \(s_1\ne s_2\), the determinant is nonzero. Any rational relation modulo torsion on the two marks would give a relation on both conjugate elliptic logarithms and hence on both columns of this nonsingular matrix. A single column has \(I_0(s)\ne0\). With a common prime the three Jacobians together have product rank at least six. A rank upper bound of one for any **shifted** Jacobian would force \(\gcd(w_1,w_2)=1\). [Coefficient bound, isometry and determinant](../lean/WholeSquareShiftDisk.lean) · [Logarithms and a disjoint-width reduction test](WholeSquareSexticDenominatorAudit.md)

## Local heights, coordinate traces and both axes

At a good \(p\nmid6hk(k-h)\), \(X(P)=\kappa\tau s/(1+\tau s)^2\) vanishes to order \(e\), and \(Y(P)\) tends to \(\kappa\). The unshifted local Néron height relative to the origin is zero. On subtracting \(T\) the slope through \(-T\) is
\[
 m=\frac{W+(1+\tau s)^3}{\tau s(1+\tau s)},\qquad X(P-T)=m^2-9-X(P).
\]
The translated abscissa has valuation \(-2e\) and its local Néron height is \(e\log p\), with \(v(p)=1\). At bad primes the integral scaled model in the formal-group calculation gives \(v(x_E(P-T))=-2e\) as well. On its formal disk the local Néron function has the form \(e\log p+C_v\), where the model and normalization fix the constant. Thus two translated marks on that disk have local height difference exactly \((e_1-e_2)\log p\), independent of the constant. At the good primes above multiplication by any power of 2 or 3 is invertible on the formal kernel, so finite Kummer levels at these places cannot measure this depth. [Coordinates and slope](../lean/WholeSquareShiftDisk.lean)

A rational coordinate measures the depth at **every** prime. Take \(U=\operatorname{Tr}_{F/\mathbb Q}X(P)\), a field trace of the scalar abscissa. With \(z=u/\tau,\ b=z^3,\ S=1+b\), the reciprocals \(a_i=(1+\zeta_3^i z)^{-1}\) satisfy \(S\sum a_i=S\sum_{i<j}a_i a_j=3\) by the symmetric functions. Since \(X_i/\kappa=a_i(1-a_i)\), one obtains
\[
 U=\frac{9\kappa b}{(1+b)^2},\qquad
 \Theta=\frac U{36(k-h)}
 =\frac{t(t+h)(t+k)}{(t^2+2ht+hk)^2}.
\]
These formulas use an affine nonpole; at each width prime the denominator is nonzero. For \(v_p(t)=-3e\), \(t\Theta=(1+h/t)(1+k/t)/(1+2h/t+hk/t^2)^2\equiv1\bmod p\). Thus \(v_p(\Theta)=3e\) without any discriminant exception. On a full line \([\Theta]=[xyz]\) in the rational squareclass group. Compute the six traces in the same grid scale, or multiply each normalized \(\Theta\) by the cube of the line's dividing scale to recover its **squareclass** in the raw roots. The products of the three row classes and the three column classes then agree, each being the squareclass of the product of all nine roots. The field trace here differs from the group trace, which vanishes. This cross-axis identity compares evaluated coordinates. [Trace and squareclass identities](../lean/WholeSquareShiftDisk.lean)

## A common duplication map for the three coordinate traces

Use the three cyclic presentations of a full line with cube values \(A,B,C>0\). Index each presentation by its second numerator cell, so \((x,y,z)\) gives \(\Theta_B\), with \(A=x^3,B=y^3,C=z^3\). In the coordinate formula its denominator before squaring is \(AB+BC-AC\). Set \(S=AB+AC+BC\). The three reciprocal coordinates obey the exact simultaneous identity
\[
 R_A=\frac{(AB+AC-BC)^2}{ABC}
     =\frac{S^2}{ABC}-4(A+B+C)+4A,\qquad
 R_B-R_A=4(B-A),\quad R_C-R_A=4(C-A).
\]
Here \(R_j=1/\Theta_j\) on the affine chart and the displayed rational functions extend across poles of the scalar traces. In a common scale the horizontal and vertical trace arrays on the full grid of cube values \(v_{ij}\) have entries \(R^h_{ij}=L_i+4v_{ij},\ R^v_{ij}=M_j+4v_{ij}\). Both arrays are additive since \(v\) is additive. Their difference \(L_i-M_j\) has zero alternating sum on every rectangle. Thus the center and the exterior yield exact coordinate relations across different elliptic factors. Per-line normalization divides the raw \(R_j\) by the cube of that line's dividing scale. [Reciprocal and rectangle identities](../lean/WholeSquareShiftDisk.lean)

This synchronization comes from the duplication map of the elliptic curve with full rational 2-torsion
\[
 L:\quad y^2=f(t)=t(t+h)(t+k).
\]
Write \(A=t,\ B=t+h,\ C=t+k,\ \delta=xyz\), so \(f(t)=\delta^3\). The line gives the rational point \(Q=(t,\delta)\) on the twist \(\delta Y^2=f(t)\), corresponding to \(Q'=(t,\delta\sqrt{\delta})\) on \(L\). The tangent formula, with identical abscissa on twists, gives
\[
 x(2Q')=\frac{f'(t)^2}{4f(t)}-(h+k)-2t
       =\frac{(t^2-hk)^2}{4f(t)}
       =R_A/4 .
\]
Thus \(R_B/4=x(2Q')+h,\ R_C/4=x(2Q')+k\), precisely the three functions of the full 2-descent. In the monic twist model \(y'^2=x'(x'+\delta h)(x'+\delta k)\) one has \(x'=\delta x\), and \(\delta R_j/4\) are the squares of the explicit rationals \((A_j A_l+A_j A_m-A_l A_m)/(2\delta)\). Neutrality of the doubled point and the physical class \([\delta]\) of the unscaled coordinates are therefore explicit. All three rational expressions \(R_j\) already exist for rational cube values, before testing the ninth root. Indeed the twist with coefficient \(f(t)\) always has the point \((t,1)\), and on a full row \([f(t)]=[\delta]\). Even their cross-axis squareclass product follows by multiplying the nine raw cube values. Distinguishing an actual ninth root requires the field of the individual elliptic abscissa used below. This is a common map on the abscissa line. The lifts to \(L\) require the square root of the product of the three roots and can have different quadratic characters on different rows. [Twist point and duplication formula](../lean/WholeSquareShiftDisk.lean)

The product equality is the sole geometric squareclass relation among these six twists. For an explicit test slice use cube values \(v_{ij}=t+a_i+b_j\) with \(a=(0,1,4), b=(0,2,7)\). Their nine zeros are distinct. The independent cubic radicals define a connected cover over algebraically closed constants, since each radicand has a private simple zero. Above such a zero the other eight radicals are units and the ramification index is exactly three (their local unit roots give unramified covers there). In the nine-root field the selected root therefore has valuation one. A product using row indicators \(r_i\) and column indicators \(c_j\) has valuation \(r_i+c_j\bmod 2\) there. All nine parities vanish only when all six indicators agree. An identity on the generic grid would specialize on the unit open to this slice: a square root of the unit is integral in the smooth normal local ring at the generic point of the slice. This excludes additional uniform character identities, while allowing extra relations on rational specializations. [Related nine-root specialization](WholeSquareSelmerIncidence.md)

At every \(p\mid w_i\), the displayed model of \(L\) is integral and \(Q'_i\) belongs to its formal group at infinity. Its formal parameter has normalized valuation \(v_p(-t/y)=3e_i/2>1/(p-1)\) even at 2 or 3. The integral formal-group logarithm is injective this deep: the linear term dominates each higher term, whose denominator divides its degree. Hence \(Q'_i\) has infinite order. For two shifts with nonunit widths and \([\delta_1]\ne[\delta_2]\), choose an automorphism of their multiquadratic compositum acting with opposite signs on the points. Applying it to a relation in the group modulo torsion shows each doubled summand vanishes separately. The two marks are therefore independent on this common \(L\) over the compositum, including for disjoint widths. This rank floor concerns the sum of the two relevant rational twist ranks. It does not imply independence on a fixed sextic when the widths are disjoint. Widths alone need not distinguish the squareclasses. [Signed independence](../lean/WholeSquareShiftDisk.lean) · [Elliptic formal group](https://doi.org/10.1007/978-0-387-09494-6)

## Comparison of global heights and the local obstruction

For the absolute logarithmic Weil height the degree-two map \(u\mapsto X\) yields \(h(X)=2h(u)+O(\log(2V))\). The homogeneous forms \(\kappa\tau UT,(U+\tau T)^2\) have nonzero resultant and coefficients of height \(O(\log(2V))\): the primitive marked roots are bounded by \(3V^2\), and their signed cube differences give \(h,k\). The fixed-degree resultant estimate is effective. Applied to the degree-four duplication map it similarly gives \(\hat h_E(P)=\tfrac12 h(X)+O(\log(2V))\) by telescoping the duplication sequence. Translation by \(T\) preserves the canonical height.

There is a stronger comparison among all three projections. The two maps \(t\mapsto u^3=t(t+h)/(t+k)\) and \(t\mapsto\Theta\) have degrees two and four. Their resultants are nonzero: for \(D(t)=t^2+2ht+hk\), the values \(D(0),D(-h),D(-k)\) are \(hk,h(k-h),k(k-h)\). The coefficient and resultant estimates give
\[
 3h(u)=2h(t)+O(\log(2V)),\qquad h(\Theta)=4h(t)+O(\log(2V)).
\]
In particular \(\hat h_E(P)=2h(x)+O(\log(2V))\) and \(h(\Theta)=6\hat h_E(P)+O(\log(2V))\). On the common Legendre model, the same duplication estimate yields \(\hat h_L(Q')=h(t)/2+O(\log(2V))\), whence \(\hat h_E(P)=\tfrac43\hat h_L(Q')+O(\log(2V))\) even across the different quadratic twist characters. Changing the chosen start adds a known gap to \(t\), changing its height by \(O(\log(2V))\). Thus the three distinct projected heights of a given line agree up to this error, uniformly in the shift. Across the two axes one can choose the central cell as base on each signed chart. If its integral root is \(e\) and the two marked contents are \(d_h,d_v\), the corresponding main terms are \(2h(e/d_h),2h(e/d_v)\); different axis normalizations must be retained. In particular \(\operatorname{den}(x_i)=w_i\) gives the bound
\[
 \hat h_E(P_1)+\hat h_E(P_2)\ \ge\
 2\log\!\big(d\,\gcd(w_1,w_2)\big)-O(\log(2V)),\qquad d=\operatorname{lcm}(w_1,w_2).
\]
An upper bound for these marked heights would go in the direction required for effectivity. A lower bound on rank supplies no such estimate. [Primitive polar height](../lean/WholeSquarePolarHeight.lean) · [Exact recovery of the line scale](../lean/WholeSquareSexticDenominators.lean) · [Weil and canonical height comparison](https://doi.org/10.1007/978-0-387-09494-6)

Fix the primitive marked row \((1,2,4)\), hence fix \(V\). For any prime \(p\) and \(e\ge1\) use the rational first roots \(x_1=10+p^{-e},\ x_2=100+p^{-e}\). The six rational cube values \(x_i^3+(a_j^3-a_0^3)\) have roots in \(\mathbb Q_p\) of valuation \(-e\), including the central entry, by the nonintegral-cube lemma. The same rational values have nine distinct positive real roots, separated into the indicated rows. Thus even a *shared* arbitrarily deep prime is compatible with every local grid equation on both axes at this place and the real ninth root, for one fixed \(V\). This disproves a cutoff based solely on those local conditions. It makes no claim that the four nontrivial shifted roots lie in \(\mathbb Q\). Finite global support at fixed \(V\) follows ineffectively from the finite menu of marked rows and Faltings on each genus-two quotient. A computable global menu of denominator primes or a uniform upper bound for the marked heights remains open. [Full local lift](../lean/WholeSquareShiftDisk.lean) · [Earlier finite-place controls and the effective bound with supplied support](WholeSquareTwoShiftEffectivity.md)

## The exact real ninth cube

Keep the eight rational exterior roots. Write the middle line as \((x,e,z_0)\), with \(x,z_0\in\mathbb Q_{>0},\ e=\sqrt[3]{m}>0,\ h=m-x^3>0,\ k=z_0^3-x^3\). A complete exterior line supplies the same gap \(h\) as a difference of two nonzero rational cubes, so \(h\) is a noncube by Fermat. In the actual elliptic image set \(z=(x/z_0)e/\tau\). Its cube is rational and \(X=\kappa z/(1+z)^2\). For \(C=\kappa/X-2=z+1/z\ge2\) one has \(z=(z^3+C)/(C^2-1)\). Consequently
\[
 \mathbb Q(X)=\mathbb Q(z)=\mathbb Q(\sqrt[3]{m/h}),\qquad
 Y=\kappa(v/h)/(1+z)^3\in\mathbb Q(X).
\]
In particular the real ninth root is rational **if and only if** \(\mathbb Q(X)=F\). In the forward direction \(z\) is a nonzero rational multiple of \(1/\tau\). Conversely, equality places \(e\) in \(F\). The elements of this real pure cubic field whose cubes are rational are exactly the rational multiples of \(1,\tau,\tau^2\), as follows by equating the two nonconstant coefficients in the power basis. The middle case gives \(z\in\mathbb Q\) and contradicts field equality. In the last case \(m=c^3h^2\) would make \(x^3 m h=(xch)^3\), contrary to the exponent-three Fermat consequence for the pair \(x^3,m\). This uses the genuine positive ninth cube value even when its root is irrational. [Positive coordinate inverse, field equality and pure radicals](../lean/WholeSquareShiftNinthTrace.lean) · [Three-factor noncube](../lean/WholeSquareGenusTenCharacters.lean)

Equivalently, test \(P\in E(F)\) and \(\mathrm{Tr}_{F/\mathbb Q}(P)=O\) using the **group** trace. A rational ninth root gives both by the conjugate map and \(3T=0\). If its coordinate field is strictly smaller than \(F\), primeness of the cubic degree makes \(X,Y\) rational. The trace condition would force \(3P=0\). The Weil pairing and the rational \(T\) give \(E(\mathbb Q)[3]=\langle T\rangle\), whose affine points have \(X=0\); here \(X\ne0\). This criterion applies on either axis. [Trace isogeny](WholeSquareShiftCurve.md)

## Formal rank transfer and scope

The separate positive-rank theorem takes the Mordell–Weil finiteness implication and the two exact cardinality consequences of Mazur as hypotheses. It accepts the character and its six neutral boundary lifts, a nonzero character on the rational 2-torsion mark, a physical point of negative sign, the real translation action when full 2-torsion exists, and the two lifts at each even-chart key. Starting at the physical slope window it derives neutrality of the translation by counting, the forced inversion, \(q+r=1\), and the incompatible lower bound of 20 rational points under rank zero. The geometric realization of the input maps and the two classical arithmetic theorems remain external. Applying this one-factor statement to the three pairs on each axis gives the previous six rank floors. It gives no dependence of the marked points on the shifted sextics. [Formal transfer](../lean/WholeSquareSelmerRankTransfer.lean) · [Geometric inputs for the six physical quartics](WholeSquareSelmerIncidence.md)

Lean checks the chart, elliptic coordinate and scalar trace identities, the coefficient loss, ultrametric isometry step, regulator algebra, local full-row existence, the actual intermediate-field criterion for the ninth root, and the abstract transfer from the listed rank hypotheses. The analytic integration, geometric moduli and trace-isogeny arguments, Weil pairing, height comparisons and Faltings are written arguments. [Pinned kernel transcript and source hashes](../evidence/WholeSquareShiftDisk.kernel.log)


