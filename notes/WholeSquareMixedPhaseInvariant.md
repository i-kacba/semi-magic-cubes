# The parity norm after exact axial normalization

Write $H=G_T$, and use $a=(k,u,v)$ and $b=(p,q,r)$ for the normalized even and odd transversal triples. Put $E=\sum a$, $F=\sum b$, $U=e_2(a)$, $V=e_2(b)$, $P=\prod a=\prod b$, and $N=E^2+EF+F^2$. Let $s=\gcd(E,F)$, $E=sE_0$, $F=sF_0$, and $N_0=E_0^2+E_0F_0+F_0^2$. Use the exact axial identity $\Delta_{\rm ax}=H^6 I$ with $I=e_2(a^3)-e_2(b^3)$. [Axial polynomial and score charts](../lean/WholeSquareScoreDoubleBranch.lean) · [Earlier phase resultant](WholeSquareHessePhaseResultant.md)

## The normalized divisibility is intrinsic

Newton's formula for the three pairwise products, and the common cube sum, give the two exact scalar equations

$$(E-F)N=3(EU-FV),\qquad I=(U-V)(U^2+UV+V^2)-P(E-F)N.$$

Cancel $s$ in the first identity. If $3\mid N_0$, then $3\mid E_0-F_0$ by $N_0\equiv(E_0-F_0)^2\bmod 3$. This removes the factor 3 on either branch and gives $N_0\mid E_0U-F_0V$. The equation

$$F_0^2(U^2+UV+V^2)=N_0U^2-(E_0U-F_0V)((F_0+E_0)U+F_0V)$$

and $\gcd(N_0,F_0)=1$ now give $N_0\mid U^2+UV+V^2$. In particular

$$N_0\mid I,\qquad I/N_0=(U-V)\frac{U^2+UV+V^2}{N_0}-Ps^2(E-F).$$

This includes the prime 3. After the exact substitution, the earlier axial budget is equivalent to $N_0\mid(3F_0H)^2 I$, which already follows from the six-score equations. The face resultant still describes the physical product of norms and its explicit remaining factor. Its normalized axial consequence adds no mixed-class restriction beyond the intrinsic equations. In particular removing any whole cube from $I$ leaves its cubic class intact. [Checked scalar elimination and substitution](../lean/WholeSquareMixedPhaseInvariant.lean)

The active width profile also gives $J^3\mid I$ directly, even where $s$ shares the phase prime. At a prime of width depth $n$, the three full line depths are $0,f,n+f$ on the active axis. The other axis has unit contents and the two unmarked lines have unit residual roots, so the exact transversal gcd has depth $n+2f$. The three perpendicular gaps are each divisible to depth $3(n+f)$, and the gap between the two deeper lines is divisible to depth $3f$. Subtracting $6(n+2f)$ from the resulting lower bound for $v_\ell(\Delta_{\rm ax})$ leaves $3n$. This calculation depends on the active widths alone. The phase condition can affect the norm, but the cube transfer into $I$ supplies no cubic-class restriction. [Active widths](../lean/WholeSquareSexticWeightedProfile.lean) · [Exact transversal scales](WholeSquarePrimitiveTransversalCharts.md) · [Valuation subtraction](../lean/WholeSquareMixedPhaseLocal.lean)

## The six orientations and the band criterion

The opposite-parity scores sharing pivot $(i,j)$ have indices $j-i$ and $j+i$, taken modulo 3. Their signed cube difference is $(g_{ij}/H)^3 V_iH_j$ in the cyclic sign convention. Thus their cubic class is the class of the physical mixed gap. Both the local rectangle factor $M_{ij}^3$ and the rescaling by the score gcd disappear. Fixing one of the six scores pairs it with the three opposite scores at its three physical transversal cells. In each orientation the product of those three classes is $[\Delta_{\rm ax}]=[I]$. At a fixed prime the mixed digits are $v_i+h_j\in\mathbb Z/3$, and every orientation sums to $\sum_i v_i+\sum_j h_j$. A common shift of the nine digits adds zero to every one of these sums.

For a fixed finite set $S$, the exact remaining condition for one row $i$ is that $V_iH_0$, $H_1/H_0$, and $H_2/H_0$ all have zero cubic valuation digit at every prime outside $S$. The transposed condition uses the vertical contrasts and one column anchor. A uniform bound on the positive rational cubic-class representatives of these three quantities on some row or column would give a band menu, since representatives with support in $S$ are at most $\prod_{\ell\in S}\ell^2$. Here representatives use exponents $0,1,2$ even for rational ratios. The existing band theorem then gives finiteness under its explicit split-cover, sextic, rectangle-fibre and shift-finiteness inputs. The invariant of the six orientations supplies neither the two axis contrasts nor the common shift of the band. Even if the two contrasts are trivial at a prime and the total cubic class is trivial there, a common nonzero band digit is possible. [Mixed gap comparison and anchor](../lean/WholeSquareMixedPhaseInvariant.lean) · [Finiteness from a band](WholeSquareMixedCubicBand.md)

## A phase prime in every mixed class

Take a split prime $\ell>3$, a primitive cube root of unity $\zeta\in\mathbb Z_\ell$, and an integer $w$ with $1<w<\ell$ and $w\equiv-\zeta\bmod\ell$. Let $n\ge1$, $t=\ell^{3n}$, and prescribe the nine cube values with row offsets $(0,1,t)$ and column offsets $t^2(1+\ell w_j)$, where $(w_0,w_1,w_2)=(0,1,w)$. The nine prescribed integers are positive, ordered and distinct. After removing the row powers $(\ell^{2n},1,\ell^n)$, all nine cubes are units congruent to 1. Hensel supplies local roots with respective residue vectors $(1,1,\zeta)$, $(1,1,1)$, and $(1,\zeta,\zeta^2)$. The relative phases of the two unmarked rows are all distinct. Multiplying column $j$ by $\zeta^j$ preserves the six scores and makes both unmarked rows nonflat. The prime is in the three-distinct-phase sector outside the prior ordinary and one-power cases, with active width depth $n$.

The vertical gaps have depths $(0,3n,0)$ and the horizontal gaps all have depth $6n+1$. Thus every mixed class has digit 1. The local transversal gcd has depth $3n$, so the normalized axial invariant has the exact local representative

$$I=\ell^{3n+3}(t-1)w(w-1).$$

The factor $(t-1)w(w-1)$ is congruent to 1 modulo $\ell$ because $w^2-w+1\equiv0$. Consequently $I$ is itself a cube in $\mathbb Q_\ell^\times$. All six orientation identities and all nine root equations hold at this place. The obstruction can use a split prime outside any prescribed finite set.

For the same example, $E,F$ are units. In the unrotated column phases one has $F\equiv\zeta-1$ and $E\equiv\zeta F$. Remove the common unit root of the constant term from each unmarked row. In the row of depth $n$ the first varying root term is $\zeta^j\ell^{3n+1}w_j/(3(1+t))$. In the row of depth zero the first variation has depth $6n+1$. The coefficient of the former in $E-\zeta F$, evaluated on the residue vector $(1,1,\zeta)$ of the marked row, is $w(\zeta^2-1)$, a unit. The other conjugate is a unit. Therefore $v_\ell(N_0)=3n+1$ and $v_\ell(I/N_0)=2$. In particular this exact normalization cannot yield a bound $v_\ell(I)\ge(1+\epsilon)v_\ell(N_0)$ at these local places, for any fixed $\epsilon>0$. Checking the formal coefficient and applying Hensel give the asserted local valuation. [Local lift, exact product, mixed digits and coefficient](../lean/WholeSquareMixedPhaseLocal.lean)

Equivalently, set $C_{ij}=\operatorname{cf}_3|b_{j+i}^3-a_{j-i}^3|$, where $\operatorname{cf}_3$ denotes the positive representative with all exponents in $\{0,1,2\}$. The sought inequality on the rationally lifted scores is $\min(\min_i\max_j C_{ij},\min_j\max_i C_{ij})\le B$ with one constant $B$. The local example controls all nine root equations at one place, and the scalar resultant controls the intrinsic product. A single rational root lift meeting the global integrality condition can impose further restrictions. The example gives no such lift and does not disprove the global bound. [Invariant kernel](../evidence/WholeSquareMixedPhaseInvariant.kernel.log) · [Local kernel](../evidence/WholeSquareMixedPhaseLocal.kernel.log)
