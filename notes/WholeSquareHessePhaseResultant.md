# Eliminating the parity-sum norm

Let $H=\gcd_\sigma T_\sigma$, $K_\sigma=T_\sigma/H$, and $L=\prod_{ij}G_{ij}$ be the common divisor of the six residual transversal terms. Write $a=(k,u,v)$ and $b=(p,q,r)$ for the even and odd $K$ triples. Put $E=\sum a$, $F=\sum b$, $U=\sum_{i<j}a_i a_j$, $V=\sum_{i<j}b_i b_j$, $P=\prod a=\prod b$, $d=E-F$, and $N=E^2+EF+F^2$. The full cube equations give equality of the two sums of cubes. The ordinary determinant is $Hd$. The twist of the residual matrix has determinant $L(\zeta^2 E-\zeta F)$ and norm $L^2N$, since each residual transversal is $L K_\sigma$. Transposition and conjugation preserve the norm. [Projective cancellation](WholeSquarePrimitiveTransversalCharts.md) · [Twisted expansion](../lean/WholeSquareSexticPhaseNorm.lean) · [Grid equations](../lean/WholeSquareHessePhaseResultant.lean)

For the active three-distinct-phase powers call the combined product $J$. At every prime of $J$, the two unmarked lines on the active axis have unit roots after removing their contents. All transverse contents are units there. Every complementary block of the residual matrix therefore has a unit, giving $\gcd(J,L)=1$. Thus the local estimate $J^3\mid L^2N$ transfers to $J^3\mid N$ at full depth. With $C_\Pi$ the product of the six line contents, $H=C_\Pi L$ and the raw carrier is $H^2N$. This gives the strengthened budget $J^3(C_\Pi L)^2\le27Z^6$. In the existing averaged bound it permits $C=C_\Pi L$ in `substitute_carrier`, retaining an extra $L^4$ on the left. A power saving in $Z$ from this term needs a corresponding lower bound on $L$. [Active profiles](../lean/WholeSquareSexticWeightedLocal.lean) · [Averaged bound](../lean/WholeSquareSexticPhaseNorm.lean)

## Exact resultant and axial product

Set $Q(x,y)=x^2+xy+y^2$ and $H_i=Q_-(3U-d(E+F),F(3a_i-d))$, where $Q_-(x,y)=x^2-xy+y^2$. Newton's identities and the common product give

$$dN=3(EU-FV).$$

The difference of the monic cubic for $\zeta b$ and the monic cubic for $a$ is $(E-\zeta F)X^2+(\zeta^2 V-U)X$. The Newton identity gives

$$3\zeta F(\zeta^2 V-U)=(E-\zeta F)[3U-d(E-\zeta^2 F)].$$

Evaluate the polynomial difference at $a_i$, multiply by $3\zeta F$, and take the norm. This yields $(3F)^2\prod_j Q(a_i,b_j)=a_i^2 N H_i$. Multiplying all three identities gives

$$(3F)^6\prod_{i,j}Q(a_i,b_j)=P^2N^3\prod_iH_i.$$

Each even–odd pair shares one pivot. Its $Q$ is the physical face norm $\mathcal Q_{ij}$ times $g_{ij}^2/H^2$. The nine pivots occur once, and their product is $H^3P$. Hence, with $\mathcal F=\prod_{ij}\mathcal Q_{ij}$,

$$(3F)^6\mathcal F=H^{12}N^3\prod_i H_i.$$

Divide $E,F$ by $s=\gcd(E,F)$ to get $E_0,F_0$, and put $N_0=Q(E_0,F_0)$. Both sums and the norm are positive. In the last identity the factor $s^6$ cancels. The norm $N_0$ is coprime to $E_0F_0$. Every divisor $m$ of $N_0$ coprime to 3 then satisfies $m^3\mid\mathcal F$. Since each face norm divides the product of its two complementary gaps, $\mathcal F\mid\Delta^3$. The full formula also gives

$$H^4N_0\mid (3F_0)^2\Delta.$$

In particular $m\mid\Delta$. At a credited prime where $s$ is a unit the full $J^3$ therefore gives a $J^9$ contribution in the product of the nine face norms, with the factor $H^{12}$ counted separately. In general $A=J^3/\gcd(J^3,s^2)$ divides $N_0$, so $A^3\mid\mathcal F$ for the split-prime $J$. A four-face block can omit every face carrying that depth. [Face identities and axis budget](../lean/WholeSquareHessePhaseResultant.lean) · [Joint weighted gcd](../lean/WholeSquareFaceNormJointResidual.lean)

## Where the gcd removes credit

The normalized ordinary determinant has $d=s(E_0-F_0)$. For a prime $\ell\ne3$, if $\gamma=v_\ell(s)$ then

$$v_\ell(\gcd(N,d))=\min(2\gamma,\gamma+v_\ell(E_0-F_0)).$$

Indeed $N_0\equiv3E_0^2\pmod{E_0-F_0}$ and $\gcd(E_0,F_0)=1$. At 3 replace $2\gamma$ by $2\gamma+\epsilon$, with $\epsilon=1$ when $3\mid E_0-F_0$ and zero otherwise. To see the exact exponent, use $N_0=(E_0-F_0)^2+3E_0F_0$. Away from $3s$, any prime of $N$ is split and is absent from $d$. It can also be absent from the entire common score product $P$. If $\ell\ne3$ divides $N_0$ and $h=v_\ell(H)$, the axial budget gives $v_\ell(\Delta)\ge4h+v_\ell(N_0)$ because $F_0$ is a unit there. The ordinary determinant has depth $h+\gamma$. The determinant-reduced gap product therefore retains at least $\max(0,3h+v_\ell(N_0)-\gamma)$ of this depth.

The matching induced by an active prime pairs the even and odd scores with a common nontrivial phase modulo the assigned cube depth. Thus $\zeta^2 V-U$ has that full depth. Cancel $s$ in the coefficient identity above. At a prime dividing $s$ but with $U$ a unit, the factor $3U-d(E-\zeta^2F)$ is a unit. The full phase depth then survives in $(E-\zeta F)/s$. Any extra loss from the common parity sums is confined to primes dividing both $s$ and $U$, away from 3. At such a prime both reduced cubic comparisons before dividing the parity sums have sum and second elementary symmetric function zero modulo the prime. The unit even scores then all have the same cube residue. The all-equal case for the residual marked row modulo the active prime shows why this sector needs additional input. [Coefficient identity and coprimality](../lean/WholeSquareHessePhaseResultant.lean)

## Sharp scopes

Take the existing local profile with marked row depth $2n$ and complementary depths $0,n$ at $\ell=31$, and choose $\zeta\equiv5\pmod{31}$. With $t=31^{3n}$ and $b=(1,2,3)$, use cubed values with row offsets $(0,1,t)$ and column offsets $t^2 b_j^3$. After removing row factors, the marked row is $b$, the second row has cubes $1+t^2 b_j^3$, and the third row has cubes $1+t b_j^3$ in phases $(1,\zeta,\zeta^2)$. The nine roots lift by Hensel with these branches. Modulo $t^2$, the third row is $\zeta^j(1+t b_j^3/3)$ and the second is 1. The first coefficient in $E-\zeta F$ for the residual scores is $(19\zeta^2-52+21\zeta)/3$, a unit at 31. The other conjugate and $E-F$ are units. All six residual scores are units, so $L$ is a unit and the phase norm has exact depth $3n$. The only normalized face norms of positive depth are the three with omitted marked row, each of depth $3n$. This follows also from the complementary cube-product difference $t(1-t)(b_j^3-b_l^3)$ and its unit ordinary root-product difference. Thus the product of the normalized face norms has exact depth $9n$.

Multiplying column $j$ by $\zeta^j$ preserves every cube value and every transversal product. Each face norm changes by a unit factor. This makes both complementary rows nonflat while their three relative phases stay distinct. The same sharp profile therefore lies outside `ordinary` and `onePower` in the weighted mixed-minor split. [Weighted prime classes](../lean/WholeSquareSexticWeightedGrid.lean)

For the physical grid the three row packets of face norms have depths $(5n,6n,4n)$. The three horizontal gaps have depth $6n$ and the vertical gaps have depths $(0,3n,0)$. This gives $v_{31}(\Delta)=21n$ and weighted common depth $26n$, attained on the block omitting the marked row. That block omits all three credited normalized faces. The ordinary physical determinant has depth $3n$ from row contents alone, and `gap_joint` then gives minor common depth $8n$. The cube contribution in the resultant is sharp after removing $H^{12}$. It supplies no additional normalized ordinary determinant factor or compulsory phase cancellation in the least weighted block. At a separate prime one can impose arbitrary identity-score depth using the singleton-cell construction. The two conditions coexist in a finite-place test by CRT, so growing $k$ does not exclude this profile by local arguments. A single rational grid realizing these places is still required. [Checked first coefficient and residues](../lean/WholeSquareHessePhaseSharp.lean) · [Existing Hensel and CRT profile](WholeSquareSexticPrivateCredit.md#local-and-algebraic-controls) · [Singleton support](../lean/WholeSquareTransversalSupport.lean)

On the ordered real image $k<p,q<u\le v<r$, and the positive ordinary determinant gives $F<E$. For $\rho=u/v$ and $\kappa=k/v$,

$$3v^2<N<3v^2(1+\rho+\kappa)^2.$$

The exponent of $v$ remains two even with very small $k/v$. These bounds are sharp on the real Hesse image. For fixed $k<u\le v$, choose $p\in(k,u)$ and set $q(r)=kuv/(pr)$. The opposite cube sum is below the even cube sum at $r=v$ and above it at $r=uv/p$. A root in between gives the strict ordering. In that ordering one has $F<E$ even from the Hesse equations alone. Evaluating the odd cubic at $k$ yields $(E-F)k(3Fk+3U-N)/(3F)<0$. The factor $3Fk+3U-N$ is negative since $3U\le E^2$ and $E,F>3k$. As $p\to u$ the construction gives $F\to E$. Taking $u/v\to0$ and $k<u$ approaches the lower coefficient 3. One may keep $k$ fixed or let it grow arbitrarily slowly compared with $v$. These real examples and the local examples leave open the effect of the global integer ninth root. [Norm height](../lean/WholeSquareHessePhaseResultant.lean)

The degree six in the raw bound also occurs on real additive root grids. Take $g_{ij}^3=1+t^3(3i+j)$ for $0\le i,j\le2$. All eight roots other than $g_{00}$ grow proportionally to $Z$. Both cycles have order $Z^3$, the identity has order $Z^2$, and the raw carrier has order $Z^6$. A further uniform factor of $Z$ would require an arithmetic ingredient such as growth of $H$, joint cancellation, or another constraint on the rational lift.

The missing global inequality is an upper bound on the joint remaining cofactor, or enhanced common cancellation in the blocks that avoid the credited faces. The resultant extracts the phase norm from the face product only. The equations of the score image leave a moving one-dimensional root fibre, so any improvement using the full grid has to use information about the integral root lift. [Fixed-score root fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Joint cofactor cutoff](../lean/WholeSquareFaceNormJointResidual.lean)

Lean checks the algebraic identities, the full-grid normalization and face and gap divisibilities, the real norm bound and the first-order local certificate. The Hensel lifts, valuation table and real limiting construction are written arguments. [Resultant kernel](../evidence/WholeSquareHessePhaseResultant.kernel.log) · [Local certificate kernel](../evidence/WholeSquareHessePhaseSharp.kernel.log)
