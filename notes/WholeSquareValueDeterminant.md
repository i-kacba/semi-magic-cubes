# The determinant of the original semi-magic value matrix

Let \(M\) be the original matrix of cube **values** with common row and column sum \(S\). Use the existing cell permutation \((i,j)\mapsto(1-i-j,i-j+2)\bmod 3\). In the resulting additive reading write the entries as
\[
 L_{ij}=b+(0,p,p+q)_i+(0,r,r+s)_j .
\]
The two norms \(Q_V=p^2+pq+q^2\) and \(Q_H=r^2+rs+s^2\) each equal half the sum of the three squared pair differences on their axis. Thus sorting either axis leaves the norm unchanged. Direct expansion in the original order gives
\[
 S=3b+2p+q+2r+s,\qquad
 \det M=S(Q_H-Q_V).
\]
In this convention exchanging the axes reverses the sign. This identity concerns the original matrix \(M\). The additive value table has identically zero determinant, while the sorted root determinant \(D\) and mixed determinant \(K\) of the cofactor budget are different polynomials. [Cell permutation](../lean/AdditiveGrid.lean) · [Determinant of the original matrix](../lean/WholeSquareValueDeterminant.lean)

## Zero quotient and the nine rational cubes

Subtract \(S/3\) from every value to obtain \(C\). Every row and column of \(C\) has sum zero. Its nine signed cofactors are equal, and \(\det M=3S(C_{00}C_{11}-C_{01}C_{10})\). Hence for \(S\ne0\) the norm equality is precisely the centered rank-at-most-one condition. Distinctness excludes rank zero. The original matrix has rank two on this branch, since the constant vector is an independent eigenvector with eigenvalue \(S\). With a nonzero centered pivot moved to \((0,0)\), write
\[
 M_{ij}=S/3+T u_i v_j,\qquad
 u=(1,a,-1-a),\quad v=(1,c,-1-c),\quad T\ne0 .
\]
This formula retains the same \(S\) on all six lines. For \(M_{ij}=x_{ij}^3\) with \(x_{00}\ne0\), normalize by \(x_{00}\) and put \(\theta=T/x_{00}^3\). The exact remaining equations are
\[
 (x_{ij}/x_{00})^3=1+\theta(u_i v_j-1).
\]
Conversely, eight positive rational roots of the eight nontrivial right-hand sides, together with the pivot \(1\), give the desired branch whenever the nine values are distinct and \(\theta\ne0\). Their common sum is \(3(1-\theta)>0\). Clearing a common denominator of the roots multiplies every value and \(S\) by the same cube and preserves the determinant-zero condition. Mere rationality of the factors \(u,v,\theta\) gives rational values, while existence of the eight rational roots is a further condition. [Centered chart and normalization](../lean/WholeSquareValueDeterminant.lean)

In the gap coordinates the natural ratio is Eisenstein. Set \(\omega^2+\omega+1=0\) and \(\rho=(r-s\omega)/(p-q\omega)\). On the zero branch \(N_{\mathbf Q(\omega)/\mathbf Q}(\rho)=1\). The rational norm-one group has the chart
\[
 \rho=\frac{1-3t^2}{1+3t^2}+\frac{2t}{1+3t^2}\sqrt{-3},\qquad t\in\mathbf Q,
\]
with missing point \(-1\). Inverting the chart away from \(-1\) uses \(t=v/(1+u)\) for \(\rho=u+v\sqrt{-3}\). This is the identity \(4Q(p,q)=(2p+q)^2+3q^2\) applied to both axes. Writing the two terms as a Gaussian norm by absorbing \(\sqrt3\) in the second coordinate changes the field of that coordinate. It supplies no rational cube descent. For prescribed axis shape ratios \(\lambda=(p+q)/p\), \(\mu=(r+s)/r\), the zero condition fixes the relative positive scale by \((r/p)^2=(\lambda^2-\lambda+1)/(\mu^2-\mu+1)\). It imposes a square-class equality on the two shapes and permits a moving pair. For example \((p,q)=(1,16)\) and \((r,s)=(8,11)\) both have norm \(273\), with six distinct gaps. The existing Gaussian-to-Eisenstein comparison for the three representations of one cube gap concerns a different norm, \(D_{\mathrm{gap}}/(y-x)\). [Repeated-gap comparison](WholeSquareParallelPhaseRank.md) · [Eisenstein coordinates](../lean/WholeSquareValueDeterminant.lean)

For either determinant branch, fix the projective four-gap tuple and vary the common translation \(b\) in a rational scale. If the nine offsets \(d_{ij}\) are distinct, the actual rational-root lift requires the eight ratios \((b+d_{ij})/(b+d_{00})\) to be cubes in \(\mathbf Q\). The existing generalized Fermat translation curve has degree \(3^8\), nine inertia-three branch points and genus \(13123\). Its rational points give qualitative finiteness at each prescribed shape. The rank-one constraint on the base decreases its dimension by one and leaves these same translation fibres. Hence a per-shape theorem still needs a finite shape menu or a uniform theorem on the jointly rooted family. [Translation fibres and their scope](WholeSquareTranslationModuli.md)

### Literature comparators

The homogeneous Fermat product \(M_{ij}=(a_i b_j)^3\), with \(\sum_i a_i^3=\sum_j b_j^3=0\), has common sum zero and rank at most one. For example the two zero-sum value vectors \((1,2,-3)\) and \((1,4,-5)\) give nine distinct signed products and lift by real cube roots of the factors. Already one rational zero-sum row with all three roots nonzero contradicts Fermat at exponent three. Therefore even a signed rational square with \(S=0\) and nine distinct roots is impossible, since each row would need a zero. Adding a center to the products restores a nonzero common sum as a value identity and imposes the shifted cube equations above. [Fermat product and rational exclusion](../lean/WholeSquareValueDeterminant.lean)

The diagonal certificate applies when an additional transversal has sum \(S\), forcing disjoint three-term cube progressions. Centered rank one imposes no such additional transversal. For example \(M_{ij}=30+u_i v_j\) with \(u=(1,3,-4)\), \(v=(1,7,-8)\) has common sum \(90\) and nine distinct positive values, with no three distinct values in arithmetic progression. In the orientation of the saved Boyer near-square the quotient is \(-54578325441500360\). The existing modulo-31 certificate excludes its ninth **rational** cube. The Eisenstein-field example with common sum \(-1000\) gives a separate check that rationality of the sum can coexist with nonrational entries. Its cubed values in \(\mathbf Q(\omega)\) differ from a rational nine-root lift. [Diagonal and field controls](magic_literature_transfer.md) · [Boyer exact certificate](../lean/WitnessRationalSupportControls.lean) · [Determinant and progression checks](../lean/WholeSquareValueDeterminant.lean) · [Literature scope](WholeSquareLiterature.md)

## Nonzero quotient and the lack of a normalized gap

On an integral square \(\delta=Q_H-Q_V\) is a signed integer, so \(\delta\ne0\) gives \(|\det M|\ge S\). After sorting put \(H=r+s\) and \(V=p+q\). The exact envelope
\[
 \tfrac34 H^2-V^2\le\delta\le H^2-\tfrac34 V^2
\]
forces the sign when one span is more than \(2/\sqrt3\) times the other. The gcd of all four adjacent gaps has its square dividing \(\delta\), by homogeneity. These estimates apply to the value determinant and leave the comparable-span case. With \(Z\) the largest root, \(|\delta|<Z^6\) since \(0<H,V<Z^3\). The exact equation on both branches, with \(u=r-p,\ v=s-q\), is
\[
 (2u+v)p+(u+2v)q=\delta-Q(u,v),\qquad
 b=(S-2p-q-2r-s)/3 .
\]
For fixed \((\delta,u,v)\) with \((u,v)\ne(0,0)\) this is one linear constraint on \(p,q\). The nine cube requirements apply to the single restored \(b\). Fixing the norm difference alone leaves the two axis shapes moving. [Integral floor, span envelope and linear equation](../lean/WholeSquareValueDeterminant.lean)

In fact, for every positive integer \(n\) the value arrays with \(b=n\) and
\[
 (p,q,r,s)=(n+1,16n+10,8n+4,11n+8)
\]
have \(\delta=1\) and \(S=48n+28\). Every value is between \(n\) and \(37n+23\), and any two differ by at least \(n\). The common gap gcd is one. The two gap-pair gcds divide \(6\) and \(20\), so the heights of both reduced shapes grow with \(n\). Deleting the four constant terms gives the same limiting shape on the zero branch with every value between \(n\) and \(37n\). Thus \(|\det M|/S^3=1/(48n+28)^2\) on the nonzero family, approaching zero inside a fixed separated comparable chamber. Exchanging the axes gives the opposite sign. These integer arrays lift to nine positive real roots, separated by a fixed positive multiple of \(Z\) because \(|x^3-y^3|\le3 Z^2|x-y|\). The real sorted-root determinants \(D,K\) are positive on both families, including the zero value-determinant branch. [Both exact families and separation](../lean/WholeSquareValueDeterminant.lean) · [Root determinant](../lean/RootDeterminantPositive.lean) · [Mixed determinant](../lean/WholeSquareMixedMinor.lean)

For any specified finite set of primes, multiply all gaps of both families by a fixed integer \(L\) divisible by those primes and by \(27\) if the set includes \(3\). Take the pivot value \(1+Ln\). All nine values lie in \(1+p\mathbf Z_p\) at the indicated primes \(p\ne3\) and in \(1+27\mathbf Z_3\) at \(3\), so each is the cube of a unit by Hensel. The nonzero quotient is \(L^2\), still constant as \(n\) varies. These exact local roots and the real envelopes leave global rational roots open on both branches. A bound that separates the two branches by normalized determinant size, or that bounds the reduced gap shapes from \(\delta\), would have to use simultaneous rational cubic realization beyond these identities and finite-place tests. The determinant calculation supplies no all-grid height reduction. [Lean algebra and explicit families](../lean/WholeSquareValueDeterminant.lean)

Lean checks the original integer determinant identity, the centered rank-one chart and rational normalization, the norm formula and integral inequalities, the signed Fermat exclusion, the progression and Boyer comparisons, and the two separated integral value families. The field interpretation, finite-place lifting and fixed-shape geometry use the written arguments. [Pinned axiom audit](../evidence/WholeSquareValueDeterminant.kernel.log)
