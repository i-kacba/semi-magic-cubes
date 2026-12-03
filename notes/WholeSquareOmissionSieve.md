# Global pair counts for the three omissions

Let $g$ be a sorted additive grid of nine distinct positive integral roots, with $m=g_{00}$ and $Z=g_{22}$. Write $W=(K\det g)^2J$, where $J$ is the product of the eighteen axial root differences, and $\operatorname{rem}(a,b)=a/\gcd(a,b)$. Fix the axis on which one gap is omitted. Its gaps are $H_0,H_1,H_2$, with $H_1=H_0+H_2$. Put $A=\gcd(H_0,H_2)$ and let $B$ be the product of the three gaps on the other axis.

## Simultaneous depths

At a split prime $p$, look at each selected depth $d\ge1$. Group the unit cells by their cube values modulo $p^d$. For cells $(i,j)$ and $(k,l)$, equality of cube values tests the signed sum
$$
(g_{k0}^3-g_{i0}^3)+(g_{0l}^3-g_{0j}^3).
$$
Each summand is zero or one of the six gaps with its sign. This is the incidence rule for all 36 unordered pairs, including the transverse pairs whose signed gaps can cancel to a higher depth. Nonunit cells can be given distinct singleton labels at each layer. Inside a unit cube fiber the roots occupy at most three classes modulo $p$, and agreement in one class lifts to agreement modulo $p^d$. Indeed, when two unit roots are congruent modulo $p$, the quadratic norm factor in the difference of their cubes is a unit.

If a cube fiber contains $n=3q+r$ unit cells, its guaranteed charge is
$$
b(n)=3\binom q2+rq.
$$
The charge comes from distributing its cells as evenly as possible among the three root classes. Let $c_{p,d}$ be the sum of $b(n)$ over the chosen fibers. With $e_p$ the largest depth used at $p$ and $U=Z-m$, the single ordinary Vandermonde gives
$$
\prod_p p^{\sum_{d=1}^{e_p}c_{p,d}}
\;\le\; \prod_{a<b}|x_a-x_b|\;\le\; U^{36}.
$$
The exponent on each pair of labels is spent once, even if the pair agrees at several related powers. Within the credited unit fibers the exact ordinary count uses the actual root class sizes, with the contribution of a class of size $n_r$ equal to $\binom{n_r}{2}$. In particular a partial layer with cube fibers of sizes $2,2,2,1,1,1$ has guaranteed charge zero. This can happen in the incidence calculation when exactly one row gap vanishes and the three columns have disjoint cube-value sets at that depth. An ordinary collision bound alone gives no positive credit for such a layer. [Layered sieve](../lean/WholeSquareOmissionSieveLayers.lean) · [Exact pair budget](../lean/WholeSquareRootPairSieveProduct.lean)

## Full agreement and alternative functions

Let $L$ be a positive modulus dividing all six gaps. The nine cubes are congruent modulo $L$. For $p^e\Vert L$ and a primitive grid all roots are $p$-units, since one nonunit would make every cube zero modulo $p$. For split $p$, each complete layer gives $b(9)=9$, so the ordinary sieve on the split part of $L$ gives $L_{\mathrm{split}}\le U^4$.

The fraction $1/4$ is sharp for weights on ordinary differences under the three-class premise. Index the nine labels by $\mathbb F_3^2$ and use the four partitions by $i$, $j$, $i+j$, and $i-j$. Each partition has three classes of size three. Every pair belongs to exactly one common class among the four partitions. For any fixed nonnegative weights on the actual pairs the lightest partition therefore collects at most one quarter of their total. The weights may be chosen from the real shape before these phase patterns are considered. At common cube depth the exact additive equations hold on all four residue patterns. [Weighted pair certificate](../lean/WholeSquareOmissionSieve.lean)

Two other readings improve the upper bound in different scopes.

- All nine actual cube values give distinct integral quotients $(x_i^3-m^3)/L$. They fit between $0$ and $(Z^3-m^3)/L$, which yields $8L\le Z^3-m^3$ independently of the phase pattern. [Nine-root packing](../lean/WholeSquareOmissionSieve.lean)
- At a split power where the three occupancies are $(3,3,3)$, write the phases as $1,\omega,\omega^2$. The ordinary sum of all nine roots is zero modulo that power. If $L_{\mathrm{bal}}$ is the product of these powers, it divides the same sum for all balanced primes, with no restriction on the assignments of cells to phases. Thus $L_{\mathrm{bal}}\le9Z$. [Balanced sum](../lean/WholeSquareOmissionSievePhases.lean)

For a polynomial test that uses every phase of the exact cube-additive deformation, the ratio of degree to forced order is at least three. Normalize the anchor to one and take $x_{ij}(t)^3=1+t a_{ij}$ with $a_{ij}$ additive and $a_{00}=0$. This preserves the exact fourth interior equation, including the ninth root. Reducing the exponent of each $x_{ij}$ modulo three writes a test of degree at most $D$ as a linear combination of reduced monomials with coefficient polynomials of degree at most $\lfloor D/3\rfloor$ in $t$. Over a field of characteristic zero containing $\omega$ there is a unit cube root of each $1+t a_{ij}$ modulo $t^k$, obtained recursively since the coefficient of each new digit is three. With the anchor fixed the $3^8$ phase evaluations form an invertible tensor of three-point evaluation matrices. Taking $a_{ij}=(g_{ij}/m)^3-1$ makes the positive normalized grid the branch at $t=1$. Vanishing on every phase modulo $t^k$ makes each coefficient divisible by $t^k$. A nonzero reduced coefficient gives $D\ge3k$. The $k$th power of a nonzero cube difference attains equality. This bound applies to the uniform Taylor-vanishing mechanism. Phase-dependent selections with an independently controlled aggregate height remain a separate possibility. [Degree and orthogonality certificate](../lean/WholeSquareOmissionSievePhases.lean)

## The common factor of three omissions

Let $C$ be the common factor in the earlier formula $R_{H_i}=C\prod_{j\ne i}P_j$ with pairwise coprime overlaps $P_i$. The normalized gaps $H_i/A$ are pairwise coprime, so the exact numerator of the common factor is
$$
C=\operatorname{rem}(A^4B^2,W).
$$
This takes the common sum of partial depths before reduction by $W$. Write $H=d_jq_j$ in each of the three parallel root readings. Cover $A^4$ by $H_0^2H_2^2$, and use all three opposite gaps squared. Choose two different parallel readings in each of the resulting five gaps. The ten ordinary factors divide $J$, so $C$ divides the product of the ten remaining quadratic norms. Taking the first two parallel positions gives a fixed shape-sensitive choice and in particular $C\le 3^{10}Z^{20}$. The same result applies after transposition. [Common numerator and norm cap](../lean/WholeSquareOmissionSieve.lean)

For a primitive grid the existing norm-content saving can be applied to this common numerator. For each gap put $F_H=n_H^2(l_H/c_H)$ using its norm gcd $n_H$ and the maximum and median ordinary step divisors $l_H,c_H$. The exact gap identity gives $H^2\mid J_H F_H$, where $J_H$ is the product of the three parallel steps. Thus any two gaps on the omission axis and all three opposite gaps give a product of five $F_H$ divisible by $C$. Multiplying the three choices gives $C^3\mid F_{\rm own}^2 F_{\rm opp}^3$, with $F_{\rm axis}$ the product over its three gaps. On either axis the exact norm identity and the primitive norm gcd bound give $16Z F_{\rm axis}^{20}<(3Z^2)^{120}$. Together these imply
$$
16^5 C^{60}<3^{600}Z^{1195}.
$$
The resulting uniform exponent is $20-1/12$ for the common factor on either axis. [Norm median identities](../lean/WholeSquareNumeratorNormMedian.lean) · [Common factor saving](../lean/WholeSquareOmissionSieveNormSaving.lean)

The previous full-depth valuation formula has a branch with all six gap depths $e$, ordinary step depth $6e$, and both determinants units. In that branch every omission retains depth $4e$. A product $L_*$ of such powers therefore contributes $L_*^4$ to the common factor. Even a quadratic target $R_{H_i}\le (cZ)^2$ would force $L_*^2\le cZ$. A subquadratic target would require a power strictly below $1/2$ for the exponent of $Z$ in a bound for $L_*$. Partial layers can also contribute to $C$, and the selected omission still leaves its two overlaps. The pair budget and the moment bound leave these quantitative gaps open. [Full-depth formula](../lean/WholeSquareOmittedGapLocal.lean) · [Threshold](../lean/WholeSquareOmissionSieve.lean)
