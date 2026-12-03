# Paired partitions and modular overlap

Let \(B\) bound the positive integer roots and let \(A(B)\) count labelled distinct grids at all common sums, with content unrestricted. Write \(R_B(T)\) for the number of unordered three-element representations of \(T\) by cubes of roots in \([1,B]\), and \(m_T(S)\) for the number of unordered partitions of the nine-root set \(S\) into such triples. The corrected level and all-height bounds are
\[
 A_T(B)\le 8B D(T)^3,\qquad A(B)\ll_\epsilon B^{4/3+\epsilon},
 \qquad D(T)=\max_{1\le n\le T}\tau(n).
\]
Here \(T\le3B^3\), and the fixed-box version of the level bound uses the same divisor encoding with the first root in \([1,B]\). A signed modular correlation of two complete partitions suffices to beat the \(B\) scale in the **unrestricted-content** count. The false modular overlaps already contribute only \(O_\epsilon(B^{1/3+\epsilon})\) after normalization. [Fixed-level bound](WholeSquareLevelDeterminant.md) · [All-height bound](WholeSquareDeterminantCount.md)

## Remove the support diagonal

At one level the ordered off-diagonal overlap energy is
\[
 E_T=\sum_{S\subset [1,B],\ |S|=9}m_T(S)(m_T(S)-1).
\]
Equivalently this is the squared coefficient norm of the partition generating polynomial, with the sum of its coefficients subtracted. Its monomial for a partition on \(S\) is \(\prod_{s\in S}X_s\). Coefficient orthogonality on the root-variable torus selects equality of supports.

Two different triples of the same sum share at most one root, since two common roots force equality of the remaining cubes. After removing any common triples of two partitions with the same support, every vertex on each side of the residual incidence graph requires three distinct neighbours. A nonempty residual has at most three vertices on either side, so it must have exactly three and be \(K_{3,3}\). Thus the deleted diagonal is precisely the set of coincident unordered partitions. A pair counted by \(E_T\) produces \(3!^2\) labelled squares, by choosing the row and column labels. [Trade reconstruction](../lean/WholeSquareTrades.lean)

In fact \(m_T(S)\le2\). Relative to two distinct partitions as rows and columns, every block of a third partition would be a transversal. Relabel columns so one of these transversals is the diagonal. The other two disjoint transversals must be the two cyclic shifts, since these are the only permutations of three positions without a fixed point. Write \(w_{ij}\) for the cube values in this layout. The row, column and third-partition line through \((0,0)\) cover every cell except \((1,2),(2,1)\) and count \((0,0)\) three times. Comparing their weight with the total weight gives \(2w_{00}=w_{12}+w_{21}\). Doing this at \((1,2)\) gives \(2w_{12}=w_{00}+w_{21}\). The two entries would repeat. In particular \(E_T=2\,\#\{S:m_T(S)=2\}\), and every such support accounts for exactly \(72\) labelled grids. The argument works with any injective natural-number weight. [Disjoint transversal lemma](../lean/WholeSquareRarityTradeEnergy.lean)

Without the subtraction, the partition diagonal is already \(\gg B\). Take the first three disjoint triples in the published \(T=5401404\) control and dilate all nine roots by each \(d\le B/175\). These partitions lie at distinct levels. The unconditioned sixth moment also contains the ordinary representation diagonal \(\sum_T R_B(T)=\binom B3\). [Disjoint-triple control](WholeSquareTrades.md)

## Keep the six-cycle and test the three remaining matches

Label the two partitions by \(i\) on the row side and \(j\) on the column side. Prescribe only the six pairwise distinct shared roots \(x_{ij}\) for \(i\ne j\). At the same level \(T\) complete each row using its marked root \(u_i\), and each column using its marked root \(v_j\). Require separately that both sets of nine roots are positive, bounded by \(B\), and internally distinct. These are restrictions on two independently complete partitions. The two sides can use different marked roots. Write \(\mathcal C_B\) for the resulting six-cycle pairs over all levels, and \(M_T(B)\), \(M(B)\) for their counts at level \(T\) and in total.

This incidence has no common triples. An adjacent pair of triples in the six-cycle each contains another shared root belonging to a different block of the opposite partition. Hence they cannot coincide. Nonadjacent blocks cannot coincide either, since they already send their two shared roots into different neighbouring blocks. By cancellation, adjacent triples share exactly their prescribed root. In particular \(u_i=v_j\) with \(i\ne j\) is impossible. The remaining support coincidence is precisely the three marked matches \(u_i=v_i\). When these hold, the labelled square is unique and hence \(\sum_T 36 E_T=A(B)\) also counts these exact six-cycle pairs.

The two marked triples satisfy
\[
 \sum_i u_i^3=\sum_i v_i^3.
\]
Thus any two exact matches force the third, and every false candidate has at least two nonzero differences \(u_i-v_i\). The individual tests represent distinct coordinates even with the conservation law. Over the cube-value space their differences have exactly the one linear relation \(\sum_i(u_i^3-v_i^3)=0\). To see this, take arbitrary diagonal cube-values on either side with equal total and solve successively around the six-cycle starting with \(x_{01}^3\) and \(T\). The last prescribed line sum is exactly the total constraint. For instance, at the level of positive integer **values** take marked triples \((1,3,5)\) and \((2,3,4)\), \(x_{01}^3=20\) and \(T=100\). The shared values in the order \(01,02,10,12,20,21\) are \(20,79,80,17,18,77\). This checks that the two sides can have different marked values with one match in the linear model. The construction imposes no integer cube-root condition. [Cube balance and exact cutoff in Lean](../lean/WholeSquareRarityTradeEnergy.lean)

For a fixed \(T\), an ordered first triple has at most \(2BD(T)\) choices. Traverse
\[
  R_0,\ C_1,\ R_2,\ C_0,\ R_1,\ C_2
\]
along the six-cycle. Once the incoming root is fixed, the other two have prescribed cube sum. Their sum and order give at most \(2D(T)\) possibilities, including the assignment of the two remaining positions. Therefore \(M_T(B)\le 2BD(T)(2D(T))^5\). Counting the first triple once across all levels and using just this traversal gives \(O_\epsilon(B^{3+\epsilon})\), which would leave a normalized false-match estimate at the linear scale in the sieve below.

For the global sum, the first two triples share one root \(x_{01}\). After cancelling it, their four other roots are distinct and solve \(a^3+b^3=c^3+d^3\). Their projective point is outside the 27 lines, since lines cancel pairs and all four roots here are positive and distinct. The split Fermat cubic surface bound is \(O_\epsilon(B^{4/3+\epsilon})\) for those ordered four-tuples, summing over content by a convergent sum. Fixing the four roots, the incoming common root has at most \(B\) choices and determines \(T\). The four remaining traversals each cost at most \(2D(T)\). Consequently
\[
 M(B)\ll_\epsilon B^{7/3+\epsilon}.
\]
This bound applies before any of the three marked tests and includes all possible exact grids. [Divisor coding](WholeSquareLevelDeterminant.md) · [Fermat bound and line check](WholeSquareDeterminantCount.md) · [Heath-Brown](https://doi.org/10.4064/aa-79-1-17-30)

## A signed average with deterministic control of false matches

For each coordinate choose an equally large set \(Q_i\) of primes from three disjoint fixed subintervals of \((B/4,B/2)\), with \(K=|Q_i|\asymp B/\log B\). For sufficiently large \(B\), each prime is above \(\sqrt B\). For \(\mathbf p=(p_0,p_1,p_2)\in\prod_iQ_i\), let \(C(\mathbf p)\) count six-cycle pairs satisfying \(u_i\equiv v_i\bmod p_i\) for all three coordinates. Set
\[
 U_B=\sum_{\mathbf p}C(\mathbf p),\qquad
 L_B=M(B)\prod_i\sum_{p\in Q_i}p^{-1},\qquad
 \mathcal E_B=U_B-L_B .
\]
An exact match contributes \(K^3\) to \(U_B\). For a nonzero difference of roots of absolute value below \(B\), at most one prime in the entire union can divide it. A false match has at least two such differences, so it contributes at most \(K\). More precisely,
\[
 0\le U_B-K^3 A(B)\le K(M(B)-A(B)).
\]
In particular
\[
  A(B)\le \frac{\max(0,\mathcal E_B)}{K^3}+O_\epsilon(B^{-2/3+\epsilon}),
  \qquad
  \frac{\mathcal E_B}{K^3}=A(B)+O_\epsilon(B^{1/3+\epsilon}).
\]
The three tests keep the error small even for pairs with one exact marked match. With just two prime assignments the same proof allows up to \(K\) assignments for such a pair, giving a normalized error \(O_\epsilon(B^{4/3+\epsilon})\) from the current bound on the candidate set. Using primes below \(B/2\) leaves each congruence weaker than equality on the integer box. Independent prime sets avoid a replicated test of one residue condition. [Prime divisor and mass bounds in Lean](../lean/WholeSquareRarityTradeEnergy.lean)

There is an exact signed Fourier expression for \(\mathcal E_B\). At fixed \(T,\mathbf x\), let \(F_{\mathrm r}(\boldsymbol\theta)\) be the sum of \(\exp(2\pi i\sum_i\theta_i u_i)\) over the allowed row-side completions. Define \(F_{\mathrm c}\) using the column side. Each factor is formed using only one partition. Finite orthogonality gives
\[
 \mathcal E_B=
 \sum_{p_i\in Q_i}\frac{1}{p_0p_1p_2}
 \sum_{\substack{0\le h_i<p_i\\\mathbf h\ne\mathbf 0}}
 \operatorname{Re}\sum_{T,\mathbf x}
       F_{\mathrm r}(\mathbf h/\mathbf p)
             \overline{F_{\mathrm c}(\mathbf h/\mathbf p)}.
\]
The omitted zero-frequency term is exactly \(L_B\). No equality of the marked integer roots is used in the functions or frequencies. The signed target for the unrestricted-content problem is
\[
                     \max(0,\mathcal E_B)=o(BK^3).                 \tag{*}
\]
The existing rectangle and false-match estimates only give \(O_\epsilon(K^3B^{4/3+\epsilon})\). Applying absolute values to the Fourier expression term by term sees at most the entire candidate mass \(|\mathcal C_B|\) after normalization, since amplitudes have magnitude at most one per valid \(T,\mathbf x\) and each scalar residual root is uniquely determined by its line sum. The missing saving in (*) must use the joint signed correlation with the six matched root positions.

## A fourth comparison makes the false mass sub-unit

For an absolute cutoff on a primitive dyadic band, one extra independent prime set of the same size works. Put \(\Delta_i=u_i^3-v_i^3\), and at the fourth prime test the congruence \(W\equiv0\), where \(W=\Delta_0+2\Delta_1+3\Delta_2\). If a false pair has one exact match then its other two \(\Delta_i\) are nonzero and opposite. Their coefficients in \(W\) are different, so \(W\ne0\). Since \(|W|\le6B^3\), at most three primes above \(B/4\) can divide it for sufficiently large \(B\). A false pair with three unmatched coordinates contributes at most \(K\), and a pair with two unmatched coordinates contributes at most \(3K\). The true amplification is \(K^4\). Thus with \(U_{B,4}\) the new congruence count and \(L_{B,4}\) its zero-frequency term,
\[
 \frac{U_{B,4}-L_{B,4}}{K^4}=A(B)+O_\epsilon(B^{-2/3+\epsilon}).
\]
The same bounds apply to a subset of the six-cycle pairs. The phase in each partition factor acquires a single term \(\theta_3 \sum_{i=0}^2 (i+1)u_i^3\), or its column-side counterpart. The fourth congruence uses its own prime and can be evaluated without any exact marked equality. The signed target for the dyadic primitive version is \(\max(0,U_{B,4}-L_{B,4})=o(K^4)\). This variant makes the false mass decay, while the independent geometric bound for the true contribution remains \(O_\epsilon(B^{4/3+\epsilon})\) after normalization. [Four-comparison amplification in Lean](../lean/WholeSquareRarityTradeEnergy.lean)

## Scaling and the scope of mean values

A primitive labelled grid of height \(b\) contributes \(\lfloor B/b\rfloor\) exact pairs through positive scaling. In fact if \(A_{\mathrm{prim}}(B)\) counts the primitive subset,
\[
 A(B)=\sum_{d\le B} A_{\mathrm{prim}}(\lfloor B/d\rfloor).
\]
Thus (*) would imply nonexistence by dividing the raw count by \(B\). A sublinear primitive count alone allows infinitely many sparse primitive heights. To use the four-comparison cutoff on a primitive dyadic band, take the height of a six-cycle pair to be the maximum root across both partitions. The band is a difference of two upper-box counts, each of which keeps the factorization. On an exact pair the content of both sides is the grid content. More generally the content on a six-cycle pair equals the gcd of the six shared roots and any one marked root. A divisor of those seven roots has its cube dividing \(T\) from the complete line through the marked root. All remaining cubes are then divisible by its cube, so all roots are divisible by the divisor. This permits the primitive filter in just one factor of the Fourier expression. The six-cycle construction is homogeneous and its raw count has the analogous exact scale decomposition. [Scaling for grids](WholeSquareThirdStarts.md)

The prime-support estimate for the matched classes concerns simultaneous gap valuations inside one actual full grid. Each modular test here compares two different completions of one position, and the three tests use independent primes. The gap-support estimate therefore does not bound the modular correlation even when all candidate roots are primitive. [Common gap support and its scope](WholeSquareMatchedCommonSupport.md)

- Brüdern–Wooley (1.3) bounds the usual unmarked second moment by \(\sum_{T\le3B^3} R_B(T)^2\ll_\epsilon B^{7/2+\epsilon}\). Their Theorems 1.1 and 1.2 correlate representation counts at specified linear arguments, with the stronger smooth-variable estimate for representations having two smooth roots. The coefficients of those products distinguish sums \(T\), leaving the overlap of their individual roots unmeasured. Using the corrected \(R_B(T)\ll_\epsilon B^{1+\epsilon}\) and this second moment yields \(\sum_T R_B(T)^3\ll_\epsilon B^{9/2+\epsilon}\), a majorant for the partition diagonal. Even a \(B^{3+\epsilon}\) second moment would yield \(B^{4+\epsilon}\) here. [Brüdern–Wooley, (1.3) and Theorems 1.1–1.2](https://arxiv.org/pdf/1404.3846v2)
- At one shared root the equality reduces to a two-cube sum collision. This adjacent-pair marginal is already \(\gg B^2\) in the raw count, by dilating \(1^3+12^3=9^3+10^3\) by \(d^3\) with \(1\le d\le B/12\) and adjoining an arbitrary common root different from those four. The resulting pair with its marked intersection determines its \(d\) and common root. Taking the common root to be prime in \((B/2,B]\) and omitting the four exceptional roots gives \(\gg B^2/\log B\) even if the five roots together must have content one. This lower bound concerns a single open adjacency. The cycle closes only if the other four anchored triples satisfy their own incidences.
- A six-cube paucity estimate without coordinate cancellation bounds an unweighted marginal of the false residuals. To count the false candidates it would still need multiplicities of their attached six-cycles. It gives no control over how often the six shared roots complete to the same marked triple. Browning–Glas–Wang, Theorem 1.3, assumes (R2) and Conjecture 6.2 and gives a bulk term in addition to the linear-subspace terms over a function field. The checked paucity and mean-value inputs leave the conditioned average in (*) open. [Browning–Glas–Wang v1](https://arxiv.org/pdf/2408.03668v1) · [Integer six-cycle projection and limits](WholeSquareThirdStarts.md)

The Lean certificate checks the finite factorial energy per support, the repetition forced by two disjoint transversals, balance and alignment of the residual cubes, exact completion from two marked matches, the prime-hit bound, the upper and lower modular mass inequalities and their signed majorant, and the per-pair amplification with the fourth comparison given the bound on prime divisors of the weighted discrepancy. The graph-to-partition counts, traversal estimates, Fourier factorization, prime distribution, published estimates and scaling consequences are written arguments. [Pinned kernel audit](../evidence/WholeSquareRarityTradeEnergy.kernel.log)
