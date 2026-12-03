# An explicit height bound from transversal residues

For a sorted positive primitive grid let \(Z\) be its largest root. Cross the two parity lists of transversals, writing \(a_{ij}\) for the root in their common cell. Strip the gcds \(U_i\) of the three rows and then the gcds \(V_j\) of the three resulting columns. Put \(a_{ij}=U_i r_{ij}V_j\) and \(B=\prod_{ij}r_{ij}\), exactly the residual product in the earlier finite-slice theorem. Every row and column of \(a^3\) has the same positive integer sum \(L\), the sum of cell cubes on a physical transversal. This is distinct from the Hesse numerator \(S=\sum E_i^3\) of the six-score calculation.

For each \((i,j)\), let \(\mu_{ij}\) be the signed \(2\times2\) minor of \((r_{kl}^3)\) complementary to \(i,j\), and put \(K=\prod_{\mu_{ij}\ne0}|\mu_{ij}|\). Including all zero and rank-deficient cases, the bounds are
\[
 Z^6\le3K B^9\le3B^{21}.
\]
The proof uses integer divisibility and positivity. The earlier normalization and uniqueness of the grid from a fixed residual matrix are already formalized in `same_residue` and `finite_budget`. [Earlier proof](../lean/WholeSquareXiaoMatching.lean) · [Height proof](../lean/WholeSquareXiaoHeight.lean)

## What primitivity gives at a prime

Each \(U_i^3\) and \(V_j^3\) divides \(L\). A prime cannot divide two row factors. Otherwise two rows of the crossed cube array vanish at the prime and their common sum vanishes. The column equations make the remaining row vanish too, contrary to primitivity of the nine roots. The same holds for two column factors.

Suppose \(p\mid U_i,V_j\). After reduction the marked row and column vanish. The opposite \(2\times2\) block has zero row and column sums. If one of its entries vanished, all four would vanish. Thus its four roots and cube values are units. Write \(u=v_p(U_i)\), \(v=v_p(V_j)\).

At each of the two opposite rows divide the balance equation by \(U_k^3\), a unit. The marked-column term and \(L\) are divisible by \(p^{3v}\), so the linear combination of the two unmarked columns with weights \(V_l^3,V_{l'}^3\) vanishes modulo \(p^{3v}\). These weights are units. Eliminating one weight gives \(p^{3v}\mid\mu_{ij}\). This already covers the overlap since \(v\ge\min(u,v)\). The transposed calculation gives \(p^{3u}\mid\mu_{ij}\) as well.

When \(\mu_{ij}=0\), let \(a,b,c,d\) be the complementary block entries of the crossed **cube** array, in row order, and \(P=a_{ij}^3\) the marked cube. The block has \(ad=bc\), and its sum is \(L+P\). Hence
\[
 a(L+P)=(a+b)(a+c).
\]
The two factors on the right are \(L\) minus an entry of the marked column and \(L\) minus an entry of the marked row. They are divisible by \(p^{3v}\) and \(p^{3u}\), respectively. Since \(a\) is a unit and \(P\) carries both orders, \(p^{3(u+v)}\mid L\). Thus a zero minor gives full combined credit in the common sum.

At a prime carried by just one side there is already full credit in \(L\). Consequently
\[
 \left(\prod_i U_i\prod_j V_j\right)^3\mid L K.
\]
This argument includes \(2\) and \(3\). It explains why one can use rational diagonal scaling via the actual integer root decomposition even on special matrices. [Primewise divisibility](../lean/WholeSquareXiaoHeight.lean)

## The height budget

Mark the crossed position \(k,l\) whose root is \(Z=U_k r_{kl}V_l\), and put \(W=(\prod_{i\ne k}U_i)(\prod_{j\ne l}V_j)\). Since \(L\le3Z^3\), the divisibility gives \(W^3\le3K r_{kl}^3\). Moreover \(U_k\le U_i\prod_j r_{ij}\) for every \(i\): the lower estimate \(L\ge U_k^3\sum_j V_j^3\) and upper estimate \(L\le(U_i\prod_j r_{ij})^3\sum_j V_j^3\) compare the same sum. Transposition gives the corresponding bound for \(V_l\).

Let \(C_1\) be the product of entries \(r\) on the two other rows and \(C_2\) the product on the two other columns. Multiplying the four scale comparisons gives \((U_k V_l)^2\le W C_1 C_2\). Both \(r_{kl}C_i\) divide \(B\), and \(r_{kl}\mid B\), so \(r_{kl}^3 C_1 C_2\le B^3\). Thus
\[
 Z^6 \le W^3(C_1 C_2 r_{kl}^2)^3\le3K(r_{kl}^3 C_1 C_2)^3\le3K B^9 .
\]
Each minor charge is at most the cube of the product of the four entries in its complementary block. Each entry occurs in four blocks, so \(K\le B^{12}\). [Height inequality](../lean/WholeSquareXiaoHeight.lean)

## Comparison with rational-root elimination and the cofactor criterion

For a generic positive residual matrix \((r_{ij}^3)\), Rowland and Wu's Theorem 3 and Table 1 give an entry polynomial whose leading coefficient is the matrix determinant times the four \(2\times2\) minors through the entry. Every reduced denominator of \(a_{ij}^3/L\) divides that leading coefficient. The nine denominators have lcm \(L\) by primitivity. When the determinant and all minors are nonzero, the common denominator therefore divides the determinant times the product of the nine minors, each counted once. The determinant has absolute value at most \(6B^3\), giving the generic comparison \(Z^3\le L\le 6B^{15}\). Specialization of the leading coefficients requires a separate argument in this approach. The divisibility proof above treats zero minors directly and improves the exponent on every full grid. [Rowland–Wu, Theorems 3 and 6](https://arxiv.org/html/2409.02789)

The height inequality closes whenever \(B^n\le C Z^m\) with \(21m<6n\), giving \(Z^{6n-21m}\le 3^n C^{21}\). In particular \(B^4\le C Z\) implies \(Z^3\le81C^{21}\). At the exponent \(m/n=2/7\) this argument only constrains the constant. The existing cofactor criterion, for \(Q\) after removing the full inert part, gives \(Z^{32}<2048Q^9\) and closes under \(Q^2\le C Z^7\). The two lower bounds address different integer quantities. In particular a prime outside \(\Delta\) with a single nonunit cell may occur to arbitrary depth in \(B\) on a full local lift, while the cofactor is a unit there because it divides \(\Delta\). A uniform upper estimate for \(B\), or a quantitative relation to the cofactor strong enough to transfer a subcritical estimate, remains open. [Cofactor cutoff](../lean/WholeSquareTransverseCofactor.lean) · [Local cube lifts](WholeSquareTransversalSupport.md#Scope-of-the-ninth-equation) · [Residual cutoff](../lean/WholeSquareXiaoHeight.lean)

More precisely, if \(B^n\le C Q\) and \(Q^k\le D Z^m\), then \(Z^{6nk-21m}\le3^{nk}(C^kD)^{21}\) whenever \(21m\le6nk\). For example \(B^{16}\le C Q\) would make the weaker cofactor target \(Q\le D Z^4\) sufficient, with the explicit cutoff \(Z^{12}\le3^{16}(CD)^{21}\). The comparison with \(B\) is additional input to this implication. [Formal transfer](../lean/WholeSquareXiaoHeight.lean)
