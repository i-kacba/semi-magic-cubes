# Principal-class contribution in the cubic dispersion

The proposed dispersion bound is equivalent to finiteness of primitive squares under GRH at every fixed prime scale \(P=Z^\beta\), \(\beta>4/3\). An unconditional comparison at a longer prime scale gives the same conclusion for the corresponding normalized threshold. The analytic estimates control all nonprincipal classes with their actual multiplicities. Exclusion of the class of \(1\) requires a different input.

## Exact decomposition

Use the primitive eight-root candidates \(S_Z\), with ninth value \(F\) in \([Z^3,(2Z)^3)\), and let \(W_Z(\kappa)\) count their multiplicities by positive cube-free kernel. Put \(M_Z=\sum_\kappa W_Z(\kappa)\) and \(N_Z=N_{\rm prim}(Z,2Z)=W_Z(1)\). The results below also apply to any selected subset of the candidates, with \(N_Z\) counting its exact completions. The existing uniform upper bound \(M_Z\ll_\varepsilon Z^{4/3+\varepsilon}\) holds for every such subset. [Construction and bound](WholeSquareRarityCount.md)

For \(P>2Z\), write \(Q(P)=\{P<p\le2P:p\equiv1\bmod3\}\), with primes only, and \(K=|Q(P)|\). Write \(c_p(n)=\operatorname{Re}\chi_p(n)\), with \(c_p(n)=0\) on multiples of \(p\). If \(F=\kappa t^3\), then \(0<t<2Z<p\) and \(c_p(F)=c_p(\kappa)\), including at primes dividing \(F\). Moreover \(R_\kappa=\#\{p\in Q(P):p\mid\kappa\}\le2\), since a product of three such primes would exceed \(P^3>(2Z)^3\). With \(A_\kappa=\sum_{p\in Q(P)}c_p(\kappa)\), the exact diagonal is
\[
 \sum_p c_p(\kappa)^2=\frac{K-R_\kappa+A_\kappa}{2}.
\]
This follows from the three possible score values \(1,-1/2,0\).

For \(\kappa=1\) every score is 1. Hence the positive off-diagonal dispersion decomposes as
\[
 {\cal D}_Z(P)= K(K-1)N_Z+{\cal D}_Z^*(P),\qquad
 0\le{\cal D}_Z^*(P)\le \sum_{\kappa>1}W_Z(\kappa)|A_\kappa(P)|^2. \tag{1}
\]
The right inequality deletes a nonnegative diagonal before taking the positive part. Thus any uniform bound \(|A_\kappa|\le B\) gives \({\cal D}_Z^*\le (M_Z-N_Z)B^2\). This estimate permits arbitrary concentration at a single nonprincipal kernel. The signed off-diagonal sum has the same principal term. Its nonprincipal term has absolute value at most \((M_Z-N_Z)(B^2+K)\). When \(K\ge2\) and \({\cal D}_Z^*<K(K-1)\), the strict threshold \({\cal D}_Z<K(K-1)\) holds exactly when \(N_Z=0\). [Lean identities and quantified threshold](../lean/WholeSquareRarityPrincipalClass.lean)

## Kummer characters and uniform conductor

For \(\kappa>1\) let \(E=\mathbb Q(\zeta_3)\) and \(L_\kappa=E(\sqrt[3]{\kappa})\). The cubic has no rational root, so a square-degree extension cannot contain a root. The extension over \(E\) is cyclic of degree three and the splitting field over \(\mathbb Q\) has group \(S_3\). By class field theory the two nontrivial characters of \(\operatorname{Gal}(L_\kappa/E)\) correspond to conjugate primitive Hecke characters with the same conductor \(\mathfrak f_\kappa\). The conductor–discriminant formula gives \(\mathfrak d_{L_\kappa/E}=\mathfrak f_\kappa^2\). The relative discriminant divides the discriminant \((-27\kappa^2)\) of the integral power basis.

Away from \(3\kappa\) the extension is unramified. At \(\mathfrak p\mid p\mid\kappa\), \(p\ne3\), the valuation of \(\kappa\) is 1 or 2, forcing total ramification by the valuation of its cube root. This is tame, with discriminant exponent two and character conductor exponent one. At \(\lambda=(1-\zeta_3)\), \(\nu_\lambda(27\kappa^2)=6+4\nu_3(\kappa)\le14\), so \(\nu_\lambda(\mathfrak f_\kappa)\le7\). Consequently
\[
 \mathrm N\mathfrak f_\kappa\le 3^7\operatorname{rad}_{\ne3}(\kappa)^2
 \ll Z^6,\qquad
 D_{L_\kappa}=3^3(\mathrm N\mathfrak f_\kappa)^2\ll Z^{12}.
\]
The finite-order characters have trivial complex infinity type. The gamma shifts are fixed and the analytic conductor at height \(u\) is \(\asymp 3\mathrm N\mathfrak f_\kappa(1+|u|)^2\). In particular all logarithmic conductor losses at a fixed polynomial scale are uniform. [Artin–Hecke identification, functional equation and conductor–discriminant formula, Thorner–Zaman §2.3](https://arxiv.org/html/1803.02823v3#S2.SS3) · [Local ramification and conductor, Serre, *Local Fields*, chapters IV and VI](https://doi.org/10.1007/978-1-4757-5673-9)

The identity at split rational primes is the Kummer Frobenius relation \(\operatorname{Frob}_{\mathfrak p}(\sqrt[3]{\kappa})/\sqrt[3]{\kappa}\equiv\kappa^{(p-1)/3}\bmod\mathfrak p\). The two primes of \(E\) over \(p\) yield conjugate values, so their sum is \(2c_p(\kappa)\). An inert unramified rational prime contributes a prime of norm \(p^2\) to the Hecke prime-ideal sum. There are \(O(\sqrt P)\) such terms in the dyadic range. Primes dividing \(\kappa\) have zero score and are excluded by ramification. The prime 3 is outside the range. Equivalently, writing \(\pi_C(x,L_\kappa/\mathbb Q)\) for unramified primes in conjugacy class \(C\), the rational prime sum is exactly
\[
 A_\kappa(P)=\Delta\pi_{\{1\}}-\tfrac12\Delta\pi_{\{(123),(132)\}},
 \qquad \Delta\pi_C=\pi_C(2P)-\pi_C(P).
\]
Transpositions correspond to inert rational primes in \(E\) and have coefficient zero. This also accounts for all primes dividing \(F\).

## Uniform bounds for the nonprincipal term

Assume GRH for \(\zeta_{L_\kappa}\) for all the occupied nonprincipal kernels. The effective Chebotarev bound of Lagarias–Odlyzko, Theorem 1.1, gives an error \(O(\sqrt P\log(D_{L_\kappa}P^6))\) for each term here. The restriction \(P\gg(\log D_{L_\kappa})^2(\log\log D_{L_\kappa})^4\) in this form is automatic at every fixed polynomial scale. The contributions \(1/6\) and \((1/2)(2/6)\) cancel. Uniformly at \(P=Z^\beta\), with \(\beta>1\) fixed, this gives
\[
 |A_\kappa|\ll_\beta \sqrt P\log Z,\qquad
 {\cal D}_Z^*\ll_\beta (M_Z-N_Z)P\log^2 Z
                  \ll_\beta (M_Z-N_Z)K\log^3 Z . \tag{2}
\]
One can use the GRH for the fixed \(\zeta_E\) and the two cubic Hecke functions in place of GRH for their product \(\zeta_{L_\kappa}\). The factorization and absence of nontrivial poles of the latter two functions also explain why the nonprincipal prime sums have no pole term. [Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem*, Theorem 1.1, Durham Proceedings, pp. 409–464, quoted with its range in (1.3)](https://arxiv.org/html/1803.02823v3#S1.SS1) · [Grenié–Molteni, explicit form under GRH](https://doi.org/10.1016/j.jnt.2018.12.005)

Unconditionally use Theorem 5.1 of Thorner–Zaman over \(E\), with their parameter \(\mathcal Q_\kappa\asymp\mathrm N\mathfrak f_\kappa\) up to fixed factors. Their possible exceptional term comes from a real character of the cyclic group of order three. The only such character is trivial, and its coefficient is identical for the three Frobenius classes. It cancels with the ordinary main term in their weighted sum with coefficients \(1,-1/2,-1/2\). For \(P\ge \mathcal Q_\kappa^{C}\) with an absolute effective \(C\), and using the \(O(\sqrt P)\) inert correction, this proves
\[
 |A_\kappa(P)|\ll \frac{P}{\log P}
     \left(e^{-c\log P/\log(C_0\kappa^2)}
             +e^{-c\sqrt{\log P}}\right)+\sqrt P, \tag{3}
\]
with absolute effective constants. The denominator in the first exponential is allowed to be larger than the log of the actual conductor. At \(P=Z^{3/2}\) the theorem has no uniform admissible range for the largest conductors, and even where its range holds the first exponential gives only a constant when \(\log\mathcal Q_\kappa\asymp\log Z\). It does not give (2) there. [Thorner–Zaman, (3.1) and Theorem 5.1](https://arxiv.org/html/1803.02823v3#S5.SS1)

For each \(A>0\), taking \(P=\exp(C_A(\log Z)^2)\) with \(C_A\) large enough gives \(|A_\kappa(P)|\ll_A KZ^{-A}\) uniformly in \(\kappa>1\). Both exponentials in (3) then have exponent at most a negative constant times \(\log Z\), with an arbitrarily large constant. The inert correction divided by \(K\asymp P/\log P\) is smaller than every inverse power of \(Z\). Using (1) and increasing \(A\) in the individual estimate if needed gives
\[
 0\le \frac{{\cal D}_Z(P)}{K(K-1)}-N_Z\ll_A Z^{-A}. \tag{4}
\]
This estimates the normalized error. The bound (3) at this scale does not give the much smaller unnormalized target \(O_\varepsilon(M_ZKZ^\varepsilon)\).

## Exact logical scope

For any fixed \(\beta>4/3\), eventual \({\cal D}_Z(Z^\beta)\ll_\varepsilon M_ZKZ^\varepsilon\) for every \(\varepsilon>0\) implies \(N_Z=0\) eventually by (1), with a power margin \(\beta-4/3\). This implication is unconditional. Conversely, for sufficiently large \(Z\) with \(N_Z=0\), inequality (2) gives exactly that weighted bound under GRH. Thus under GRH the old weighted estimate at these polynomial scales is equivalent to finiteness of primitive grids. This is a genuine converse, beyond the observation that the local residue scores measure additional data at a fixed finite prime list.

Under GRH, (1)–(2) also give \({\cal D}_Z/(K(K-1))=N_Z+O_\varepsilon(Z^{4/3-\beta+\varepsilon})\) for \(\beta>4/3\). The signed off-diagonal sum satisfies the same formula, by its absolute nonprincipal error bound following (1). At the superpolynomial scale in (4), the equivalence between \(N_Z=0\) eventually and the exact threshold \({\cal D}_Z<K(K-1)\) is unconditional. The long-prime formula approximates the unknown integer \(N_Z\), with its vanishing left open. For the full candidate family, eventual dyadic emptiness is equivalent to finiteness because every height lies in the band beginning at that height and bounded integer boxes are finite. For restricted families it bounds only the retained completions. No unconditional converse for the original weighted estimate at \(P=Z^{3/2}\) follows from the cited result.

## A separate additive distribution problem

One can work with an eight-root measure before assigning any cubic kernel. To separate variables, start with the actual positive distinct anchor rectangles \(r=(a,b,d,u)\), with \(a<b,d\), \(u>b,d\), all roots less than \(2Z\) and \(a^3+u^3=b^3+d^3\). Independently define the following two integer sets:
\[
 \begin{split}
 C_r&=\{\,c>b:\exists v<2Z,\ v^3-c^3=d^3-a^3,\ c<2Z\,\},\\
 E_r&=\{\,e>d:\exists w<2Z,\ w^3-e^3=b^3-a^3,\ e<2Z\,\}.
 \end{split}
\]
The witnesses \(v,w\) here are positive integral roots and are unique when they exist. Their inequalities and the anchor relation enforce three closures. Allow the missing value \(c^3+e^3-a^3\) to be outside the band at this stage. Allow coincidences among the eight roots outside the anchor as well. If the ninth value closes at a root in the target band, then the resulting rows and columns are strictly increasing. Distinct positive offsets on both axes force all cells to be distinct by the positive cube progression obstruction. This enlargement therefore introduces no spurious exact completions. Primitivity is imposed by the following Möbius factorization, with no restrictions on \(F\):
\[
 A_Z(\alpha)=\sum_{r} e(-\alpha a^3)
     \sum_{\ell\mid\gcd(a,b,d)}\mu(\ell)
      \left(\sum_{\substack{c\in C_r\\ \ell\mid c}}e(\alpha c^3)\right)
      \left(\sum_{\substack{e\in E_r\\ \ell\mid e}}e(\alpha e^3)\right), \tag{5}
\]
where \(e(x)=e^{2\pi i x}\). The inner sum of divisor weights is precisely the indicator \(\gcd(a,b,c,d,e)=1\). Both factors are independently enumerated with two fixed gaps for each anchor. The triangle bound applied **after** the Möbius cancellation gives \(|A_Z(\alpha)|\ll_\varepsilon Z^{4/3+\varepsilon}\) by the same anchor and gap-divisor argument for the enlarged set. [Anchor count](WholeSquareDeterminantCount.md) · [Cube progression and translated cell injectivity](../lean/CubeProgressions.lean)

For a widened target let \(H=\lfloor Z^{1/6}\rfloor\) and let \(V_H=(H+1)^{-1}|\sum_{j=0}^H e(j\alpha)|^2\) be the Fejér kernel. Set \(f_Z=\sum_{Z\le j<2Z}e(\alpha j^3)\). The signed bilinear integral
\[
 \int_0^1 A_Z(\alpha)\overline{f_Z(\alpha)}V_H(\alpha)\,d\alpha
\]
is the exact nonnegative sum of \((1-|F-j^3|/(H+1))_+\) over these eight-root candidates and \(j\) in the band. It counts every exact completion with weight one and every \(|F-j^3|\le H/2\) with weight at least \(1/2\). This widens the target to a distribution problem on nonzero discrepancies as well. In particular emptiness of exact completions and GRH for their complementary cube classes place no bound on these additional terms.

A first contribution can be controlled unconditionally. Set \(Q=\lfloor Z^{1/6}\rfloor\), \(X=\lfloor Z^3/Q\rfloor\), and take the union \(\mathfrak M\) of radius \(1/(qX)\) arcs around reduced fractions of denominator \(q\le Q\). Its measure is \(O(Q^2 Z^{-3})\). Together with \(|f_Z|\le Z\), \(V_H\le H+1\) and the proved bound on \(A_Z\), this gives
\[
 \int_{\mathfrak M}|A_Z\overline{f_Z} V_H| \ll_\varepsilon
            Z^{4/3+\varepsilon} Z (H+1)Q^2 Z^{-3}
          \ll_\varepsilon Z^{-1/6+\varepsilon}.
\]
More generally, widening by \(H=O(Z^\gamma)\) and taking \(Q=O(Z^\nu)\) gives a power gain whenever \(\gamma+2\nu<2/3\). On the complementary arcs, Dirichlet approximation supplies \(Q<q\le X\) with \(|\alpha-a/q|\le 1/(qX)\le q^{-2}\). The cubic Weyl inequality gives \(|f_Z|\ll_\varepsilon Z^{1+\varepsilon}Q^{-1/4}\). Combining it with \(|A_Z|\ll_\varepsilon Z^{4/3+\varepsilon}\) and \(\int V_H=1\) only gives \(O_\varepsilon(Z^{7/3+\varepsilon}Q^{-1/4})\). [Weyl inequality, Vaughan, *The Hardy–Littlewood Method*, Lemma 2.4](https://doi.org/10.1017/CBO9780511470929)

A signed estimate \(O(Z^{-\delta})\) on those complementary arcs for (5) with the widened kernel would finish the stronger near-cube exclusion. This controls small nonzero discrepancies, which the Kummer principal term for \(F\) cannot address. An estimate on the absolute integrand cannot do this when at least one eight-root candidate remains. The trigonometric product has nonnegative Fourier coefficients and some coefficient at least one, coming from one candidate, one \(j\), and the Fejér coefficient at zero. Thus its full \(L^1\) norm is at least one and its minor-arc \(L^1\) norm is at least \(1-O_\varepsilon(Z^{-1/6+\varepsilon})\). The outstanding step is cancellation across the separately parameterized anchors and far pairs, with the signed coefficients in (5).

The Lean module checks the exact principal contribution, the weighted bound on the other classes, and the pointwise and eventual threshold equivalences including a direct cube-score specialization. All six declarations passed in the original environment with the pinned Lean 4.33.1. The conductor, prime estimates, and additive bilinear analysis are written arguments. [Pinned compiler, SHA-256 and axiom output](../evidence/WholeSquareRarityPrincipalClass.kernel.log)
