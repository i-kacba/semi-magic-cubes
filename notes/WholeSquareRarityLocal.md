# Local factors for the whole semi-magic square

Write \(q=p^k\). The physical model samples nine roots modulo \(q\) and tests the equality of the six physical sums. The projected model samples the five roots on the first row and first column of the reindexed additive grid and asks whether the four remaining values are cubes. Both models admit zero and repeated residues. A primitive test excludes the all-zero class of roots modulo \(p\). Positivity and distinctness belong to the integer problem.

The permutation \((i,j)\mapsto(1-i-j,i-j+2)\) on indices modulo 3 turns the physical equations into the four rectangle equations, over any commutative ring. The four physical comparisons using row 2 and columns 0, 1, 2 already give the four rectangle equations by integer linear combinations. The free value coordinates of the additive grid \(g_{ij}=u_i+v_j\), \(v_0=0\), are
\[
  (g_{00},g_{10},g_{20},g_{01},g_{02})=(x^3,y^3,z^3,s^3,t^3).
\]
All nine roots are nonunits exactly when the five input roots are nonunits. [Additive reindexing](../lean/AdditiveGrid.lean) · [Lean ring and primitiveness checks](../lean/WholeSquareRarityLocal.lean)

## Exact finite factors

Let \(w(a)=\#\{r\bmod q:r^3=a\}\), \(I(a)=[w(a)>0]\), \(w_0(a)=w(a)[p\mid a]\), and \(I_0=[w_0>0]\). For two shared gaps \(d,e\), define
\[
 S_w(d,e)=\sum_a w(a)w(a+d)w(a+e),\qquad
 T_w(d,e)=\sum_a w(a)I(a+d)I(a+e).
\]
The exact primitive counts are
\[
 N_p^*(k)=\sum_{d,e}\left(S_w^3-S_{w_0}^3\right),\qquad
 C_p^*(k)=\sum_{d,e}\left(S_wT_w^2-S_{w_0}T_{w_0}^2\right).
\]
Use \(I_0\) in \(T_{w_0}\). Fix the two gaps before factoring over the row starts. The first row supplies three roots in either model. In each other row its first root is supplied and the two closures contribute root counts or indicators. Filtering every cell by \(p\mid a\) in the subtracted term is equivalent to filtering the five cross cells by this condition. The conventional normalized physical factor is \(q^{-5}N_p^*(k)\). The conditional acceptance probability on primitive crosses is \(C_p^*(k)/(q^5(1-p^{-5}))\). [Lean finite fibre sum and row moments](../lean/WholeSquareRarityLocal.lean)

The weights are explicit at every depth.

- \(w(0)=p^{k-\lceil k/3\rceil}\). If \(a\ne0\bmod q\), put \(n=v_p(a)<k\). Then \(w(a)=0\) unless \(n=3h\). For \(n=3h\), set \(u=a/p^{3h}\) and \(l=k-3h\). The weight is \(p^{2h}\) times the unit weight of \(u\bmod p^l\). The factor \(p^{2h}\) is the freedom from the truncated modulus after dividing by \(p^{3h}\).
- For \(p\equiv2\bmod3\) the unit weight is 1. For \(p\equiv1\bmod3\) it is 3 exactly when \(u\bmod p\) is a cube, and zero otherwise. The multiplicative group modulo \(p\) is cyclic. A unit digit lifts uniquely because \(3r^2\) is invertible. A root divisible by \(p\) instead requires its cube to vanish through \(\min(k,3)\).
- For \(p=3,l=1\) every unit has weight 1. For \(l\ge2\) the unit weight is 3 on \(u\equiv\pm1\bmod9\) and zero elsewhere. For \(3\nmid r,n\ge1\),
  \[
    (r+3^n h)^3\equiv r^3+3^{n+1}r^2h\pmod{3^{n+2}}.
  \]
  The target determines the root digit one place earlier than in the unramified calculation. The last root digit is free. For roots divisible by 3, the same \(r=3^h z\) scaling rule applies.

At an inert prime modulo \(p\), \(N_p^*(1)=C_p^*(1)=p^5-1\). Modulo \(4\), the class \(2\) is already a noncube. At split primes the formulas use the cube subgroup of \(\mathbb F_p^\times\). [Cyclic group, digit identities and modular controls](../lean/WholeSquareRarityLocal.lean)

## Zero blocks and the all-depth recurrence

For any \(a\times b\) chart with fixed \(v_0=0\), let \(d=a+b-1\) and let \(B\) mark the cells where we retain root multiplicities. Write \(D_{a,b,B}(k)\) for the weighted sum on the entire chart divided by \(p^{dk}\). Use \(D(0)=1\). Mark all cells for a physical count and the cross cells for the projection. For one closure use a \(2\times2\) chart with its three cross cells marked.

Take \(b_0=1\) for \(p\ne3\), and \(b_0=2\) for \(p=3\) when \(k\ge2\). At \(p=3,k=1\) take \(b_0=1\). Sum over additive charts modulo \(p^{b_0}\) whose values are cubes. Let \(\lambda\) be the unit weight there. The cells zero modulo \(p\) occur in disjoint complete bipartite components obtained by matching \(u_i\) to \(-v_j\) modulo \(p\). Write their row and column sizes as \(a_h,b_h\), their markings as \(B_h\), \(t=\sum_h(a_h+b_h-1)\), and \(s=\sum_h|B_h|\). A branch has normalized contribution
\[
 \lambda^{|B|-s}p^{-b_0d+(\min(k,3)-1)s-(\min(k,3)-b_0)t}
 \begin{cases}
  1,&k<3,\\
  \prod_h D_{a_h,b_h,B_h}(k-3),&k\ge3.
 \end{cases}
\]
To count primitive roots, omit the branch with the entire chart zero modulo \(p\). At \(p=3,b_0=2\), the cube test forces every zero edge to vanish modulo 9. There is only one residue chart representing a fully zero branch.

For the proof use a row and a column through one edge in each zero block. Their \(a_h+b_h-1\) differences recover all edges in that block. The union of these edges is a forest. Take one vertex potential per connected component and the differences along the forest edges. Recover all potentials by following the unique path from the component root, fixing the one global translation at \(v_0=0\). This is an integral change of coordinates over every residue ring. Given the base residue chart, the extra digit variables on the chosen edges are independent and uniform. Requiring all zeros to vanish through \(\min(k,3)\) then costs \(p^{-(\min(k,3)-b_0)t}\). At \(k<3\) a marked zero edge has weight \(p^{k-1}\). At \(k\ge3\), division of each zero-block value by \(p^3\) leaves independent uniform lower-precision charts. Each marked zero edge contributes \(p^2\) times its new root multiplicity. Distinct blocks have disjoint digit variables. The four closures can share several variables within a block. [Block coordinate and cube scaling identities](../lean/WholeSquareRarityLocal.lean) · [Exact recurrence evaluator](../evidence/WholeSquareRarityLocal.py)

For limits, the full-zero coefficient is \(p^{2|B|-3d}\). In every marked forest, including all subblocks of the projected chart, \(|B|\le d\). All the proper blocks have rational limits by induction on the number of vertices. The full-zero coefficient is at most \(p^{-d}<1\), and the limit in the block recurrence is obtained by dividing the sum over the other branches by \(1-p^{2|B|-3d}\). For the primitive full chart take the sum over the other branches and normalize by \(1-p^{-5}\). This gives exact rational formulas for the projected factors at every prime. Equivalently, compatibility at every finite level is existence of a cube root in \(\mathbb Z_p\) by compactness, and the projected acceptance events decrease with precision.

In the physical model a \(2\times3\) or \(3\times2\) block has all six cells marked and \(2|B|-3d=0\). Such a block exists in a primitive \(3\times3\) branch with two entire rows zero and one entire row equal to 1. Inside the small block the all-zero branch has coefficient 1, and its all-one branch is a positive contribution independent of \(k\ge3\). Thus along every residue class of \(k\) modulo 3 the small-block sum grows at least linearly. Every other proper block is subcritical. No partition of six vertices contains two critical blocks, so the primitive physical factor is \(\Theta_p(k)\). The unconditioned factor has a full-zero coefficient \(p^3\). The divergence includes \(p=3\) and comes from neighborhoods of the singular stratum. Ignoring exact ties and zero cells off the residue hyperplanes leaves the value-chart integrals unchanged, since those equalities have measure zero. [Critical exponents](../lean/WholeSquareRarityLocal.lean)

## Joint closure, marginal closure, and the product

For one closure let \(F=x^3+y^3-z^3\) with three independent uniform \(p\)-adic inputs. Dividing all three inputs by \(p\) preserves the event \(F\in\mathbb Z_p^3\) on their common-zero class. At infinite depth the marginal probability agrees with its value conditional on those three inputs being primitive and with its value conditional on the *five* inputs being primitive. Both limits are denoted by \(M_p\). The corresponding finite-depth conditional marginals can differ. The modular numerator 800 for modulus 4 uses five-input primitiveness. [Exact conditioning and comparison](WholeSquareRarityLocalLayers.md#which-inputs-are-primitive)

For \(p\ne3\), let \(U\) be the nonzero cubes modulo \(p\), let \(\lambda=\gcd(3,p-1)\) and let \(n_A\) count primitive triples modulo \(p\) with \(F\bmod p\in A\). The exact marginal is
\[
 M_p=\frac{n_U+n_{\{0\}}/(\lambda(p^2+p+1))}{p^3-1}.
\]
In a primitive zero class one root is a unit. Vary that root within its residue class to obtain a uniform \(F\) in \(p\mathbb Z_p\). A cube there has valuation \(3,6,9,\ldots\) and a cubical unit factor. Summing that geometric series gives \(1/(\lambda(p^2+p+1))\). At an inert prime,
\[
 M_p=1-\frac{p(p+1)^2}{(p^2+p+1)^2}.
\]
At 3, the balanced residues \(-1,0,1\) of each root cube modulo 9 give 12 primitive triples with \(F=\pm1\), six with \(F=0\), and eight rejected. In each primitive zero class the digit calculation gives a uniform \(F\) in \(9\mathbb Z_3\). The conditional cube fraction there is \(1/13\), so \(M_3=81/169\).

Let \(J_p\) be the joint primitive projected probability. The four closure values \(L_{11},L_{12},L_{21},L_{22}\) obey \(L_{11}+L_{22}=L_{12}+L_{21}\), and every triple of these linear forms in the five input *values* is independent. At an inert prime those five values are uniform modulo \(p\). The probability of at least one zero closure modulo \(p\), before conditioning on primitive roots, is exactly \(4/p-6/p^2+3/p^3\). The complement consists of unit cubes. A zero closure with one active unit input lifts to a cube with probability \(1/(p^2+p+1)\). The branch with all three active inputs nonunits has mass \(p^{-3}\). A union bound over the four possible rescued zero closures and then division by \(1-p^{-5}\) give
\[
 J_p=1-\frac4p+\frac6{p^2}+O(p^{-3}),\qquad
 \frac{J_p}{M_p^4}=1+O(p^{-3})\quad(p\equiv2\bmod3).
\]
The inert part of the ratio product converges to a positive number. The unrenormalized projected product \(\prod_p J_p\) vanishes already on inert primes by divergence of the sum of their reciprocals. For the latter, use the character modulo 3, whose \(L(1,\chi)=\sum_{n\ge0}((3n+1)^{-1}-(3n+2)^{-1})>0\). In the real Euler-product logarithms at \(s>1\), the difference of the two prime sums stays bounded as \(s\downarrow1\) while their sum diverges by the zeta pole. The prime-power terms of degree at least two stay bounded uniformly.

At split primes \(J_p=3^{-4}+O(p^{-1/2})\) and \(M_p=3^{-1}+O(p^{-1/2})\), using Weil's multiplicative character estimate. Expand the mod-\(p\) unit indicators and root weights using a cubic character, extended by zero at zero. The nine value forms are pairwise nonproportional. Choose a line direction outside their zero hyperplanes. Away from the \(O(p^{-1})\) fraction of parallel lines where two zeros coincide, each nonconstant character product comes from a polynomial with distinct roots of multiplicity 1 or 2. Weil's estimate gives the normalized error \(O(p^{-1/2})\). Zero closure classes change the answer by \(O(p^{-1})\) at most. A source for the estimate is Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41. These errors leave the split part of \(\prod J_p/M_p^4\) and the product after extracting a factor \(3^{-4}\) at split primes undetermined.

The computed joint and marginal probabilities differ from the rule \(J_p=M_p^4\). For example \(J_2=437266947/2045310715\) and \(M_2=31/49\). The evaluator also gives \(J_3=2219717316919/19966894784980\), \(M_3=81/169\), \(J_7=1424912878196910848771/6863233594942031028300\), and \(M_7=571/1083\). These rational values use the full block recurrence. [Exact rational evaluator](../evidence/WholeSquareRarityLocal.py)

CRT gives exact multiplication across different primes for a *finite* residue experiment, conditional on being primitive at those primes. The physical density limits are infinite. For the projected local-cube conditions, the vanishing raw product gives zero ordinary density of admissible integer crosses in dilating boxes. Fix any finite set of moduli first, bound by their density using CRT, and then take the infimum over such sets. Including the imprimitive classes replaces \(J_p\) by \(J_p(1-p^{-5})+p^{-5}\) as a finite-prime upper bound and gives the same conclusion.

A quantitative count of integer cubical closures, a height-uniform sieve, and any estimate for a finite nonzero renormalized product require further input. Density zero places no bound on the number of crosses and gives no conclusion about the target's truth.

## Small checks

| \(p\) | \(k\) | \(N_p^*(k)\) | \(C_p^*(k)\) |
|---:|---:|---:|---:|
| 2 | 1 | 31 | 31 |
| 2 | 2 | 1,856 | 500 |
| 2 | 3 | 151,552 | 11,152 |
| 3 | 1 | 242 | 242 |
| 3 | 2 | 1,692,738 | 20,898 |
| 3 | 3 | 1,042,687,242 | 2,445,066 |
| 7 | 1 | 299,214 | 5,646 |

Lean checks the small direct moments through \(2^3,3^2,7\) with kernel evaluation. The independent residue-block evaluator also reconciles both finite counts at \(3^3\) and evaluates the three limiting projections. Both programs count residue histograms. [Lean declarations](../lean/WholeSquareRarityLocal.lean) · [Finite and limiting replay](../evidence/WholeSquareRarityLocal.py)

## Formal scope

Lean checks the physical-to-additive equivalence, primitive reduction, finite fibre count, row-moment identity, good-prime cube kernel, the unit digit identities at all primes, the descent for nonunit branches, CRT on cube fibres, and the displayed small modular counts through \(2^3,3^2,7\). The marginal numerator modulo 4 is also checked in Lean, which certifies \(500/992>(800/992)^4\). The Lean consequences for critical growth, the inert-prime error, and the finite product bound use explicit recurrence or probability comparison hypotheses. The forest digit count, full \(p\)-adic limits, and analytic prime-product arguments are proved in this note. The limiting rational values and the extra \(3^3\) check are replayed by the exact-arithmetic evaluator. [Lean declarations](../lean/WholeSquareRarityLocal.lean) · [Exact recurrence evaluator](../evidence/WholeSquareRarityLocal.py)
