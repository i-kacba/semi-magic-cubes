# Moving S-unit groups on the nine-root grid

The four normalized rectangle equations give a uniform count **per fixed group**. Every rational grid has multiplicative rank at least two. The standard toric bounded-height theorem at codimension four has empty applicability locus on the normalized fourfold. Even at rank at most four, there are full positive distinct algebraic grids of unbounded height with rational cube values. The obstruction does not settle the rational ninth-root problem or finiteness of rational grids.

## The common group and the two-rectangle count

For positive roots \(x_{ij}\), put \(z_{ij}=x_{ij}/x_{00}\), \(y_{ij}=z_{ij}^3\), and \(\Gamma_x=\langle z_{ij}\rangle\). Cubing is an isomorphism onto \(\langle y_{ij}\rangle\), so the two groups have the same rank \(r\le8\). The normalization is independent of scaling. For a primitive integral grid, each prime has minimum root valuation zero. Therefore the support of \(\Gamma_x\), measured by the primes with at least one nonzero normalized valuation, is exactly the set of primes dividing the primitive root product. Indeed, all normalized valuations vanishing is equivalent to all nine original valuations agreeing, and their minimum is zero. [Normalization and injectivity](../lean/WholeSquareProjectiveUniform.lean#L291)

The four anchored equations are
\[
y_{i0}+y_{0j}-y_{ij}=1,\qquad i,j\in\{1,2\}.
\]
In each one the positive terms cannot cancel one another, the negative term cannot cancel either positive term since the cells are distinct, and the full signed sum is one. The equations for \(R_{11},R_{22}\) together record both boundary axes. The two crossed rectangles \(R_{12},R_{21}\) also do so. The remaining entries are uniquely reconstructed as \(y_{i0}+y_{0j}-1\). Positivity and odd cubing recover the normalized roots, and primitive normalization is injective. This is a joint restriction on the four tuples even though two suffice to count candidates. [Nondegeneracy](../lean/WholeSquareArrangementCross.lean#L180) · [Opposite tuples](../lean/WholeSquareMovingUnits.lean#L14)

In detail, for any single fixed subgroup \(\Gamma\subseteq\mathbb Q_{>0}^{\times}\) of rank \(R\), write \(\Gamma^{(3)}=\{u^3:u\in\Gamma\}\). The triples for grids with \(\Gamma_x\subseteq\Gamma\) lie in the same fixed group \(\Gamma^{(3)}\times\Gamma^{(3)}\times\Gamma^{(3)}\) of rank \(3R\). Evertse–Schlickewei–Schmidt, Theorem 1.1 with coefficients \(1,1,-1\), bounds the number of eligible triples by \(A(3,3R)=\exp(18^9(3R+1))\), hence the number of primitive grids by \(A(3,3R)^2\). The same count applies to any fixed one of the opposite covers. For each grid one can also generate a subgroup of \((\mathbb Q^\times)^3\) from its four tuples, of rank at most four by construction. The bound for that subgroup still only counts solutions in that subgroup. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

The valuation embedding identifies \(\mathbb Q_{>0}^{\times}\) with \(\bigoplus_p\mathbb Z\). A basis of a finite-dimensional rational valuation span involves only finitely many primes, hence every finite-rank subgroup has finite prime support. If an infinite family of primitive grids exists, then for every finite \(S\) all but finitely many grids in the family have a prime outside \(S\) in their ratio support. Conversely, a bound by one fixed support, or confinement to finitely many fixed finite-rank groups apart from finitely many exceptions, would give global finiteness. Finiteness would itself give one common finite support by taking the union. An upper bound on the rank of each separate group supplies neither common support nor a height cutoff. The explicit quantity in the preceding paragraph bounds a cardinality.

The rank of a rational grid is at least two. A positive rational group of rank one is cyclic: its integer valuation vectors lie in a rational line, whose lattice is cyclic. Choose a generator \(w>1\) for the group of cube ratios. In the first anchored rectangle the two middle ratios are distinct and larger than one, and the last is larger than both. Thus its equation is \(1+w^m=w^k+w^\ell\) for \(0<k<\ell<m\) after swapping the middle values if necessary. The monic integer polynomial \(X^m+1-X^k-X^\ell\) has constant term one, so a rational root must be \(1\) or \(-1\). Rank zero would make all ratios one. The same proof applies to the ratios within any positive distinct rectangle using its smallest corner. [Cyclic-group exclusion in Lean](../lean/WholeSquareMovingUnits.lean#L38)

## The ambient torus has an empty nonanomalous locus

Use the normalized value chart in \(T=\mathbb G_m^8\) with \(y_{00}=1\), and its inverse image \(X\) under coordinatewise cubing on the normalized root torus. The value chart is an open subset of affine four-space parametrized by the two row and two column increments. The root chart is finite étale over it in characteristic zero and has dimension four. Both have the following property.

At any point, keep the first two rows fixed and add a single parameter \(t\) to each value in the last row. All four rectangle identities are preserved. In the value torus this is a line with at most three zero-cell parameters removed. In the root torus its inverse image with the six fixed roots held at their original values is the finite étale cover given by three cubings \(z_{2j}(t)^3=y_{2j}(0)+t\). The component through the original point has dimension one. It is contained in the coset obtained by fixing the five non-pivot coordinates of the first two rows, with dimension three and codimension five. In particular
\[
\dim Y=1>\max(0,s-5)\qquad\text{for }s=4,5.
\]
Thus every point is \(s\)-anomalous for \(s=4,5\). The same argument applies anywhere on the distinct-cell open by deleting collision parameters. At a positive real point the positive cube roots continue for small \(t\), and strict order and distinctness persist. The bounded-height loci of Habegger and Kühne are empty at both thresholds, including for their height cones. For \(s<4\) the fourfold itself is \(s\)-anomalous. For a positive rational point of rank \(r\) the least dimension of a subtorus containing it is \(r\), since the kernel of the exponent-to-coordinate-product map is a saturated lattice of rank \(8-r\). Applying the theorems to **exact subgroup intersections** at \(s\ge6\) would therefore only be relevant to rank two, since ranks zero and one are excluded. The higher-codimension anomalous loci and possible additional height-cone approximations are open here. Habegger's Theorem 1.2 bounds height ineffectively on its stated locus. [Habegger, Theorem 1.2 and Corollary 1.3](https://www.research-collection.ethz.ch/handle/20.500.11850/107140) · [Kühne, definition (1) and Theorem 2](https://arxiv.org/abs/1703.03891) · [Row shift and lift](../lean/WholeSquareMovingUnits.lean#L112)

Habegger's Corollary 1.4 gives finiteness on \(X^{\mathrm{oa}}\cap T^{[5]}\), which is empty here. Corollary 1.5 requires algebraic independence for every four characters with independent exponent vectors. The four coordinate characters \(z_{10},z_{01},z_{11},z_{02}\) have independent exponent vectors and an algebraic relation from \(R_{11}\). The general non-density conjecture discussed as Conjecture 1.1 in the paper would restrict the locus of rank at most three. It would still leave the rational points on the resulting proper subset and the ranks four through eight. [Habegger, Conjecture 1.1 and Corollaries 1.4–1.5](https://www.research-collection.ethz.ch/handle/20.500.11850/107140)

For comparison, through a positive distinct point there is no positive-dimensional coset contained in the fourfold. On a coset each coordinate is a constant times a character. The constants can be read at the positive point. Independence of characters in one rectangle implies that each coefficient block contains terms from both signs. Two or more blocks require two pairwise equal values of opposite signs, forbidden by distinctness. Thus the four coordinate characters agree in each rectangle and the pivot makes them trivial. Cubing does not change this argument. In particular the row curve above lies in a coset and does not assert that the coset is contained in the grid. For the entire fourfold there is no monomial identity in the normalized coordinates. After cubing, such an identity would give one between the eight distinct affine cell forms. Valuation at each distinct zero hyperplane proves the corresponding exponent zero. Consequently no finite union of proper cosets can contain the whole variety. These are geometric statements. A restriction witnessed solely by rational grids would require independent arithmetic. [Cell forms and Kummer cover](WholeSquareOuterSlopeGalois.md)

A full algebraic control lies even in rank at most four. Take the positive cube roots of the entries of
\[
\begin{pmatrix}
1&3&8\\
2&4&9\\
2^n&2^n+2&2^n+7
\end{pmatrix},\qquad 2^n>9 .
\]
All additive equations hold, including all four anchored equations, and all values are positive, ordered and distinct. The cube values generate a group contained in \(\langle2,3,2^n+2,2^n+7\rangle\), and cubing preserves the rank of the positive root group. The cube-value height is \(\log(2^n+7)\), since the pivot is one, and the root projective height is one third of it by the power formula. Adjoining the four positive cube roots of the generators gives a field of degree at most \(3^4\), and the root of \(2\) is irrational. Thus a height bound for rank at most four on the entire positive algebraic locus is false. [Value grid certificate](../lean/WholeSquareMovingUnits.lean)

## What the moving primes do to the nine-cell height

The stronger control with eight rational roots is the ellipse specialization \(t=(n+1)/n\) and \(n\equiv-1\bmod31\). Clearing the eight root denominators with \(2368n^2\) gives eight integer quadratic polynomials including the pivot \(A(n)\) and left neighbor \(C(n)\). The ninth value \(W(n)\) is an integer polynomial of degree six. At large \(n\) the eight roots and the positive real ninth root give a positive ordered distinct grid with all nine rectangle identities, including the four anchored equations. Its cube values all lie in \(\mathbb Q\). The ninth root has degree three on the progression by the certified noncube reduction. [Family and exact ninth equation](WholeSquarePerpendicularLabelOverlap.md) · [Modular obstruction](../lean/WholeSquarePerpendicularLabelOverlapControl.lean)

The eight non-pivot cube ratios can attain rank eight on this family. The following congruences use the raw polynomials, with \(W=U^3+S^3-A^3\) from the exact ninth equation. At each row, the target polynomial has valuation one and the other eight polynomials, including \(A\), have valuation zero. Polynomial evaluation modulo \(p^2\) depends only on \(n\bmod p^2\), so the certificate holds throughout the stated congruence classes. CRT imposes all eight rows and \(n\equiv-1\bmod31\) simultaneously.

| Target | \(p\) | \(n\bmod p^2\) |
|---|---:|---:|
| \(B\) | 17 | 0 |
| \(C\) | 5 | 9 |
| \(D\) | 11 | 6 |
| \(U\) | 19 | 1 |
| \(U_2\) | 29 | 0 |
| \(S\) | 43 | 16 |
| \(S_2\) | 41 | 13 |
| \(W\) | 23 | 19 |

For the cube ratios \(B^3/A^3,\ldots,S_2^3/A^3,W/A^3\), these valuations form a diagonal matrix with diagonal \(3,3,3,3,3,3,3,1\). This exhibits full rank even with eight actual rational roots. It also gives an independent obstruction to the ninth root being rational, via valuation one at 23. It is an explicit test of approaches using exact S-unit incidence and a rank restriction alone, with full rationality of the roots still missing. [Polynomial specialization and residue certificate](../lean/WholeSquareMovingUnits.lean)

All nine positive unnormalized cube values grow as \(\asymp n^6\). Their gcd is bounded by the gcd of \(A(n)^3,C(n)^3\), whose uniform bound follows from the integer Bézout identity in the prior certificate. Dividing by the full gcd therefore gives a primitive **cube-value vector** \(Y\) with \(h(Y)=6\log n+O(1)\). This vector is used only for projective value heights. The normalized root point has height \(h(Y)/3\) by the power formula and has eight rational root coordinates, including the pivot. For any finite set of primes \(S\), choose one large \(n_0\) in the rank-eight progression above. Constrain \(n\) to have the same residue as \(n_0\) modulo \(p^{1+\max_{ij}v_p(Y^{\rm raw}_{ij}(n_0))}\) for each \(p\in S\). Here \(Y^{\rm raw}\) denotes the nine polynomial values before division by the gcd. This preserves the valuations at those primes, also after primitive normalization. Use the infinite progression through \(n_0\) whose modulus is the lcm of these moduli and the original progression modulus.

Consequently the finite-place mass outside \(S\) is
\[
\sum_{p\notin S}\sum_{ij} v_p(Y_{ij})\log p
 =\sum_{ij}\log Y_{ij}-O_S(1)
 =54\log n+O_S(1)
 =9h(Y)+O_S(1).
\]
In the sup-norm metrics for the nine cell divisors, the weights at infinity are bounded on this family because all nine leading constants are positive. Exact rectangle incidence and eight rational cube roots thus permit essentially the full height contribution to escape every fixed set of places. They also allow the rational cube-value groups to escape every fixed finite-rank subgroup, since finite rank gives finite support. The rank bound, the number of rectangle representations and the nondegeneracy of all four equations do not produce the small outside-\(S\) mass needed by an ordinary Subspace Theorem argument on this model. Enlarging \(S\) separately for each point changes the assertion of the theorem. Moving target results move the forms while retaining a fixed finite set of places. [Nine-cell height metrics and actual Subspace Theorem scope](WholeSquareArrangementHeight.md) · [Ru–Vojta, Theorem 1.1](https://doi.org/10.1007/s002220050114) · [Statement in Quang, Theorem 2.4](https://arxiv.org/abs/1610.08391)

## Remaining arithmetic and verification

An absolute height bound, fixed support, or a finite exceptional family for actual rational grids would have to use a restriction that excludes these algebraic completions or adds more to the unit-equation argument. The full ninth rationality is one such available arithmetic distinction. Neither the empty toric open nor the control family disproves a bound on the rational locus. The existing nine-cell truncated Vojta comparison remains conjectural and also needs control on its proper exceptional subset. No fixed support search is needed for these conclusions. [Truncated comparison and exceptional-locus requirement](WholeSquareArrangementHeight.md)

The Lean module checks the two-rectangle injection, the rational-root argument, the rank-one exclusion in its cyclic formulation, simultaneous row variation and lift, the low-rank value grid identities, and the polynomial specialization and residues in the rank-eight example. The valuation, CRT, projective height and dimension arguments and the applications of ESS and the toric height theorem are given in the text. Eight declarations passed in the original environment with Lean 4.33.1 and the pinned Formal Conjectures and mathlib revisions. Their axiom lists contain only subsets of \(\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\). [Lean module](../lean/WholeSquareMovingUnits.lean) · [Source SHA-256 and kernel output](../evidence/WholeSquareMovingUnits.kernel.log)
