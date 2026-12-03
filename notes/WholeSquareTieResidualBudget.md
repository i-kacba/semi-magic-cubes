# Residual height and parity ramification on both transversal ties

Let \(Z\) be the largest root in a sorted positive primitive grid. In the crossed array \(a_{ij}=U_i r_{ij}V_j\), write \(B=\prod_{i,j}r_{ij}\), \(R_i=\prod_j r_{ij}\), and \(S\) for the common sum of three cubes. The crossed rows and columns are the two parities of transversal scores, which are products of three roots. Transposing this array interchanges the two parities. [Crossed array and canonical residues](WholeSquareXiaoMatching.md) · [Lean](../lean/WholeSquareTieResidualBudget.lean)

## Divisibility and height

A tie between different crossed rows \(i,k\) gives \(U_i^3R_i=U_k^3R_k\) after canceling the common product of the column factors. Primitivity and the magic sums give pairwise coprimality within either list of contents. Thus \(U_i^3\mid R_k\), \(U_k^3\mid R_i\), and \((U_iU_k)^3\mid B\). The transpose gives the other tie. This is the extra unconditional divisibility from the repeated score. It holds for a tied pair without a determinant hypothesis. [Matching divisibility](../lean/WholeSquareXiaoHeight.lean)

If the physical cube values are \(s+h_i+k_j\), with offsets \((0,h,H)\) and \((0,k,J)\), the determinant of their crossed array is
\[
 D_{\mathrm{cross}}=(3s+h+H+k+J)\big[(h^2-hH+H^2)-(k^2-kJ+J^2)\big].
\]
On the integer root grid it equals \((\prod_iU_i\prod_jV_j)^3\det(r_{ij}^3)\). The determinant factors give divisibility of \(D_{\mathrm{cross}}\). The controls below allow arbitrary depth in one residual entry while that determinant is a unit.

Write \(L_i\) for the product of residues in the two rows other than \(i\), and \(C_j\) for the analogous column product. For a tied row \(i\), the tie divisibility gives \(U_i^3\le L_i\le L_i^2\). For the singleton row \(i\), comparisons with rows \(a,b\) of the tied pair give \(U_i^2\le U_aU_bL_i\). Since \((U_aU_b)^3\le L_i\), cubing gives \(U_i^6\le L_i^4\). Thus \(U_i^3\le L_i^2\) at every row. The line comparisons here are \(U_i\le U_aR_a\) and \(U_i\le U_bR_b\), which follow by comparing the positive cube sums and bounding each residue in a line by its product. [Line comparisons in Lean](../lean/WholeSquareXiaoHeight.lean)

Take the position \(i,j\) of \(Z\), and put \(r=r_{ij}, u=U_i, v=V_j, W=\prod_{l\ne j}V_l\). The cube of the full column content product divides \(S\) by pairwise coprimality, so \(W^3\le 3(ur)^3\) from \(S\le3Z^3\). Column comparisons give \(v^2\le WC_j\). Therefore
\[
 Z^6\le3(u^9r^6)(rC_j)^3\le3B^9
\]
using \(u^9\le L_i^6\) and \(rL_i,rC_j\mid B\). The transpose gives the same inequality for a column tie. At a general point, use the separate row and column divisibilities by \(S\) to get
\[
 u^6\le3(vrL_i)^3,\qquad v^6\le3(urC_j)^3.
\]
Multiply and cancel \(u^3v^3\). This gives \(Z^3\le9(r^3L_iC_j)^3\le9B^9\), since \(r,rL_i,rC_j\mid B\). The row and column content products may share primes. Each product cube divides \(S\) separately, which suffices for this estimate.

For a uniform \(B^n\le C Z^m\) with \(C>0\), the tied bound gives \(Z^{6n-9m}\le3^n C^9\) and the general bound gives \(Z^{3n-9m}\le9^n C^9\). The respective useful thresholds are \(m/n<2/3\) and \(m/n<1/3\). In particular \(B^2\le CZ\) would give \(Z^3\le9C^9\) on both ties. A positive exponent and a supplied constant give effective enumeration of integral roots by a bounded box. These estimates give lower bounds on \(B\) for a grid of height \(Z\).

## The two oriented axes

Scale by a pivot cube to make it one. Write the two complements on the first axis as \(X,TX\) and on the second as \(Y,UY\), and put \(L=XY\). The offset attached to a complement \(a\) is \(a/(1-a)\). After dividing each entry by its two pivot-axis entries, the four interior cube values are
\[
 D=1-L,\quad E=1-UL,\quad H'=1-TL,\quad F=1-TUL.
\]
The two score triples, after removing their common scale, are \((DF,E,H')\) and \((D,F,EH')\). In this aligned order the tie is \(U=T\). Swapping the two other endpoints of one axis interchanges the physical parities, so the same aligned computation covers both ties. In particular
\[
 E-H'=(T-U)L,\qquad F-D=(1-TU)L.
\]
At the tie write \(R=1-TL\) and \(z=(T-1)/R\). The repeated reading in the surviving frame is \(f=(z+T)/(z-1)\) on the ordinary open. Eliminating \(z\) gives
\[
 4f(f-1)(T-2+TL)^3
 =4(T+1)(2T-1-T^2L)(T-2+TL)R.
\]
Here \(R\) is a cube on the full lift, so the surviving parity class \([K]\) is the class of the three-factor product on the right, with its factor \(4\) and with \(R\) omitted. In particular \(T+1\) measures an opposite-parity collision. On the axes it is read as \((X+TX)/X=(Y+TY)/Y\). The other factors satisfy
\[
 (2T-1-T^2L)+T(T-2+TL)=(T-1)(T+1).
\]
At good primes with \(T,R\) units and \(L\) integral, the three factors have distinct contacts except possibly at the simultaneous contact \(T=-1,L=-3\). Indeed if the last two vanish, their linear combination forces \(T=1\) or \(-1\). At \(T=1\), vanishing forces \(R=0\) in the residue field. At \(T=-1\), either of the last two vanishes only at \(L=-3\) when the residue characteristic is greater than three. [Aligned coordinates and signs](WholeSquareMixedCubicStars.md) · [Independent parity reading](WholeSquareTieIndependentParity.md)

## Local separation of the two arithmetic quantities

Take a prime \(p>41\) with \(p\equiv2\pmod3\). Every \(p\)-adic unit is a cube, and an element with valuation a multiple of three is also a cube. Work in the pivot-normalized cube values. In these examples a local choice of cube roots is integral and primitive at \(p\), since the pivot is one. The valuation of \(B\) is computed from the same successive row and column minima as for an integral primitive grid. Write \(\Delta\) for the product of the six axial cube gaps.

- **A new parity prime with all residual roots units.** Set \(X=2,L=6,Y=3\) and take \(T\equiv-1\pmod p\) with \(v_p(T+1)=n>0\), on \(U=T\). At the reduction \(T=-1\) the cube values over the rationals are
  \[
   \begin{pmatrix}
    1&-1/2&1/4\\
    -1&-5/2&-7/4\\
    1/3&-7/6&-5/12
   \end{pmatrix}.
  \]
  The entries, both axial gap triples and the crossed determinant \(-4715/1728\) are units. Also \(R=7\) and the last two parity factors reduce to \(-9\). Hence \(v_p(B)=v_p(\Delta)=v_p(D_{\mathrm{cross}})=0\), but \(v_p(K)\equiv n\pmod3\). The cube-value profile has a single exact tie and its other parity collides modulo \(p\).
- **Residual depth without parity ramification.** Set \(T=U=2,X=3\) and \(Y=L/X\), with \(v_p(1-L)=3h>0\). At \(L=1\) the cube rows are \((1,3/2,3)\), \((-1/2,0,3/2)\), and \((-1/5,3/10,9/5)\). Only the middle cube has positive depth, exactly \(3h\), because the axis denominators are units. Its local root has depth \(h\) and no transversal contains only nonunits. Consequently \(v_p(B)=h\). Both axial gap triples, the crossed determinant \(-476/125\), and all three parity factors are units. This also supplies a site with arbitrary residual depth, including depth one, on the exact single-tie locus.
- **Two strict parity digits at the same good prime.** Perturb the first control with \(v_p(U-T)=m>n\). The first score difference has depth \(m\), and the second has depth \(n\), since \(1-T^2=(1-T)(1+T)\) and \(1-TU=(1-T^2)-T(U-T)\). All other differences within the two parities are units. Their limiting score triples are \((25,7,7)\) and \((-5,-5,49)\), and \(\Delta\) stays a unit. The cubic digits of the strict parity coefficients can therefore be prescribed independently by taking \(m,n\) in the desired congruence classes modulo three. Here the coefficients have class \(4JV\), with \(J\) the common signed score invariant and \(V\) the Vandermonde of the selected parity. The invariant is a unit by its axial gap identity. All nine roots are local units. [Score invariant and strict class transfer](WholeSquareParityFrameFiniteness.md)

The first and third controls also work at infinitely many split primes. Take good primes splitting completely in the field generated by \(\zeta_3\) and the cube roots of the nine displayed unit values. Those residues are cubes and stay cubes after either perturbation by Hensel. The same choice for the nonzero values of the second control works after taking \(1-L=(-4/3)p^{3h}\), so the central cube divided by \(p^{3h}\) has residue one. [Chebotarev density theorem](https://doi.org/10.1007/978-3-662-03983-0)

The local conditions are open in the respective real and \(p\)-adic parameter spaces, with \(U=T\) imposed identically on the ties. Weak approximation in the rational coordinates \((T,L,X)\), or \((T,U,L,X)\) in the strict chamber, puts a rational cube-value profile in either physical real ordering and in any finite collection of these local conditions. Positive distinct real cube-value examples exist in both tie orderings. The construction imposes cube roots over \(\mathbb Q_p\) at the prescribed places and over the reals. The single requirement of rationality of the nine roots over \(\mathbb Q\) is a global constraint on this argument. [Real examples and full reconstruction](WholeSquareMixedCubicStars.md)

## Geometric branch count without a rank condition

The full root equations alone do not bound the number of parity branch points on curves in the tied model. Start at a rational cube-value profile in either physical real chamber, with aligned parameters \((T_0,L_0,X_0)\), and \(T_0-2+T_0L_0\ne0\). The real examples and openness give this choice. Keep \(X=X_0\) and take the graph
\[
 L=L_0+\epsilon(T-T_0)^n,\qquad n\ge1.
\]
For generic nonzero rational \(\epsilon\), the polynomial \(C=T-2+TL\) has \(n+1\) distinct roots. In fact \(C=A+\epsilon G\) for the coprime polynomials \(A=(1+L_0)T-2\), \(G=T(T-T_0)^n\). Multiple roots require a critical point of the nonconstant rational function \(A/G\), which has only finitely many critical values. Each point in a fixed finite set is a root for at most one \(\epsilon\), since \(A,G\) have no common zeros.

At a root of \(C\), the three distinct interior radicands take the values \(2(T-1)/T,\ T-1,\ (T-1)^2\). The other parity factors there are \(T+1\) and \((T-1)(T+1)\). The four axial radicands are nonzero after excluding finitely many values of \(T\). Indeed \(1-X_0\ne0\), \(1-TX_0\) is linear, and the two radicands with \(Y=L/X_0\) have respective numerators \(T(X_0+1)-2\) and \(X_0+T-2\) after clearing denominators. Thus the nine-root extension is unramified at each of the \(n+1\) simple contacts, over an algebraically closed field of characteristic zero. On every component of its normalization the parity radical has order one modulo three above each contact. The geometric Kummer extension defined by that radical branches there. The base is a graph in the profile plane and \(T\) is its coordinate. Each branch contact already exists on the profile graph before taking its full root lift. The real positive root lift through the chosen profile persists locally.

This gives geometrically unbounded branch count even on curves in the complete tied model meeting either real chamber. It supplies no growing sequence of rational points on those curves. The degree of each Kummer field extension is at most three throughout. [Branch-factor identities](../lean/WholeSquareTieResidualBudget.lean)

## What would give a uniform bound

The three factors of \(K\) record geometric branch contacts. On the fixed independent rank-two curves the branch count \(b_K\) controls the sum of the three map degrees by \(d_1+d_2+d_3\le b_K+36\). This is an inequality on a specified normalized profile curve. Neither the specialization of a simple branch at a rational point nor the factorization of \(D_{\mathrm{cross}}\) bounds the primes that hit it. The first local control exhibits arbitrarily many eligible primes even when \(B,\Delta,D_{\mathrm{cross}}\) are all units there. The second gives arbitrary \(B\)-depth with trivial parity digit. Thus a primewise comparison of the two quantities by those identities and the two local axis lifts cannot supply a uniform bound. An arithmetic restriction on the **global rational** full lifts could still give one. For example, a uniform subcritical upper estimate on \(B\) would finish either chamber with the explicit exponents above.

With high marker ranks the rank-two profile degree identity has no applicable fixed-curve premise. A finite menu of \([K]\) alone is also still missing a finiteness transfer on the unrestricted tied locus. A finite menu of the aligned class \([4T(T-1)]=[4\Delta^2]\) suffices on both ties without a rank restriction. Alternatively one can pair a finite surviving parity menu with a finite menu for at least one of the three shifted score classes per grid. In the strict chamber, a finite menu of the pair of parity classes suffices. These are qualitative transfers through the existing finiteness arguments. [Rank-two branch count](WholeSquareTieIndependentParity.md) · [All-rank class criteria](WholeSquareParityFrameFiniteness.md) · [Shifted scores](WholeSquareParityShiftedScores.md)

The kernel certificate covers the divisibilities, the physical height inequalities and power cutoffs, the determinant, score and contact identities, and the rational determinant evaluations. The geometric covering, valuation and approximation arguments are given above. [Kernel replay](../evidence/WholeSquareTieResidualBudget.kernel.log)
