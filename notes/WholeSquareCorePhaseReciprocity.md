# The two-axis phase selection and cubic reciprocity

The one-factor integrality criterion needs bounded prime support for at least one of the nine factors of some increasing line pair. There are \(2\cdot3\cdot3\cdot3=54\) choices of axis, pair, opposite line and Eisenstein phase. All 54 can have prescribed fresh prime witnesses in a single finite-place test at a common rational parameter. The cross-axis cubic reciprocity of the selected products does not bound those primes. [One-factor readout and its exact denominators](WholeSquareCorePhaseIntegrality.md)

## A fixed core admissible at every place

Use the known rational pairs with difference of cubes \(7\), in the order
\[
 (x_j,y_j)=(1265/183,1256/183),(2,1),(73/38,17/38).
\]
Put \(b_j=y_j^3\), \(a=1/100\), and \((u_i,v_i)=(0,1),(1,7),(1,0)\). The seed roots \(r_{ij}\) have rows \(1,x_j,y_j\), so \(r_{ij}^3=u_i b_j+v_i\). Clearing each row separately gives the fixed table
\[
 c=\begin{pmatrix}
 1&1&1\\
 48070&13908&13359\\
 47728&6954&3111
 \end{pmatrix},\qquad r_{ij}=\mu_i c_{ij},\quad
 \mu=(1,1/6954,1/6954).
\]
Each row has gcd one. The pole formula is
\[
 s_i=\frac{u_i}{a u_i+v_i},\quad t_j=-\frac1{b_j-a},\quad
 U_i=(a u_i+v_i)w-u_i,\quad V_j=1+(b_j-a)w,
 \qquad
 X_{ij}(w)=\frac{r_{ij}^3}{U_i V_j}
          =\frac1{w-s_i}-\frac1{w-t_j}.
\]
The marks are disjoint, with \(s_i\) increasing and \(t_j\) decreasing in their indices. For \(w\) above all the marks the table is positive and increasing on both axes. Cells have different pairs of poles so a real subinterval can avoid all equalities. Root lifts obtained by taking the three \(U_i\) and three \(V_j\) cube roots have the exact same rational labelled rectangle quotients at every place, since the row and column factors cancel.

The mark \(s_0=0\) gives a full exact-core local lift at **every** finite prime, including the bad primes. Choose \(w=p^{3k}\) for \(k\) sufficiently large. Then \(U_0=w\), the other two \(U_i\) are near \(-1\), and every \(V_j\) is near 1. Take \(p^k\) as the cube root of \(U_0\) and choose unit cube roots of the other factors by openness of the nonzero cubes near \(\pm1\). This works also at \(p=3\) by choosing \(k\) large enough. After multiplying the roots by \(p^k\) the top row is a unit row. The depths in row \(i\) are the depths of \(c_{ij}\) plus \(k+v_p(\mu_i)\) for \(i=1,2\), which is nonnegative by choice of \(k\). Row minima remove exactly this shift, and the column minima are zero. Thus the exact residual depths are those of the displayed \(c\). This construction certifies local admissibility and a real chamber for the same fixed core. [Rooted pole profile](WholeSquareProfileContentInverse.md#both-axes-at-fixed-profile) · [Seed and residual depth checks](../lean/WholeSquareCorePhaseReciprocity.lean)

## Fresh witnesses for every phase on both axes

Exclude the core primes, denominators, 3 and primes of collision of the six marks. Also exclude primes dividing any nonzero constants in the gap formulas below. Choose rational primes splitting completely in a single finite normal extension containing \(\zeta\) and cube roots of the nonzero \(U_i,V_j\) values at the marks and of their nonzero slopes. Chebotarev provides arbitrarily large such primes. The following test works for any fixed separated pole profile with full local lifts at the places where exact core depths are prescribed. The explicit table above supplies these at all places.

For rows \(i<k\), opposite column \(j\) and phase \(h\), fix the place above a new rational prime \(p\) and take \(w=t_j+p^{3k_0}\), with \(k_0>0\). The factor \(V_j\) has depth \(3k_0\), and all other factors are unit cubes. A common \(p^{k_0}\) on the roots gives one unit column, and the other two have depth \(k_0\). All row contents are units and the residual core is a unit. Before the common scaling, the row multiplier is \(D_i=\mu_i/U_i^{1/3}\). At the mark the cubes \((D_i c_{ij})^3\) have the same unit limit on all rows, since
\[
 (u_k b_j+v_k)U_i-(u_i b_j+v_i)U_k
   =(u_kv_i-u_i v_k)V_j .
\]
This numerator identity also gives the cube difference exact depth \(3k_0\). The \(U_i\) cube roots admit independent phase choices, so choose the two row multipliers with \(D_kc_{kj}/(D_i c_{ij})\equiv\zeta^h\). Only that one factor in the three-phase splitting of the chosen cube difference vanishes at the chosen prime ideal. Its depth is exactly \(3k_0\). Using local primitive coordinates for \(D_k/D_i\) changes the factor only by a unit.

For a column pair \(j<l\) and opposite row \(i\), choose \(w=s_i+p^{3k_0}\) and use the transpose calculation. The separate column multipliers from \(V_j^{-1/3}\) permit all phase choices for that pair. The identity
\[
 (u_i b_l+v_i)V_j-(u_i b_j+v_i)V_l=(b_j-b_l)U_i
\]
gives the same depth. This time one row is a unit and the two other rows have depth \(k_0\). The opposite axis selects the other triple of marks, so the two constructions never require a simultaneous collision of two marks at one prime.

Choose a distinct rational witness prime for each of the 54 cards. These are witnesses, and can also hit other cards. At a fixed opposite mark, the phase ratios for pairs \(01,12,02\) satisfy \(q_{02}=q_{01}q_{12}\), which makes a prime private to one pair impossible there. A nonreal phase at one prime ideal also has its conjugate match at the conjugate ideal above the same rational prime. Distinct witness primes can still be assigned as above, and one can repeat the test to give any finite number of witnesses per card.

Every prescription is open in the local parameter. Weak approximation gives one rational \(w\) in all 54 disks, in the chosen real interval and in any of the prescribed exact-core disks at old places. Thus the **same nine rational cube values** admit full local root vectors in every specified completion, and they have all nine exact rectangle readings in each lift. One may clear the rational values by a common cube to get an integer additive value matrix. This construction does not give nine roots in \(\mathbb Q\). It rules out a fixed finite-place implication from full local cubeness and local core depths to bounded support of the best card. It makes no claim about solubility of the diagonal rational point problem. [Polynomial contacts and common-endpoint phases in Lean](../lean/WholeSquareCorePhaseReciprocity.lean)

## What the product reciprocity actually tests

Now take an actual rational full grid on any fixed core. Fix one phase factor per row pair and one per column pair, and let \(P_R,P_C\) be their respective products in \(K=\mathbb Q(\zeta)\). The exact rectangle identities put each good prime of a row-pair factor over its column mark, and each good prime of a column-pair factor over its row mark. For example, a row-pair factor can vanish only with both reduced entries of \(u:v\) units. Cubing its congruence fixes the ratio of the two reciprocal row coordinates to the ratio in column \(j\) of the cube matrix. The third follows from the rank-two row relation. The resulting row vector is proportional to that column, which is exactly the column mark in the coupled projective chart. Thus \(P_R,P_C\) have disjoint support away from the core and collision primes. Choose \(S_C\) to contain these bad primes and the places over 3. By the one-factor extraction,
\[
 P_R=\Gamma_R Z_R^3,\qquad P_C=\Gamma_C Z_C^3,
\]
with \(\Gamma_R,\Gamma_C\) drawn from a finite \(S_C\)-supported menu. This is obtained before invoking any reciprocity law.

In the cubic Jacobi symbol with denominator the outside-\(S_C\) part of \((P_C)\), each prime ideal occurs with exponent divisible by three. Hence
\[
 \left(\frac{P_R}{(P_C)_{S_C^c}}\right)_3=1
 \qquad\text{and}\qquad
 \left(\frac{P_C}{(P_R)_{S_C^c}}\right)_3=1.
\]
At the bad places the cubic Hilbert symbols depend only on \(\Gamma_R,\Gamma_C\), including the correction at the place over 3. At a tame prime outside \(S_C\) the arguments are both units modulo cubes, so the Hilbert symbol is trivial there. The global product formula thus gives exactly the formula for the two fixed cube classes. This formulation retains the corrections even if the two original products have common factors at bad primes.

If one strips the denominator to its radical, the separate symbols need not be trivial. At any such prime \(\mathfrak q\) of \(P_C\) they are
\[
 \left(\frac{P_R}{\mathfrak q}\right)_3
   =\left(\frac{\Gamma_R}{\mathfrak q}\right)_3 .
\]
These are cubic characters of a finite collection of constants. Extend the splitting field in the local construction by the cube roots of the whole finite coefficient menu. The witness primes can then make every such character trivial, for every selection of the six factors on the fixed core. If instead reciprocity is applied to primitive prime generators from the cube roots \(Z_R,Z_C\), the resulting symbols can couple the moving signs. They still do not provide a size bound by themselves. For example arbitrary distinct large primary primes with all cross symbols trivial can be selected successively by splitting the cube roots of the already chosen generators, in addition to the fixed field. Cubic reciprocity then gives the reverse symbols as well. This is a statement about the symbol tests, with no assertion that the chosen primes realize the cube-root factors of a global grid. [Cubic reciprocity, Ireland and Rosen, ch. 9](https://doi.org/10.1007/978-1-4757-2103-4) · [Related reciprocity rows with moving primes](WholeSquareInterceptReciprocity.md#global-cubic-reciprocity-and-a-finite-rank-test)

These tests give no further height or support restriction on all grids. Even for a fixed locally admissible core they cannot select a bounded-support card by local depths or the displayed product law. The effective statement remains conditional on bounded support of a phase factor on actual full rational points. A bound supplied as a function of the core yields an effective cutoff per table, with a finite search when the core entries also have a supplied bound. It gives no absolute cutoff over growing cores without another global comparison.

Lean checks the pole and gap identities, the exact seed, the depth preservation under row shifts, the common-endpoint phase relation, the card count and invariance of any cubic bilinear pairing under cube multiplication. Openness, weak approximation, Chebotarev and the interpretation of cubic reciprocity are written inputs. [Lean](../lean/WholeSquareCorePhaseReciprocity.lean) · [Pinned audit](../evidence/WholeSquareCorePhaseReciprocity.kernel.log)
