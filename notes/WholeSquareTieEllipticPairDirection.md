# The auxiliary elliptic direction for the 19,100 cutoff

For an index vector \(a=(n,m,\ell)\ne0\), choose \(k\) with maximal \(|a_k|\). With \(A=|a_k|\), the maps
\[
 j\longmapsto
 \left(\left\lfloor\frac{10(jx\bmod A)}{A}\right\rfloor,
       \left\lfloor\frac{10(jy\bmod A)}{A}\right\rfloor\right)
\]
send \(0\le j\le100\) into \(10^2\) boxes. Take \(x,y\) to be the other two indices multiplied by the sign of \(a_k\). Two distinct inputs in the same box give their positive difference \(q\) and an integer vector \(v\) with \(v_k=q\). Euclidean division proves \(10|qa_i-a_kv_i|<|a_k|\) for every \(i\). The maximal choice of the pivot and integrality then give \(|v_i|\le q\). This handles negative indices, common factors and zero off-pivot indices. [Lean](../lean/WholeSquareTieEllipticPairDirection.lean)

Put \(N=\|v\|^2\) and \(D=a\cdot v\). The orthogonal residual has squared norm \(S=\|a-(D/N)v\|^2\). Testing the minimizing scalar against \(a_k/q\) gives \(q^2 S\le2a_k^2/100\), since the pivot error is zero. The pullback degree is \(3N\le9q^2\), so
\[
 3N\le 90\,000,\qquad
 (3N)S\le18\|a\|^2/100.
\]
These estimates also hold with the image degree in place of \(3N\), including imprimitive \(v\). Lean checks the minimization identity and the two-coordinate estimate. The same proof separates the finite box count from the projection algebra, so a change in the number of coordinates would require a new box count and residual sum. In a higher Mordell–Weil rank the current theorem still applies to triples on one common orbit. A joint approximation for several generators would require additional simultaneous coordinates.

Over \(\overline{\mathbb Q}\), the checked point map sends \(B\) to its base change \(\bar B\). Choose \(t\) with \([N]t=[-D]\bar B\). Then \(P_i=[a_i]\bar B+[v_i]t\) lies on the translated image, and
\[
 [N]P_i=[Na_i-v_iD]\bar B,\qquad
 \sum_i\widehat h(P_i)=S\widehat h(\bar B).
\]
Lean represents the translated image by its set of geometric points and checks this identity on the concrete base-changed Weierstrass curve. Surjectivity of positive integer multiplication on that point group is an explicit input. The pinned elliptic curve library supplies the base-change map, and its elliptic curve sources lack an applicable surjectivity theorem.

The final `surface_index_box` composes the construction with `ambient_quadric_cutoff` and `signed_indices`. Its inputs are the normalized quadratic height under base change, the multiplication isogeny, the pullback degree bound, the essential minimum bound from torsion translates and point heights, Zhang's curve inequality, the Chow and point height budgets, and arithmetic Bézout at the isolated quadric intersection. Each input concerns the specified translated elliptic image or the fixed surface point. The proof derives the numerical degree and weighted height estimates from the chosen direction. [Geometric inputs](WholeSquareTieEllipticPairEffectiveReview.md) · [Lean](../lean/WholeSquareTieEllipticPairDirection.lean) · [Pinned audit](../evidence/WholeSquareTieEllipticPairDirection.kernel.log)

The first two intervals of `indexBox 19100` supply the arm bounds required by `no_plane_of_arm_bound`. This connects the construction to the seven-period certificate for the Plane branch. [Plane sieve](../lean/WholeSquarePlaneFiniteSieve.lean)
