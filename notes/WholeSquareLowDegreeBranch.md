# Split cube projection and its first two endpoint tests

Let \(C\) normalize a geometrically integral genus-zero curve in the projective space of the nine cube roots. Assume its image contains a real point represented by nine positive distinct coordinates. Let \(B\) normalize the cube-value image, \(d=\deg\mathcal O_C(1)\), and \(e=\deg(C\to B)\). The previous Kummer and Riemann–Hurwitz argument gives \(e=1\) or \(3\), with exactly two branch points in the second case. For \(d=4,5\) the result below forces \(e=1\), so the cube-value image has degree \(12,15\), respectively. [Projection degree](WholeSquareFunctionWronskian.md)

## The branch points are rational over the base field

This part applies in every degree over a characteristic-zero field \(k\) of definition of the root curve. Suppose \(e=3\), work over \(\bar k\), and choose a generator \(g\) of the deck group. In the function field of \(C\), the nonzero root ratios \(f_{ij}/f_{00}\) are eigenfunctions of \(g\) with eigenvalues in \(\mu_3\). They generate the field, so for every \(\sigma\in\operatorname{Gal}(\bar k/k)\),
\[
  \sigma g\sigma^{-1}=g^{\chi(\sigma)},
\]
where \(\sigma(\zeta)=\zeta^{\chi(\sigma)}\) on \(\mu_3\). On the parameter line a generator of order three fixes two points \(P,Q\), with distinct tangent multipliers \(\lambda,\lambda^{-1}\) in \(\mu_3\setminus\{1\}\). If \(\lambda_P\) is the multiplier at \(P\), then the multiplier of \(g^{\chi(\sigma)}\) at \(\sigma P\) is both \(\sigma(\lambda_P)=\lambda_P^{\chi(\sigma)}\) and \(\lambda_{\sigma P}^{\chi(\sigma)}\). Exponentiation by \(\chi(\sigma)\) permutes \(\mu_3\). The multiplier therefore distinguishes \(P\) from \(Q\) under Galois, and both are \(k\)-rational. Their images in \(B\) are also distinct \(k\)-points. In coordinates placing the respective pairs at \(0,\infty\), the divisor of the pullback of a coordinate on \(B\) is \(3P-3Q\). After rescaling, the map is \(x\mapsto x^3\) over \(k\).

Write the root forms in homogeneous coordinates \(s,t\) with \(x=s/t\). Comparing the base-point-free tuples obtained by acting on their argument and on their values gives a common nonzero scalar. Each form thus lies in a single exponent class modulo three. In the chart \(t=1\), every root is \(x^k L(x^3)\) with \(k\in\{0,1,2\}\) and \(L\) over the ground field. At least two classes occur because the action on the root ratios is nontrivial. [Deck action](WholeSquareFunctionWronskian.md)

For \(d\le5\) a positive distinct point has a real preimage under this hypothesis, even if the image point is singular. All the classes have dimension at most two. If the root forms in each class spanned at most one dimension, their image would lie in a real projective plane, excluded by the real plane theorem. In some class there are therefore two independent forms. Their ratio at a preimage of the positive point is real. It is an invertible real fractional linear function of \(x^3\), so \(x^3\) is real. The preimage is away from \(0,\infty\), because at least one of the classes vanishes at each endpoint. The ratio of any two forms from different classes then gives \(x\) or \(x^2\) real, since the nonzero factors \(L(x^3)\) are real. Together with \(x^3\in\mathbb R\) this gives \(x\in\mathbb R\). The sign of a parameter coordinate can be chosen to make \(x>0\) there, so the two affine charts give the same positive projective chamber. [Real plane theorem](../lean/PlaneEquation.lean)

## Endpoint supports in degrees four and five

Put \(S=s^3\) and \(T=t^3\). With \(L=aS+bT\), the types of root form are
\[
\begin{array}{c|ccc}
d & \text{type at }t=0 & \text{type at }s=0 & \text{third type}\\ \hline
4 & sL & tL & c s^2t^2\\
5 & s^2 L & t^2 L & stL.
\end{array}
\]
Each endpoint has a nonempty support by base-point-freeness. The supports are disjoint because they come from different classes. Each support is rectangle-free because all its root forms belong to a two-dimensional space and a positive distinct grid has no rectangle of that rank. Cubing the endpoint coordinates preserves their support and gives an additive array. [Rectangle rank and nonproportionality](../lean/TwistedCubicGeometry.lean)

Two such disjoint nonempty rectangle-free supports must be two parallel full rows or two parallel full columns. In an additive array the three-zero-corners condition holds in every rectangle. In particular the zero graph is a union of complete bipartite components on disjoint row and column sets. A nonempty support of size at most four is a full row, a full column, or the four arms through a cell with the center omitted. Lean checks this classification over the 512 masks. Disjointness guarantees that one of the supports has size at most four.

If that support is a full row, the other array vanishes on the row, so each of its rows is constant by additivity. Nonemptiness and rectangle-freeness force exactly one other full row. Transposition handles a full column. If the first support is the four arms, the other array vanishes on all four arms. The center and each complementary corner then have opposite values, by the rectangle identity. If the center vanishes, the entire array vanishes. Otherwise the four complementary corners are nonzero, giving a rectangle. [Endpoint support theorem](../lean/WholeSquareLowDegreeBranch.lean)

We transpose if needed and write \(A,B,D\) for the rows supported at \(t=0\), supported at \(s=0\), and absent at both endpoints, respectively. All coordinates of \(A\) belong to the first type and all coordinates of \(B\) to the second. At the endpoint \(t=0\), the cubes in \(A\) are all equal by the rectangle identities with row \(D\). The leading coefficients of the \(L\)'s in \(A\) are thus equal by injectivity of the real cube.

## The common horizontal gaps

For degree four, each coordinate in \(D\) is a scalar multiple of \(st^3\), \(s^3t\), or \(s^2t^2\), since it must vanish at both endpoints. Pairwise nonproportionality forces one of each. Compare the columns \(j,l\) containing \(s^3t\) and \(s^2t^2\) in \(D\). In the \(t=1\) chart both forms are divisible by \(x^2\), so their cube difference is divisible by \(x^6\). In \(A\) the same difference is
\[
x^3\big((a x^3+b_j)^3-(a x^3+b_l)^3\big).
\]
Divide by \(x^3\) and evaluate at \(0\). Then \(b_j=b_l\) by real cube injectivity. The two forms in \(A\) are equal, contrary to distinctness at the positive parameter.

For degree five, each coordinate in \(D\) is a scalar multiple of \(s^2t^3\) or \(s^3t^2\), or has the form \(st(aS+bT)\). Each monomial occurs at most once, so some coordinate has the last form. In the \(t=1\) chart all roots in \(A\) are divisible by \(x^2\), hence every cube difference in \(D\) is divisible by \(x^6\). Divide the \(D\) roots by \(x\), cancel \(x^3\) in the difference, and evaluate at \(x=0\). The constants of these quotients are equal by real cube injectivity. The \(s=1\) chart with row \(B\) gives the same conclusion for the other endpoint. Both constants are zero for monomial types. For a nonzero \(st(aS+bT)\) the pair is \((b,a)\ne(0,0)\), so all three coordinates belong to that type. Equality of both constants makes the three forms equal. [Quartic and quintic contact proofs](../lean/WholeSquareLowDegreeBranch.lean)

## Scope

Combining the endpoint tests with the lower degrees, a nontrivial cube projection on a genus-zero root curve meeting the positive distinct chamber requires \(d\ge6\). The split projection holds in every degree. The endpoint support argument depends on the small dimensions of the residue spaces and, in degree five, the two endpoint coefficients determine the entire middle form. In higher degrees an endpoint class can contain a rectangle and an intermediate coefficient can survive both endpoint tests. For example, with parallel supports in degree \(3q+2\), the two contacts still force equality of the endpoint coefficients \(a_{0},a_q\) in the middle forms \(st\sum_{\nu=0}^q a_\nu S^\nu T^{q-\nu}\). For \(q\ge2\) the coefficients \(a_1,\ldots,a_{q-1}\) remain.

Quartics and quintics with birational cube projection remain open. There the projection gives no deck fixed points, and the rank-four and rank-five Wronskians still give zero guaranteed weight at an isolated simple root. An all-degree exclusion would need further constraints on the combined supports or on other divisors of the restricted system. A point outside the excluded families supplies no degree parameter for this argument, so the existence and height of individual positive rational grids are still open. [Wronskian bound](WholeSquareFunctionWronskian.md)

Lean proves the multiplier distinction, the support calculation including the application to polynomial endpoints, and the two polynomial contact obstructions. Riemann–Hurwitz, Galois descent, projective coordinates, and extraction of the chart hypotheses are the written geometric arguments. The transcript records the pins, source SHA-256, and `#print axioms` output. [Lean](../lean/WholeSquareLowDegreeBranch.lean) · [Kernel](../evidence/WholeSquareLowDegreeBranch.kernel.log)
