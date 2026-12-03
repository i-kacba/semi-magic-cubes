# Variable-order Hermite–Padé on the four remaining cubes

Write \(Z=g_{22}\), and use the normalized chamber with \(g_{00}^3/Z^3>1/64\) and pairwise cube separations \(>1/100\). The estimates below also hold with weak inequalities on its compact closure. For the four rational cube tests from the wide-branch chart, put
\[
 A=g_{20}^3-g_{00}^3,\quad B=g_{20}^3-g_{10}^3,\quad
 C=Z^3-g_{21}^3.
\]
The four radicands at the common argument \(1/Z^3\) have offsets \(-A,-B,-C,-(B+C)\). They belong respectively to \((0,2),(1,2),(2,1),(1,1)\). Their relations include \(Z^3-g_{01}^3=A+C\). Any three of the four containing \(A\) recover \(A,B,C\) by integer linear combinations. The remaining triple \(\{B,C,B+C\}\) recovers the lower-right \(2\times2\) rectangle with the maximum. All five targets, including the constant 1, use only three independent offsets. [The four original cube conditions and the chamber](WholeSquareWideEndpoint.md#the-arithmetic-condition-left-on-the-open-set)

## The exact scale and the ninth cube

Let \(G_{\rm col}\) be the gcd of the six roots in columns 1 and 2, using zero-based indices. The gcd of \(Z^3,A,B,C\) is \(G_{\rm col}^3\). Indeed, subtracting or adding their integer combinations gives the six cubes of that block, including \(Z^3\), and taking the gcd of cubes cubes the gcd of the roots prime by prime. The redundant offset \(B+C\) leaves the gcd unchanged. Thus the least joint denominator is \(D=q^3\) for the radicands and \(q=Z/G_{\rm col}\) for the target roots. The triple of rank two has the same formula with the gcd of its four roots. In any card based on a physical pivot \(U\), the same gcd argument gives \(q=U/G\) and \(D=q^3\) for the chosen roots and the pivot together. For all nine entries on a primitive grid the denominator is the full pivot cube. [Existing exact full-frame denominator](../lean/WholeSquareQuarticReadingDenominators.lean)

For the transposed block use \(G_{\rm row}\), the gcd of the roots in rows 1 and 2. A prime common to \(G_{\rm col},G_{\rm row}\) divides eight roots and, by the ninth cube,
\[
 g_{00}^3=g_{01}^3+g_{10}^3-g_{11}^3,
\]
it divides the ninth root too. On primitive grids the two contents are coprime. Both divide \(Z\), so
\[
 q_{\rm row}q_{\rm col}\ge Z,\qquad
 \max(D_{\rm row},D_{\rm col})\ge Z^{3/2}.
\]
A bounded denominator for just one block does not entail a bound for \(Z\). This estimate supplies one large-denominator block whenever \(Z\) is large, with no choice of a fixed profile.

## The multipoint construction at all orders

Use \(r\in\{4,5\}\) nodes, including the zero node for the pivot. After reduction write the distinct integer nodes as \(a_j\) and set \(t_j=1+a_j/D\). The Bennett–Rickert construction requires \(\max_j |a_j|<D\). Cards violating this condition are outside that construction. Every eligible card in the chamber has
\[
 1/64\le t_j\le 2,\qquad |a_i-a_j|\ge D/100\quad(i\ne j).
\]
In fact the physical cube differences are at least \(Z^3/100\), so dividing by the common cube content \(G^3\) gives at least \(D/100\) since \(U\le Z\). Permuting the nodes, reflecting either axis, and transposing preserve this separation. It holds for a rectangle, the six-root block targets, and larger selections from the nine physical cells.

Bennett (1996), §2, equations (2.1)–(2.4), gives a family of \(r\) forms \(I_{u,k}(1/D)=\sum_j P_{uj,k}(1/D)t_j^{1/3}\) for each integer \(k\ge1\), with \(P_{uj,k}\) rational polynomials of degree at most \(k\) and a nonzero evaluated determinant. This is the equal-weight multipoint system with the same exponent at distinct shifts. The functions with distinct exponents at one binomial argument in Bennett–Martin–O’Bryant (2021), Theorem 1, use different hypotheses. In particular that result does not give the needed denominator savings for equal exponents at distinct shifts. [Bennett 1996, pp. 1720–1723](https://personal.math.ubc.ca/~bennett/B-Binom.pdf) · [Bennett–Martin–O’Bryant 2021, §2](https://personal.math.ubc.ca/~bennett/BeMaOb-Integers-2021.pdf)

Write \(c_1\) for the lcm of the \(r\) star products \(\prod_{l\ne j}|a_l-a_j|\), and \(c_2\) for the lcm of the pairwise separations. Bennett's \(c_4=c_1c_2c_3\) includes a factor \(c_3\ge1\) from the binomial exponent. Thus \(c_4\ge(D/100)^r\). Lemma 4.2 gives an explicit common multiplier that clears all \(r^2\) evaluated coefficients,
\[
 T_k=\frac{(D c_4)^k c_2 k}{P_k},
\]
where \(P_k\) is the product of the selected primes in (4.3). This uses the degree cost \(D^k\) as well as the star and pairwise denominators. For exponent \(1/3\), every selected prime is at most \(3k\) since \(\{(k-1)/p\}>1/3\) is required. Each occurs in at most one residue class for the selection. The primorial bound \(4^{3k}\) gives \(P_k\le64^k\) at every order, even when \(k\) changes with the profile. [Bennett 1996, pp. 1724, 1727–1728, (4.3) and Lemma 4.2](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

The §3 contour deformation, with \(F(w)=\prod_j(w+t_j)\), gives
\[
 |I_{u,k}(1/D)|=\frac{\sin(\pi/3)}{\pi D^{rk}}
 \int_0^\infty \left(\frac{w}{F(w)}\right)^k
 \frac{w^{1/3}}{w+t_u}\,dw >0.
\]
For \(1\le w\le2\), use \(w\ge1,\ w+t_j\le4\) and \(\sin(\pi/3)/\pi>1/5\). For \(0\le w\le1\), use \(w/F(w)\le64^{r-1}\), obtained by using \(w/(w+t_j)\le1\) for one factor and \((w+t_l)^{-1}\le64\) for the others. Also \(w^{1/3}/(w+t_u)\le64\). For \(w\ge1\), the integrand is at most \(w^{-(r-1)k-2/3}\) and its integral is at most \(3/2\). The resulting uniform, two-sided remainder bounds are
\[
 \frac{1}{20(4D)^{rk}} \le |I_{u,k}(1/D)|
 \le \frac{66\,64^{(r-1)k}}{D^{rk}}. \tag{1}
\]
This derivation uses the integral as written in Bennett, after the displayed contour decomposition and before equation (3.3). [Bennett 1996, pp. 1722–1723](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

For \(D\ge64\cdot400^r\) and \(q\ge1\), the lower bound in (1) gives \(qT_k |I_{u,k}|\ge1\) for every \(k\ge1\) and every row. Indeed \(D c_4\ge64(4D)^r\) and \(q c_2 k\ge20\). This blocks the small-integer argument with this multiplier even if the order grows arbitrarily with \(Z\). It does not lower-bound the smallest multiplier that can actually be used.

The asymptotic gate in Theorem 1.1 fails on the same large-denominator range up to a constant depending on \(r\). Its branch-cut saddle is \(z_0=-D(1+w_0)\), where \(1=\sum_j w_0/(w_0+t_j)\), hence \(w_0\le2\). Thus \(c_5=|A'(z_0)|\le r(4D)^{r-1}\), where \(A(z)=\prod_j(z-a_j)\) in Bennett's notation. The necessary direction \(c_4<c_5 c_8\) implies \(D<r4^{r-1}100^r c_8\), with \(c_8\) depending only on \(r\) and the exponent. Bennett's simultaneous approximation bound therefore gives no covering of the compact chamber at large reduced denominator. [Bennett 1996, §1 and Lemmas 3.2 and 4.2](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

A lower bound for **any** shared multiplier \(L_k>0\) of this evaluated matrix follows from its exact determinant. Put \(E=\prod_j\prod_{l\ne j}|a_l-a_j|\) and \(J_k=\prod_{v=-1}^{r-2}|\binom{1/3-vk}{k}|\). The determinant has magnitude \(J_k/(E^kD^{rk})\), so the nonzero integer determinant after clearing gives \(L_k^rJ_k\ge E^kD^{rk}\). Separation gives \(E\ge(D/100)^{r(r-1)}\). Each factor of \(J_k\) is at most \(\binom{(r+1)k-1}{k}\le 2^{(r+1)k}\), by bounding the absolute descending numerator factors by the ascending factors \(rk,rk+1,\ldots,rk+k-1\). Consequently
\[
 L_k \ge \left(\frac{D^r}{100^{r-1}2^{r+1}}\right)^k.
\]
This forces the height power \(D^{rk}\), up to a constant to the power \(k\), for simultaneous clearing of all rows. It leaves open a gain in the exponential constant or stronger cancellation on an individual row. [Bennett 1996, p. 1721, determinant following (2.4)](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

If Theorem 1.1's gate held for a physical card, it would exclude its full rational lift. Its lower bound allows arbitrary integer numerators and denominators, so a rational vector could be represented at a multiple of \(q\) above the effective threshold \(q_0\) and would have error zero. The obstruction in the compact chamber is the gate itself, regardless of the size of \(q_0\). [Bennett 1996, Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Binom.pdf)

## The additional arithmetic needed for a height bound

On a full grid fix a row \(u\) of the approximants. Write \(t_j^{1/3}=x_j/q\) with \(x_j\in\mathbb Z\), and put \(n_j=T_k P_{uj,k}(1/D)\in\mathbb Z\). The exact nonzero integer is \(N_{u,k}=\sum_j n_jx_j=qT_k I_{u,k}\). Let \(\Gamma_{u,k}\) be any positive integer proved to divide this integer, for instance the gcd of the \(n_j\) or an extra divisor using the physical grid. To obtain a contradiction after division one needs
\[
 \Gamma_{u,k} > q T_k |I_{u,k}|.
\]
A certificate using the upper estimate in (1) is
\[
 \Gamma_{u,k} D^{rk}>66\,q T_k\,64^{(r-1)k}. \tag{2}
\]
The exact obstruction and its uniform sufficient version are kept separate. Even the lower estimate in (1) has size at least
\[
 \frac{q c_2 k}{20}
 \left(\frac{D}{64\cdot400^r}\right)^k
\]
after multiplication by \(T_k\). Any proposed cancellation must save at least this much to make the nonzero integer too small on this compact set. The cancellation in \(P_k\) is already included. The ninth equation certifies coprimality of the opposite block contents and supplies the large block. A height proof via (2) still needs an additional global divisibility or a different integral normalization, uniformly available on at least one such large block above a certified threshold \(D_0\). Then \(Z\le D_0^{2/3}\) on this chamber by the block scale estimate. For approximation using the full frame the analogous cutoff is \(Z\le D_0^{1/3}\).

Lean checks the offset and common-content identities, the ninth-cube coprimality and height comparison, separation under clearing, the saddle and star-product bounds, the primorial budget, the obstruction at all orders, the lower bound on a shared multiplier from the determinant, and the exact nonzero-integer evaluation and cutoff. It also checks (1) given the contour formula and integrability, using \(w^{-2}\) as a tail majorant for \(r\ge3\). The contour, coefficient and determinant formulas are external. The numerical binomial specialization of the determinant bound follows from the written estimate above. [Arithmetic Lean](../lean/WholeSquareHermitePade.lean) · [Integral Lean](../lean/WholeSquareHermitePadeIntegral.lean) · [Pinned audit](../evidence/WholeSquareHermitePade.kernel.log)
