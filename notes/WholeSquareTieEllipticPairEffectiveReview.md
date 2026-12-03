# Independent audit of the effective elliptic index bound

The \(42\,000\,000\) bound covers both signed arm indices in every full primitive grid satisfying \(\mathrm{Plane}\). An intersection with the ambient quadric gives the stronger bound
\[
  \max(|n|,|m|,|\ell|)\le19\,100
\]
for each strict class-3 triple on the same three fixed surfaces. There is no marked-rank hypothesis. The four cases of `plane_third_mark` place \(p=q_{21}\) and \(q=q_{01}\) in the first two positions, with their order exchanged in the fourth case. The orbit theorem applies to each of the three positions. Thus either ordering yields the same bound on the two arms. Outside \(\mathrm{Plane}\), the bound holds whenever such a triple occurs. Applying it to every grid would require a replacement for the third-mark implication. [Grid cases](../lean/WholeSquareTieEllipticPair.lean) · [Orbit transfer](../lean/WholeSquareTieEllipticPairEffective.lean)

## Projective geometry and component heights

Let \(D_e\) and \(D_\times\) be the quadrics in \(\mathbb P^{26}\) obtained by padding the cleared reciprocal equations. Use \(L_i=3Z_i,\ D_i=6Z_i-Y_i,\ f_i=L_i/D_i\) in the three plane cubic embeddings. The sum forms have multidegree \((1,1,1)\) and the product form has \((1,2,1)\). Padding by \(Z_1Z_2Z_3\) and \(Z_1Z_3\) gives \((2,2,2)\). Each monomial can be split into two Segre monomials. The \(\ell^1\) sizes of the resulting quadratic coefficient vectors are at most \(3(3\cdot7^2)+7^3=784\) and \(2(3\cdot7)^2+3(3+7)7^2=2352\), respectively. Both forms restrict nontrivially to \(E^3\), since \(f\) is nonconstant and the three coordinates can vary independently.

For the factor hyperplane classes \(H_i\) on \(E^3\), \(H_i^2=0\) and \(H_1H_2H_3=27\). Hence \(\deg E^3=162\) in the Segre embedding. For a form of multidegree \((a,b,c)\), the degree of the entire zero divisor on \(E^3\) is \(54(a+b+c)\). Every geometric component \(W\) through a strict point has dimension two and degree at most \(162\) for the sums or \(216\) for the product. It is also a component of the intersection with the padded quadric, since all the padding factors are nonzero there.

Use the spherical Chow height \(h\) and its point version \(h_2\), with natural logarithms and absolute place weights. For a primitive integral form defining the quadric cycle, its Chow form is the quadratic polynomial in signed maximal minors of the 26 hyperplane rows. Each minor is at most 1 in modulus on unit rows. The finite-place contribution is at most zero. The spherical correction is \(26\sum_{j=1}^{26}1/j\), so the total height is at most \(\log2352+676<700\). This estimate applies to the whole effective cycle, with multiplicities. Additivity and nonnegativity also bound each component by 700. For an intersection point one can apply arithmetic Bézout to the component of the quadric containing it, using degree at most two.

Torsion points are Zariski dense in \(E^3\) and have \(h_2\le30\) by the comparison below. Zhang's inequalities therefore give \(h(E^3)\le4\cdot162\cdot30\). They also imply nonnegativity of the normalized Chow heights used here since \(h_2\ge0\). The arithmetic Bézout error in \(\mathbb P^{26}\) is at most \((27/2)\log2<14\). Thus each strict \(W\) has height at most \(162\cdot700+2(4\cdot162\cdot30)+14\cdot162\cdot2=156\,816\). This verifies the component bounds used for \(42\,000\,000\). [Author's calculation](WholeSquareTieEllipticPairEffective.md) · [Bost–Gillet–Soulé, §3.1 and §5.5.1](https://doi.org/10.1090/S0894-0347-1994-1260106-X) · [Philippon I](https://doi.org/10.1007/BF01446571) · [CVV, §2](https://arxiv.org/abs/1605.04801)

I checked the arithmetic Bézout and essential-minimum statements in CVV §2.2. The Bost–Gillet–Soulé and Zhang full texts were unavailable from the checked publisher and archive endpoints. Philippon II points back to §2 of Part I for the complex spherical normalization. The correct Part I DOI is above. An earlier EuDML pointer led to a paper on the Navier–Stokes equations. [CVV Theorems 2.2 and 2.3](https://arxiv.org/abs/1605.04801) · [Philippon II](https://www.numdam.org/item/AIF_1994__44_4_1043_0/) · [Earlier EuDML pointer](https://eudml.org/doc/165116)

## Half-abscissa normalization

Write \(h_x\) for the ordinary absolute logarithmic height of the abscissa in \(\mathbb P^1\), using \([1:0]\) at the origin. Write \(\widehat h=\frac12\lim_{k\to\infty}4^{-k}h_x([2^k]P)\) on \(E\), and sum this height on \(E^3\). On rational points this is exactly \(\log 2\) times the repository's canonical height. The finite abscissa used in the repository at the origin also has height zero. The exact height \(H(X([4]B))=497145\) and the checked base-2 comparison give \(\widehat h(B)\ge (97/192)\log 2>1/4\). [Base-height proof](../lean/WholeSquareTieEllipticPair.lean)

The \(h_2\) comparisons in CVV (8)–(11) use \(3\widehat h\) in this convention, as required by a plane cubic embedding. The printed (5) compares the symbol \(\widehat h\) directly with \(h_x\) up to an additive error. That comparison requires the full abscissa height \(2\widehat h\) in the convention of this note. Using both printed coefficients with a single convention would give incompatible leading terms. The following independent comparison avoids that ambiguity and also works over all finite extensions used for the torsion-density argument. [CVV, §2.2](https://arxiv.org/abs/1605.04801)

The abscissa doubling forms are \(F=X^4-72XZ^3\) and \(G=4ZX^3+36Z^4\). At each place normalize their common scale by \(\max(|X|,|Z|)^4\). The upper bound for the resulting max norm is 73 at archimedean places and 1 at finite places.

- At an archimedean place with \(|x|\le1\), the affine form of \(G\) has modulus at least 32. For \(|x|\ge1\), write \(t=1/x\). The normalized forms up to a common unit scalar are \(1-72t^3\) and \(4t(1+9t^3)\). If the first has modulus less than \(1/2\), then \(|t|>1/6\) and \(|1+9t^3|>13/16\). The second has modulus greater than \(1/2\).
- At a finite place with \(|x|>1\), \(F\) has normalized modulus 1. In the affine unit disc at \(p\ne 2,3\) the reduced forms have no common zero. A common zero with \(x=0\) would give \(36=0\). A nonzero common zero would give \(72=x^3=-9\) and hence \(81=0\).
- At \(p=2\), a unit \(x\) gives \(|F|=1\) and \(|x|<1\) gives \(|G|=2^{-2}\). At \(p=3\), a unit \(x\) gives \(|F|=1\). If \(|x^3+9|_3\ge3^{-4}\), use \(G\). Otherwise \(|x|_3=3^{-2/3}\), and \(|x^3-72|_3=3^{-4}\) since \(x^3-72=(x^3+9)-81\). This gives \(|F|_3=3^{-14/3}\), which is a lower bound for the max norm in both cases. The calculation allows fractional valuations.

The origin has normalized max norm 1 at all places. The sum of the place bounds and the doubling limit give
\[
\begin{aligned}
  -\log8-\tfrac{14}3\log3
   &\le h_x([2]P)-4h_x(P)\le\log73,\\
  h_x(P)-\tfrac13\bigl(\log8+\tfrac{14}3\log3\bigr)
   &\le 2\widehat h(P)\le h_x(P)+\tfrac13\log73.
\end{aligned}
\]
For \(M=\max(1,|x|)\), the nonarchimedean max norm of \((x,y,1)\) is exactly \(M^{3/2}\). The archimedean squared Euclidean norm lies between \(M^3/9\) and \(12M^3\) by \(y^2=x^3+9\). The point height in the Segre embedding is the sum of the three \(h_2\) heights because the corresponding norms multiply. These bounds give \(3\widehat h-15\le h_2\le3\widehat h+30\) on \(E^3\). This comparison, together with the Chow normalization, supplies the inequalities used in both cutoffs.

## Bézout with the quadric

Choose the integer elliptic direction \(v\) by the two-coordinate pigeonhole approximation of the original proof. Let \(L\) be its elliptic image, \(d=\deg L\), \(H=\widehat h(P)\), and let \(R=\widehat h(P_\perp)\) for the point obtained by subtracting the orthogonal projection. Pullback of the Segre line bundle along \(v\) has degree \(3\sum_i v_i^2\), so \(d\le9Q^4\), including imprimitive \(v\). The residual estimate is \(dR\le18H/Q^2\). Translation preserves \(d\), and the dense torsion translates of \(P_\perp\) yield \(h(L+P)\le6dR+60d\) using Zhang and the upper point comparison.

At a strict point, all \(Z_i\) and \(D_i\) are nonzero. If \(L+P\) were contained in the padded quadric, the original rational equation would hold on a nonempty open subset of that curve, hence as a rational identity. The rational pole exclusion applies because \(v\) is integral and the fixed coordinates have strict readings. Thus \(P\) is isolated already in the intersection of \(L+P\) and the quadric. Arithmetic Bézout on this single hypersurface intersection gives
\[
  3H-15\le h_2(P)
     \le 2h(L+P)+700d+28d
     \le 216H/Q^2+9Q^4(700+120+28).
\]
Taking \(Q=10\) gives \(H\le19\,100^2/4\). Since \(H=(n^2+m^2+\ell^2)\widehat h(B)\), all three signed indices are bounded as claimed. This application uses only the integer-direction pole proof and the elementary approximation. The stronger pole claim over \(\overline{\mathbb Q}\) and the anchored torsion-anomalous application are independent of this cutoff. [Rational pole exclusion](WholeSquareTieEllipticPair.md) · [Approximation and projection](WholeSquareTieEllipticPairEffective.md)

For \(\mathrm{Plane}\), the bound gives a finite exact search for the arm ratios and the resulting profiles. To bound the whole grid height, one must bound the rational parameter on the resulting axial fibre, or eliminate every surviving profile. Its four cube conditions can constrain the parameter without supplying an explicit height bound. Outside \(\mathrm{Plane}\) the global third-mark replacement is also missing. [Axial fibre](WholeSquareFibreArithmetic.md)

Lean checks the natural-log limit and the lower bound for \(B\), the archimedean inequalities, the cubed lower bound at 3 over any field with the stated absolute value, the passage from one-step height comparisons to the limit, and the final height and index arithmetic from the displayed geometric estimates. The projective cycle and arithmetic Bézout arguments, Zhang's theorem, and the remaining local norm estimates and the assembly of heights over number fields are written inputs. [Lean](../lean/WholeSquareTieEllipticPairEffectiveReview.lean) · [Pinned audit](../evidence/WholeSquareTieEllipticPairEffectiveReview.kernel.log)
