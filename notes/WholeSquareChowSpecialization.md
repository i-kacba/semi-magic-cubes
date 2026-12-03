# Spherical Chow height under a proper hyperplane section

Let \(C\subset\mathbb P^m_{\overline{\mathbb Q}}\) be an integral projective curve of degree \(d\), and let \(H_\lambda\) be a hyperplane given by a primitive integral row \(\lambda\). If \(C\not\subset H_\lambda\), then
\[
                 h_2(P)\le h_{\rm Ch}(C)+d\log\|\lambda\|_2
                 \qquad(P\in C\cap H_\lambda).                     \tag{1}
\]
Here \(h_{\rm Ch}\) is Philippon's normalized spherical Chow height, and \(h_2\) is the corresponding point height. For the physical cyclic-height cutoffs the Segre trace row has seven unit coefficients, giving \(\log\|\lambda\|_2=\frac12\log7\). The independent normalization check below gives the constants used in the existing cutoffs. [Cyclic height application](WholeSquareHeronCyclicHeight.md)

## Conventions and the correction term

Use the weights \(n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]\) of CVV (2)–(3), with the ordinary real or complex modulus at infinity. At each infinite place the spherical mean is over the **complex** unit sphere in \(\mathbb C^{m+1}\) with probability measure \(\sigma\), including at real embeddings. Write \(c_m=\frac12\sum_{j=1}^m1/j\). For a cycle \(X\) of dimension \(r\), degree \(d\), and Chow form \(F_X\), use
\[
 h_{\rm Ch}(X)=\sum_{v\nmid\infty} n_v\log\|F_X\|_{{\rm G},v}
  +\sum_{v\mid\infty} n_v\int\log|F_X|_v\,d\sigma^{\:r+1}
  +(r+1)d\,c_m.
\]
This convention is invariant under scaling the Chow form by the product formula. For a point the last term cancels the spherical mean of the first unit coordinate, giving exactly CVV's \(h_2\). At a finite place use the maximum of the coefficient absolute values. For a product of Chow forms this norm is multiplicative. Indeed, divide each form by a coefficient of maximal absolute value and reduce the normalized forms in the residue field. Each reduction is nonzero and so is their product. At infinity the spherical measure and absolute value contribute a logarithm per local weight, so one does not double the complex term again. [CVV §2.2, equations (2)–(4) and the definition before Theorem 2.2](https://arxiv.org/html/1605.04801#S2.SS2) · [Philippon I, §2](https://doi.org/10.1007/BF01446571) · [Philippon II, p. 1062, probability measure on the complex unit sphere](https://www.numdam.org/article/AIF_1994__44_4_1043_0.pdf)

For a nonzero complex linear form \(a\cdot U\), a unitary change makes its modulus \(\|a\|_2|U_0|\). For \(m\ge1\), the variable \(T=|U_0|^2\) has \(\Pr[T>t]=(1-t)^m\) for \(0<t<1\). This follows by generating \(U\) from a normalized vector of independent standard complex Gaussians. The squared moduli before normalization are independent exponential variables. Conditioning on the sum of the last \(m\) gives the displayed probability. Tonelli and the geometric sum then give
\[
 \mathbb E[-\log T]=\int_0^1\frac{1-(1-t)^m}{t}\,dt
        =\sum_{j=1}^m\frac1j .
\]
For \(m=0\) the coordinate has modulus one. Thus \(\int\log|a\cdot U|=\log\|a\|_2-c_m\). The formula uses the complex spherical mean even when all coefficients happen to be real.

## Specializing a row

Write the Chow form of \(C\) as \(F(U,V)\), of degree \(d\) in each block. Properness implies that \(G(V)=F(\lambda,V)\) is a nonzero Chow form of the point cycle \(C\cdot H_\lambda\), up to a nonzero scalar. This is the Chow specialization statement. It counts intersection multiplicities. Choose a number field containing the form and the coordinates of the points of the cycle. Changing either scalar representative has no global effect.

At finite places, view \(F\) as a polynomial in \(V\) with polynomial coefficients in \(U\). Each coefficient's evaluation at \(\lambda\) has absolute value at most its coefficient Gauss norm. Indeed all powers of the entries of \(\lambda\) have absolute value at most one, and the ultrametric inequality bounds the sum by its largest summand. It follows that \(\log\|G\|_{{\rm G},v}\le\log\|F\|_{{\rm G},v}\). If a row has sup norm \(R_v\), the homogeneous form of the same bound is multiplication of the Gauss norm by \(R_v^d\).

At infinity, for generic \(V\) the polynomial in \(U\) is a product of \(d\) linear forms, one for each point of the hyperplane slice at \(V\) with its multiplicity. A scalar factor can be included in any linear form. For any one of the forms \(a\cdot U\), Cauchy–Schwarz and the spherical mean give
\[
 \log|a\cdot\lambda|
 \le \int\log|a\cdot U|\,d\sigma(U)+\log\|\lambda\|_2+c_m.
\]
The row factorizations can be chosen independently for each \(V\). Only the two original log functions need be jointly measurable and integrable. The exceptional set \(G(V)=0\) has spherical measure zero, since \(G\) is a homogeneous nonzero polynomial. The logarithm of a nonzero polynomial is locally integrable in complex affine space. Homogeneity and polar coordinates on annuli transfer that fact to one or two spherical rows, so Fubini applies here. Averaging the factor inequality yields
\[
        \int\log|G(V)|\,d\sigma(V)
        \le \iint\log|F(U,V)|\,d\sigma(U)d\sigma(V)
           +d(\log\|\lambda\|_2+c_m).
\]
On adding \(dc_m\) for the specialized Chow form, the correction is exactly \(2dc_m+d\log\|\lambda\|_2\). The infinite weights sum to one. The local bounds therefore give \(h_{\rm Ch}(C\cdot H_\lambda)\le h_{\rm Ch}(C)+d\log\|\lambda\|_2\). The height of the point cycle is the sum of the nonnegative \(h_2\) heights with multiplicities, which gives (1). The specialized inequality uses the one-row linear factorization. [General arithmetic Bézout comparison, CVV Theorem 2.2](https://arxiv.org/html/1605.04801#S2.Thmthm2) · [Chow and intersection normalization, Bost–Gillet–Soulé, §§3, 5](https://doi.org/10.1090/S0894-0347-1994-1260106-X)

## Zhang's bound and the Lean scope

In the same height convention, CVV Theorem 2.3 gives \(h_{\rm Ch}(C)/d\le2\mu_{\rm ess}(C)\), with the essential minimum taken for \(h_2\). The torsion translate used for the physical packet has a dense torsion set with bounded \(h_2\), so this is the upper direction with the factor two. It is independent of the hyperplane specialization. The CVV text was checked directly, including its identification of the normalized Chow height of a point with \(h_2\). The AMS full text of Zhang's article was unavailable from the checked publisher endpoint. [CVV Theorem 2.3 and the definition of the essential minimum](https://arxiv.org/html/1605.04801#S2.Thmthm3) · [Zhang, Positive line bundles on arithmetic varieties](https://doi.org/10.1090/S0894-0347-1995-1254133-7)

Lean proves the following steps.

- The actual polynomial evaluation inequality for a nonarchimedean absolute value, including the scale factor \(R_v^d\) for a homogeneous row. The two-row coefficient Gauss and logarithmic specialization follow for a unit-bounded row and a nonzero specialized polynomial.
- The Euclidean linear form bound, integration of a product of linear forms by summing the logs, and the two-row mean inequality with factorizations chosen separately almost everywhere in the second row. The statements take the one-form spherical mean, the factorization and the specified integrability as inputs. Lean also evaluates the scalar beta-tail integral giving the harmonic sum.
- The exact weighted cancellation of the Chow correction and the Euclidean norm \(\sqrt7\) of the physical trace row.

The written inputs still needed to attach these lemmas to the actual curve are Chow specialization with multiplicities, Gauss multiplicativity for point-cycle additivity, the complex spherical probability law and the joint log-integrability of the Chow form. The arithmetic product formula and the place weights identify the assembled comparison with the normalized Chow heights. Zhang's theorem, the degree of the torsion translate, and the geometric noncontainment theorem remain external to this module. The audited estimate preserves the \(\log|d|\) and root-height cutoff constants. [Lean](../lean/WholeSquareChowSpecialization.lean) · [Pinned audit](../evidence/WholeSquareChowSpecialization.kernel.log)
