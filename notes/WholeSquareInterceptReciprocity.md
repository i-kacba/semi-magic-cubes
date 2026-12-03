# Cubic reciprocity between phase norms and the Phi-36 form

Use the primitive positive integer product triple \(A,B,C\) from a pair of rows or columns of the full nine-root grid. Write
\[
 \beta_A=\frac{(A^3-B^3)(A^3-C^3)}{A^6},\qquad
 \mu_A=\frac{(A^3-B^3)(A^3-C^3)}{(BC)^3},\qquad
 r_A=\frac{A^2}{BC}.
\]
Then \(\mu_A=r_A^3\beta_A\). For \(q=a/b\) in lowest terms let \(F(q)=a^{12}-a^6b^6+b^{12}\), and write \(f(q)=q^{12}-q^6+1\). Every prime of \(F(q)\) is \(1\bmod36\). The three products and the cube quotient are available on every full grid, in either direction and including ties. [Product triples and reduction](WholeSquareInterceptArithmetic.md) · [Cyclotomic class transfer](WholeSquareCyclotomicRectangleProduct.md)

## What survives at a prime of the phase content

Let \(d=\gcd(A,B)\), \(g=\gcd(A,C)\), and let \(U,V\) be the quadratic norms of the pairs \((A/d,B/d)\), \((A/g,C/g)\), respectively. Put \(H_A=\gcd(A^4,UV)\). Suppose \(p>3\) divides \(H_A\). Since the product triple is primitive, at least one of \(B,C\) is a unit. Interchange them if necessary to make \(C\) the unit. Then \(V\) is a unit, so \(U\) is the factor divisible by \(p\). The normalized pair for \(U\) consists of units with ratio a nontrivial cube root of unity modulo \(p\). In particular their difference is a unit. Therefore \(v_p(A)=v_p(B)=e>0\). Put \(h=v_p(U)>0\). The orders are exactly
\[
 v_p(A^3-B^3)=3e+h,\quad
 v_p(\beta_A)=h-3e,\quad
 v_p(\mu_A)=h,\quad
 v_p(H_A)=\min(4e,h).
\]
If \(\beta_A\) is a unit then \(h=3e\), so the entire \(H_A\)-depth is already a multiple of three. Consequently the nonzero cube digits of \(H_A\) and the entire support of \(F(\beta_A)\) are disjoint. The entire integers \(H_A\) and \(F(\mu_A)\) are coprime. The prime 3 is absent from both cyclotomic forms. These are restrictions on the actual reduced parameters, as a nonunit parameter gives the homogeneous residue \(a^{12}\) or \(b^{12}\), always a nonzero cube. [Phase factorization and valuation identities](../lean/WholeSquareInterceptReciprocity.lean)

There is a power bound when \(p\) divides both \(H_A\) and \(F(\beta_A)\). In that case the partner reading \(\beta_B\) is a unit too. With \(x=A^3,y=B^3,z=C^3\),
\[
 \beta_A+\beta_B=\frac{(x-y)^2((x+y)z-xy)}{x^2y^2}.
\]
Here \(v_p(x-y)=6e\) and \(v_p((x+y)z-xy)=3e\), since \(p\ne2\) and \(v_p(x)=v_p(y)=3e\). Hence \(v_p(\beta_A+\beta_B)=3e\). Thus \(\beta_B\equiv-\beta_A\). The even polynomial \(f\) has simple roots in this residue characteristic. Its divided difference at the opposite residues is \(6\beta_A^5(2\beta_A^6-1)\), a unit. This gives
\[
 v_p\!\bigl(f(\beta_A)-f(\beta_B)\bigr)=3e .
\]
The two form orders agree after clipping at \(3e\). In particular, if both exceed zero, their minimum is at most \(3e\). The third reading \(\beta_C\) reduces to \(1\), where \(f(1)=1\). In integer terms,
\[
 \gcd(H_A,F(\beta_A))=\gcd(H_A,F(\beta_A),F(\beta_B)F(\beta_C))
 \quad\text{and}\quad
 \gcd(H_A,F(\beta_A))\mid(dg)^3 .
\]
This upper divisibility bound applies to each grid and each pivot. It still depends on the shared contents of the product coordinates.

## Comparing the two oriented forms

At a common prime of \(F(\beta_A)\) and \(F(\mu_A)\), all three products \(A,B,C\) are units. In fact equality of the two zero orders gives \(2v_p(A)=v_p(B)+v_p(C)\). In a primitive triple, if \(v_p(A)>0\), one of \(B,C\) has to be a unit and the other has order \(2v_p(A)\). The two numerator orders then sum to \(3v_p(A)\), contradicting that \(\beta_A\) is a unit.

Let \(p^j\) divide both forms. The identity \(t^{18}+1=(t^6+1)f(t)\) gives \(\beta_A^{18}\equiv\mu_A^{18}\equiv-1\bmod p^j\). Using the global cube quotient gives \(r_A^{54}\equiv1\bmod p^j\). Consequently
\[
 \gcd(F(\beta_A),F(\mu_A))\mid\left| A^{108}-(BC)^{54}\right|.
\]
Choosing either extreme product makes the right side nonzero. On the primes \(p\not\equiv1\bmod108\) the bound improves to divisibility by \(\left|A^{36}-(BC)^{18}\right|\): the residual order of \(r_A\) divides \(\gcd(54,p-1)=18\), and \((r_A^{18})^2+r_A^{18}+1\) is a unit. Thus at such a shared prime the sixth powers of the two readings coincide modulo \(p\). They select the same Eisenstein factor in the norm below. Opposite choices require \(p\equiv1\bmod108\). This is where the simultaneous global cube quotient enters. The bounds depend on the product ratios, including for the extreme choice.

## Global cubic reciprocity and a finite-rank test

In \(K=\mathbb Q(\omega)\), with \(\omega^2+\omega+1=0\), write \(\alpha=a^6+\omega b^6\). Then \(F(q)=\alpha\bar\alpha\) and \(\alpha,\bar\alpha\) are coprime principal ideals. A common prime would divide \((\omega-\bar\omega)b^6\), and then either lie over 3 or divide both \(a,b\). Both cases are excluded. Each rational prime \(\ell\mid F(q)\) therefore has exactly one oriented prime \(\mathfrak q\mid\alpha\), with \(v_{\mathfrak q}(\alpha)=v_\ell(F(q))\).

Take a split prime \(p>3\) of the cube-free part of \(H_A\) for \(q=\beta_A\), or any split prime \(p>3\) of \(H_A\) for \(q=\mu_A\). Orient its prime \(\pi\) by the normalized linear factor \(u-\omega v\) of the quadratic norm, and take a primary generator. The residue \(F(q)\bmod\pi\) is a nonzero cube by the order calculation. Also \(F(q)\equiv1\bmod3\), so it is primary. Cubic reciprocity gives \((\pi/F(q))_3=(F(q)/\pi)_3=1\). Pairing the two primes above each \(\ell\), and using conjugation of the cubic symbol, rewrites this as the global row
\[
 \prod_{\mathfrak q\mid\alpha}
       \left(\frac{\pi/\bar\pi}{\mathfrak q}\right)_3^{v_{\mathfrak q}(\alpha)}=1 .
\]
Thus the row does more than record \(p\equiv1\bmod3\), and applies separately for every indicated \(p\). It is one relation across the entire factorization of \(F(q)\). It need not make each individual symbol trivial. For a finite fixed set of rows, primes splitting in the compositum of their Kummer extensions make all the symbols trivial, and Chebotarev gives arbitrarily large such primes. This is a statement about the reciprocity conditions on primes, without a realization claim for the integer form or for a grid. [Cubic reciprocity, Ireland and Rosen, ch. 9](https://doi.org/10.1007/978-1-4757-2103-4)

The rows give a computable sufficient test on each full grid. Fix a finite rational prime set \(S\) once for the family. For a chosen reading \(q\), use the columns \(\ell\mid F(q)\), oriented by \(\alpha\), and take the cubic-symbol exponents in \(\mathbb F_3\) for the rows just proved. Phase norms from other row or column profiles can supply more rows when \(F(q)\) is a nonzero cube modulo their split primes. The foregoing reciprocal order test supplies many such rows without modular exponentiation at the corresponding places. Each symbol in a row is evaluated by exponentiation modulo \(\mathfrak q\). The vector of \(F(q)\)-exponents modulo three is in the kernel.

Let \(W_S\) be the span of the columns from the fixed set \(S\). If the remaining columns are linearly independent modulo \(W_S\), their coefficients in the exponent vector vanish. This can be checked by one rank comparison, namely \(\operatorname{rank} M=\operatorname{rank} M_S+\#\{\ell\mid F(q):\ell\notin S\}\). If one allowed reading on each full grid passes it for the same \(S\), the class menu is finite on those readings and the existing norm-sextic transfer gives finiteness. The test allows the choice of direction and orientation to vary. It gives no unconditional rank estimate for these moving matrices. [Quotient linear independence in Lean](../lean/WholeSquareInterceptReciprocity.lean) · [Existing finite-menu transfer](WholeSquareCyclotomicRectangleProduct.md)

For the two opposed readings of one triple, the split primes of the cube-free part of \(H_A\) give common rows. Use the union of the two column sets. At a shared prime, keep one column and change the sign of the second reading's digit if it selects the conjugate orientation. The sign can differ only at primes \(1\bmod108\). Both outside-\(S\) digit vectors lie in the same quotient kernel. A one-dimensional kernel already suffices to select a reading if one vector has a nonzero entry at an outside prime where the other entry vanishes. Two nonzero vectors in such a kernel would be proportional and have the same support. This form of the test asks for control of one of the two readings. The shared-form gcd bound identifies the only primes that can obstruct disjoint supports. At present neither the required kernel bound nor the private-entry alternative has been established uniformly.

## Which estimates in the literature apply

**Power-free values.** Xiao's global determinant method and Stewart–Xiao's representation theorem give density or counting results in unrestricted boxes of binary inputs. Stewart–Xiao take the largest irreducible factor degree \(r\) and require \(k>7r/18\) or \((k,r)=(2,6),(3,8)\). The irreducible binary cyclotomic form here has \(r=12\), so that theorem concerns \(k\ge5\) for this form. A cube-free density theorem on all primitive pairs would still give no uniform upper bound for the cube-free parts on the subset arising from full grids. The recent work on \(k\)-free polynomial values by Wang–Yi and the 2026 quartic and power-free-value preprint are univariate distribution results. The latter reaches the \(d-2\) power, which is ten at degree twelve. [Xiao](https://arxiv.org/abs/1505.05587) · [Stewart–Xiao](https://arxiv.org/abs/1612.00487) · [Wang–Yi, 2026](https://arxiv.org/abs/2504.00804) · [2026 quartic preprint](https://doi.org/10.83295/jk6d-vrqk)

**Common unit equations.** Evertse–Schlickewei–Schmidt give a uniform bound for the number of nondegenerate solutions in a specified finite-rank group. A bound on the number for each moving group does not bound heights or put the union in a single group. Győry–Le Fourn's 2024 effective upper bounds and their improved \(x^n+y=1\) case use the specified set of places or multiplicative group. Ziegler's 2026 preprint bounds the number for fixed \(S,a_1,a_2\) when the third coefficient is large. This is also a cardinality result, with constants tied to the fixed inputs. [Evertse–Schlickewei–Schmidt](https://arxiv.org/abs/math/0409604) · [Győry–Le Fourn](https://doi.org/10.4064/aa230530-24-8) · [Ziegler, 2026](https://arxiv.org/abs/2609.15487)

**Upper bounds for a fixed \(S\)-part.** Bugeaud–Evertse–Győry, Theorem 2.4, give \([F(a,b)]_S\ll_{F,S,\epsilon}|F(a,b)|^{1/6+\epsilon}\) here, with primitive \(a,b\) and fixed \(S\). Their Theorem 2.5 gives an effective exponent \(1-\kappa\), with positive \(\kappa\) depending on the splitting field and the primes of \(S\), including their maximum. These imply a height bound if the whole integer \(F(a,b)\) is supported on that fixed set. The complementary part and the gcd with the moving prime support of \(H_A\) remain uncontrolled by this argument. For the primitive quadratic norm the \(2/d+\epsilon\) exponent is \(1+\epsilon\), so that estimate alone gives no strict power saving. Fixing the cube-free part leaves the primes of the cube cofactor free in the effective norm descent. [Bugeaud–Evertse–Győry, §§2, 7](https://arxiv.org/html/1708.08290) · [Effectivity of the norm descent](WholeSquareCyclotomicEffectivity.md)

**Lower bounds for large prime factors.** Stewart's Lucas and Lehmer theorem is a lower bound as the index grows in the given sequence. Here the index is fixed at 36 and the numerator and denominator vary. Darsana–Rout's 2026 parametric recurrence results give lower bounds for the largest prime ideal and radical, with an upper bound for a prescribed \(S\)-part under their recurrence hypotheses. They neither bound the largest new prime above nor distinguish exponent classes modulo three in the variable \(\Phi_{36}\) values on full grids. Even a lower bound for \(\operatorname{rad} F(q)\) would permit large prime factors whose exponents are multiples of three. [Stewart](https://arxiv.org/abs/1008.1274) · [Darsana–Rout, 2026, §2](https://arxiv.org/html/2602.06667v2)

The exact bounds above control overlaps of the phase norms and the two forms. A grid-independent upper bound on one remaining axial product or cube-free form value is open. Lean checks the norm and difference algebra, the valuation conversions, the exponent bounds, and the column implication. Cubic reciprocity, the interpretation of the residue symbols, and the norm-sextic finiteness input are the written external steps. [Lean](../lean/WholeSquareInterceptReciprocity.lean) · [Pinned audit](../evidence/WholeSquareInterceptReciprocity.kernel.log)
