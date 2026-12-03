# Ideal certificates for the ordinary cubic strip

The normalized points are \(w_0=i\) and \(w_j=x_j+i y_j\) for \(j=1,2,3\). The three linear and three quadratic row components give polynomials \(F_i\). Put \(D_{ab}=(x_a-x_b)^2+(y_a-y_b)^2\), with \(x_0=0,y_0=1\). Admissibility makes every \(D_{ab}\) positive. The five remaining patterns have exact identities
\[
  \sum_{i=0}^5 M_i F_i = H T .
\]
Each appears with exponent one on \(H\) and \(T\). The factors here are the output of the greedy factor deletion in the certificate driver.

| Pattern | \(H\) | \(T\) | Consequence of \(T=0\) |
| --- | --- | --- | --- |
| [100](../lean/TwistedCubicIdeal100.lean) | \(D_{12}D_{13}\) | \(1\) | Empty |
| [103](../lean/TwistedCubicIdeal103.lean) | \(D_{02}D_{03}D_{12}D_{13}\) | \(x_3^2+3y_3^2-2y_3+3\) | Positive over the reals |
| [123](../lean/TwistedCubicIdeal123.lean) | \(D_{03}D_{12}D_{13}\) | \(y_2+1\) | Positive by admissibility |
| [133](../lean/TwistedCubicIdeal133.lean) | \(D_{12}D_{13}\) | \(1\) | Empty |
| [300](../lean/TwistedCubicIdeal300.lean) | \(D_{12}D_{13}D_{23}\) | \(3y_3^2+4y_3-3\) | No rational ordinate \(y_3\) |

Singular computed and checked all five rational lifts. The largest lift has 21,202 monomials. Two Lean encodings use those same targets. The sparse encoding clears denominators and checks coefficient sums. The reduction trace instead records ideal membership as a chain of polynomial reductions. Each link is an explicit `linear_combination` of earlier identities. The CAS and the generator supply the coefficients, which Lean checks. [Singular driver](../evidence/twisted_cubic_certificate_probe.py) · [Exact CAS run](../evidence/TwistedCubicIdeal.singular.log) · [Reduction trace generator](../evidence/twisted_cubic_certificate_trace.py) · [Sparse checker](../lean/TwistedCubicSparseCertificate.lean)

`TwistedCubicIdealClosure.no_rational_strip` supplies all five exclusions to the strip assembly and preserves the rational-ordinate condition through the permutation and affine normalization. `real_residual` proves that every admissible real system normalizes to pattern 300 with the displayed quadratic ordinate equation. The larger identities use smaller imported modules. For 103 the target is reduced one factor at a time, keeping each identity small. Lean 4.33.1 checked all five patterns and both assembly theorems in the original environment via the shared slot. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. [Lean closure](../lean/TwistedCubicIdealClosure.lean) · [Closure and pattern-300 audit](../evidence/TwistedCubicIdealClosure.kernel.log) · [Pattern-100 audit](../evidence/TwistedCubicIdeal100.kernel.log) · [Pattern-103 audit](../evidence/TwistedCubicIdeal103.kernel.log) · [Pattern-123 audit](../evidence/TwistedCubicIdeal123.kernel.log) · [Pattern-133 audit](../evidence/TwistedCubicIdeal133.kernel.log)

The \(300\) consequence here is for rational root families. In an ordinary squarefree rational strip the pairwise gcd of the three real phase forms is linear, so its root can be sent to infinity over \(\mathbb Q\). The three owned quadratic pairs split in \(\mathbb Q(\zeta_3)\) by their placements in the other two phase cubics. The fourth pair also splits there because each phase cubic already has two roots in that field. Thus the ordinates, after scaling \(w_0\) to \(i\), have rational ratios. Relabeling the three owned pairs preserves this property, including if a different owned pair is normalized to \(i\). Over the reals the \(300\) parameter equation still admits solutions. The existing pattern-131 completion theorem would require the rest of the real classification to handle those. [Rationality argument and prior real completion](twisted_cubic_elementary.md) · [Checked quadratic irrationality](../lean/TwistedCubicStripSymmetry.lean)
