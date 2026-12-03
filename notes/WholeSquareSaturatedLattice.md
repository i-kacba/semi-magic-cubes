# The nine saturated rectangle moduli determine the exact fixed divisor

Let \(\Lambda=\{v\in\mathbb Z^4:n_{ij}\mid F_{ij}(v)\}\) for nine positive moduli, with both pair orders \(01,12,02\). For a function \(f\), `fixed n f` is the nonnegative generator of the ideal of its values on \(\Lambda\). In particular \(d_{ij}=\operatorname{fixed}(n,F_{ij})\) gives `saturated n`. Saturation preserves \(\Lambda\). For \(Q=xw-yz\) the equality is

\[
\operatorname{fixed}(n,Q)=\operatorname{combined}(d).
\]

The right side is the original lcm of the nine gcds of opposite modulus products, evaluated on the saturated moduli. For an existing integral basis of \(\Lambda\), each \(d_{ij}\) is the gcd of the four \(F_{ij}\)-values on its columns by linearity. To apply this to mixed root differences, normalize the raw moduli before saturation and multiply the resulting divisor by 36. [Earlier basis computation](WholeSquareMixedLattice.md)

## Prime-power argument

Fix a prime \(p\) and write \(e(a)=v_p(n_a)\). Among ordered nonsingular four-row bases \(B\), maximize \(4e(B_0)+3e(B_1)+2e(B_2)+e(B_3)\). Swapping two rows shows the weights are nonincreasing. If a form has a nonzero coefficient at position \(i\), it can replace row \(i\) in the basis. Maximality then gives \(e(a)\le e(B_i)\). Since every nonsingular basis has determinant \(\pm1\), the expansion in its rows is integral. Hence just its four constraints generate all nine prime-power constraints. [Weighted basis](../lean/WholeSquareSaturatedLatticeBasis.lean)

Let \(T\) be the product of the prime-to-\(p\) parts of all nine moduli. If a point satisfies the nine prime-power constraints, multiplying it by \(T\) makes it satisfy all the original congruences. Because \(Q(Tv)=T^2Q(v)\) and \(p\nmid T\), any forced power \(p^k\) also divides every value on the prime-power lattice. This uses the homogeneity of the constraints. The argument works at \(2\) and \(3\).

Use the dual basis vectors scaled by \(p^{e(B_i)}\). Evaluation on a vector or its sum with another vector gives the corresponding single value or polarization. Whenever the corresponding unscaled coefficient is \(1\) or \(-1\), this implies \(k\le e(B_i)+e(B_j)\), with \(i=j\) allowed. The subtraction defining polarization is integral, including at \(2\).

For each form \(a\), let \(t(a)\) be the largest index with a nonzero basis coefficient. Then \(p^{e(B_{t(a)})}\mid d_a\) by linearity and the descending weights. The finite certificate supplies one minor for every ordered unimodular basis. For each of its two opposite products, it identifies a nonzero determinant coefficient at \((i,j)\), with \(i\le j\), such that the two sorted indices \(t(a),t(b)\) of that product are componentwise at most \((i,j)\). Thus \(k\le e(B_i)+e(B_j)\le e(B_{t(a)})+e(B_{t(b)})\) for each product. The associated gcd and lcm are divisible by \(p^k\). Conversely, every minor of the rectangle-sum table is \(\pm Q\), so the saturated lcm divides every lattice value. [Proof](../lean/WholeSquareSaturatedLattice.lean)

The certificate checks all \(9^4\) ordered four-row selections, including singular selections. It checks the determinant sign, all ten quadratic coefficients and the ordered-index comparison directly. The finite check and the arithmetic proof are joined by `saturated_exact`. [Certificate](../lean/WholeSquareSaturatedLatticeCertificate.lean) · [Final theorem](../lean/WholeSquareSaturatedLatticeFinite.lean)

Kernel verification in the original environment used Lean 4.33.1. The certificate and final theorem depend only on `propext`, `Classical.choice` and `Quot.sound`. [Verification log and source hashes](../evidence/WholeSquareSaturatedLattice.kernel.log)
