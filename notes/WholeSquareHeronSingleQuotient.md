# Reading the Heron class from any one rational ordinate

Let \(D=d u^6\) be the raw signed Heron discriminant of a primitive positive square with distinct roots, with \(d\) the signed sixth-power-free integer. Fix any of the nine rectangle marks. Its integer trace \(t\) and product \(P>0\) satisfy \(t^2-D=4P^3\). Write \(q=t^2/D=A/B\) in lowest terms with \(B>0\). Then
\[
             d=\operatorname{sf}_6\!\left(4A^3 B(A-B)^2\right),
             \qquad |d|\le16 H(q)^6,\qquad H(q)=\max(|A|,B).
\]
Here \(\operatorname{sf}_6\) keeps the sign and reduces each prime exponent modulo six. The choice of position may vary from square to square. The calculation uses integer and rational operations on the original marks.

Indeed \(AD=Bt^2\) and \((A-B)D=4BP^3\), giving
\[
           4A^3B(A-B)^2 D^5=(2BtP)^6 .
\]
The right hand side is positive: \(t=0\) would give a sum of two nonzero rational cubes equal to a third, which Fermat's theorem at exponent three excludes. Thus the binary form and \(D\) have the same sign and the same prime valuations modulo six. The height bound follows from \(|A-B|\le2H(q)\). [Proof and axiom audit](../lean/WholeSquareHeronSingleQuotient.lean) · [Pinned log](../evidence/WholeSquareHeronSingleQuotient.kernel.log)

## Uniformity and effectiveness

For a fixed height budget \(N\), form the signed sixth-free parts of \(4a^3 b(a-b)^2\) for \(-N\le a\le N\) and \(1\le b\le N\). There are at most \(N(2N+1)\) values before duplicate removal. This list contains the class of every square having even one reading of height at most \(N\). The list may contain unattained classes. Exact filtering of the rational inputs, including the exclusion of \(q=0,1\), is unnecessary for the upper bound.

Before any height estimate, there is an exact integer test at every slot:
\[
           H(q)\,\gcd(|D|,4P^3)=\max\{t^2,|D|\}.
\]
It follows from the ordinary numerator and denominator of the reduced fraction, since \(t^2-D=4P^3\). Consequently a budget \(N\) holds at that slot exactly when \(N\gcd(|D|,4P^3)\ge\max\{t^2,|D|\}\). The single-position criterion therefore asks for one rectangle where this actual common divisor absorbs enough of both integers, uniformly over the grids.

Assuming the finite-packet theorem on each occurring twist, the primitive labelled squares form a finite set **if and only if** one can bound the minimum of the nine heights \(H(t^2/D)\) uniformly over all squares. For the forward direction even one fixed position suffices on a finite set. For the reverse direction the binary-form list supplies finitely many twists, and finite packet sets on those twists give finitely many grids. The fixed-twist Mordell–Lang input is a written theorem. A numerical budget \(N\) computes a class list; bounding the individual square heights effectively would also require effective packet bounds or a different height transfer. A uniform value of \(N\) remains open. [Fixed-twist input](WholeSquareHeronFixedTwist.md) · [Finite menu transfer](WholeSquareHeronGlobalMenu.md) · [Four-mark effective transfer](WholeSquareHeronFixedHeightCycle.md)

The pinned kernel checks `clear_read`, `signed_complement`, the physical identity `physical_read` for every labelled position, `form_bound`, `one_read_menu`, `single_class_bound` and the equivalence `finite_iff_one_read` with its packet-finiteness assumption. The additional declarations `reduced_fraction_height`, `quotient_gcd_height` and `class_menu_size` verify the exact gcd identity and the list-size bound.
