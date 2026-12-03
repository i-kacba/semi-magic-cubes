# Moment and transversal readings of the exact numerator

Let \(Z=g_{22}\), \(3r=\sum g_{ij}\), \(C=3r^2-\sum g_{ij}^2\), and write
\(D=\det g\), \(K\) for the adjacent mixed minor, and \(J\) for the product of
the eighteen ordinary axial differences. Write \(\Delta\) for the six cube
gaps multiplied together. The reduced numerator is
\(N_1=\Delta^2/\gcd(\Delta^2,(KD)^2J)\). For a nonzero integer carrier \(V\)
the exact residual \(R=N_1/\gcd(N_1,V^2)\) satisfies
\[
 v_p(R)=[v_p(N_1)-2v_p(V)]_+,\qquad
 v_p(N_1)=[2v_p(\Delta)-2v_p(K)-2v_p(D)-v_p(J)]_+.
\]
The two identities also apply to integer approximants with the indicated
nonzero factors. On a sorted grid, a prime with \(v_p(\Delta)\le6s\) and
\(v_p(J)\ge6s\) is covered by any \(V\) of depth at least \(3s\).
[Exact valuations](../lean/WholeSquareMomentNumerator.lean)

## A sparse phase at 13

Use the binary exponent matrix
\[
 S=\begin{pmatrix}1&1&0\\1&0&0\\0&0&1\end{pmatrix}.
\]
For \(s>0\), put \(q=13^s\) and \(\ell_{ij}=3i+j\). A lift of \(3\) with
\(w^3\equiv1\bmod13^{s+1}\) gives the integer approximants
\(g_{ij}=3w^{S_{ij}}(1+9q\ell_{ij})\). Their cubes are congruent to
\(27(1+q\ell_{ij})\bmod13^{s+1}\). The latter values are exactly
additive and have actual roots over \(\mathbb Z_{13}\) in the prescribed
phases by the unit-derivative Hensel theorem.

Here \(r\equiv17\bmod13\), whereas the two root residues are \(3,9\).
Both determinants, the quadratic moment, the two parity energies defined
below, and all six individual centered transversal sums are 13-adic units.
In particular the marker mask is empty. The full-frame divisor \(M\)
divides the shared moment \(C\), so its budget gives no credit on this
sparse phase. More generally
the \(5+4\) phase counts give \(3C=3a^2(2+12w)\) at the phase precision;
the conjugate factor \(2+12w^2\) multiplies \(2+12w\) to \(124\).
Thus moment cancellation in this pattern over a residue field requires
characteristic \(2,3,\) or \(31\) if the root phase \(a\) is a unit.
Each ordinary root difference of
distinct cells has depth \(s\) for matching phases and zero otherwise. Each
line has exactly one matching pair, so \(v_{13}(\Delta)=v_{13}(J)=6s\) and
\(v_{13}(N_1)=6s\) for the approximants. Every choice
\(V=C(g_i-g_j)\) leaves at least \(4s\). The construction supplies local
additive cube values and integer approximants to their roots. Bounding \(R\)
on the rational locus requires a further argument.
[Shared moment](../lean/WholeSquareCofactorCenterMoment.lean) · [Unit readings](../lean/WholeSquareMomentNumerator.lean) · [Arbitrary depth](../lean/WholeSquareSparseNumerator.lean)

## Parity and cross-parity readings

Let \(L_b\) be the three ordinary transversal sums of parity \(b\).
They sum to \(3r\) on each parity. Put \(U_b=\sum_i(L_b(i)-r)^2\) and
take \(T_b=L_b(1)-L_b(0)\) on the even parity and
\(T_b=L_b(2)-L_b(0)\) on the odd parity. Strict crossing order gives
\(0<U_bT_b\le81Z^3\) on the sorted positive locus.

At binary precision, \(L_b(i)\equiv 3a+(b'-a)c_i\), where \(a,b'\) are
the two phases and \(c_i\in\{0,1,2,3\}\) counts occurrences of \(b'\).
The exact identity
\[
 3U_b=(L_b(0)-L_b(1))^2+(L_b(1)-L_b(2))^2+(L_b(2)-L_b(0))^2
\]
shows that at \(p>7\) and distinct phases, \(p\mid U_b\) exactly when
the three counts are equal. The possible count variances are
\(0,2,6,8,14,18\). Equality at modulus \(q\) makes the three sums
congruent to \(r\) if 3 is invertible. This yields \(q^3\mid U_bT_b\).
A binary minority supported on a permutation has balanced transversals
on the other parity, so this gives coverage at that precision for the
equal-depth profile above.
[Parity formulas and bounds](../lean/WholeSquareParityNumerator.lean)

The two count triples have equal sums because each parity partitions the
nine cells. They have either a constant triple or a cross-parity match.
Independently, each physical row and column has a repeated phase, so the
step product on binary precision \(q=p^s\) is divisible by \(q^6\).
The binary result thus needs just \(v_p(\Delta)\le6s\) alongside the
phase congruence and invertibility of 3.
Every cross-parity difference is strictly nonzero on the sorted grid and
has absolute value at most \(3Z\) since all roots are in \([1,Z]\). Its
cube supplies the required depth at that prime. The sparse phase above
has counts \((2,1,1)\) and \((1,3,0)\). On its approximants, \(L_{\rm odd}(0)-L_{\rm even}(1)\)
is \(27q(1-w)\) and has exact depth \(s\) despite both parity energies
being units.
[Cross-parity coverage](../lean/WholeSquareBinaryReadouts.lean)

Prime powers assigned to each parity can be multiplied inside that
parity's cubic carrier, by coprimality. Each fixed cross-parity match
likewise has the corresponding product of prime powers inside its linear
difference. Combining these bounds by multiplication uses multiple powers
of \(Z^3\). A single cubic-size bound requires a new estimate coupling
the assigned prime products and the primes outside the binary equal-depth
profiles on the same integral grid, including profiles with unequal gap
depths, three phases, or nonunit roots. The subquadratic bound for \(R\) on
the full primitive locus remains open.
