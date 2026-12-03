# A ramified local unitary control at five

The original row and column order is
\[
M=\begin{pmatrix}
226&251&278\\
276&301&178\\
253&203&299
\end{pmatrix}.
\]
All row and column sums are \(755\). The entries are positive and distinct,
and their residues modulo five are
\[
\begin{pmatrix}1&1&3\\1&1&3\\3&3&4\end{pmatrix}.
\]
The entries therefore have positive real cube roots. In \(\mathbb Z_5\)
the corresponding seeds with residues \(1,2,4\) have cubes \(1,3,4\),
respectively, and derivatives \(3a^2\) which are units. Hensel's lemma
yields nine exact unit cube roots over \(\mathbb Q_5\).

For the first two rows the three products are \(62376,75551,49484\).
In the original unitarity convention the discriminant is
\[
J=4(62376)(75551)-(62376+75551-49484)^2
 =11028112455=5\cdot2205622491>0 .
\]
Thus \(J\equiv5\bmod25\) and \(X^2+J\) is Eisenstein at \(5\).
The extension \(\mathbb Q_5(\sqrt{-J})/\mathbb Q_5\) is ramified
quadratic, and the norm of \(x+y\sqrt{-J}\) is \(x^2+Jy^2\).

If this norm is a unit, the valuations of the two terms, when nonzero,
are respectively \(2v_5(x)\) and \(1+2v_5(y)\). Their parities differ, so
the norm has the smaller valuation. A unit norm therefore has
\(v_5(x)=0\), \(v_5(y)\ge0\), and residue \(\bar x^2\). The same
conclusion holds with \(y=0\), while \(x=0\) gives no unit norm.
The ratio \(278/226\) has valuation zero and residue \(3\), a nonsquare
in \(\mathbb F_5\). It is outside the norm group. If a nonzero scalar
made both entries norms, their quotient would be a norm. This excludes
every scalar in \(\mathbb Q_5^\times\). Recomputing the discriminant after
rescaling the entries multiplies it by the square \(c^4\) and gives the
same extension.

The common Heron identity still makes **every rectangle product** a norm
in this example. For a rectangle with value product \(R\) and trace
term \(T\), it gives \(4R=T^2+J\), hence the norm coordinates
\((T/2,1/2)\). The corresponding product of four local cube roots is
also a norm since its cube is \(R\) and its square is its norm as a
base-field element in the quadratic extension. These
rectangle identities and the real and \(5\)-adic cube conditions thus
permit ramification at \(5\), outside \(p\equiv\pm1\bmod12\), and fail
to imply entrywise norms after any common rescaling. This is a local
control on the listed hypotheses. The cube table is realized over
\(\mathbb R\) and over \(\mathbb Q_5\) separately.

Lean checks the table, Hensel lift, discriminant, unit norm residue
restriction, rectangle norms and scalar obstruction in the explicit
norm form. The identification with the ramified quadratic extension
uses the quadratic norm formula and the Eisenstein criterion.
[Lean](../lean/WholeSquareUnitaryFiveControl.lean) · [Pinned audit](../evidence/WholeSquareUnitaryFiveControl.kernel.log)
