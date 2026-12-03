# One cube class away from the three degenerate corner values

In a primitive sorted additive cube grid let \(Q\in(0,1)\) be the product of the four normalized gaps at its least corner. For its reduced fraction \(Q=a/b\), put
\[
 D(Q)=\frac{(a+b)(2b-a)}{(a+4b)(5b-a)}.
\]
The full primitive grids form a finite set if and only if their values of \(D(Q)\) represent only finitely many classes in \(\mathbb Q^\times/\mathbb Q^{\times3}\). The theorem includes both transversal ties. The single external input to the Lean implication is rational-point finiteness for smooth genus-two sextics. A finite list of classes gives a qualitative conclusion. An absolute bound on the classes and an effective enumeration of all corresponding rational points remain open. [Full-grid transfer](../lean/WholeSquareFourBranchParameter.lean) · [Corner and reconstruction](WholeSquareCornerComplementProduct.md)

## Two successive curve restrictions

Write \(r=(1+Q)/3\) and \(u=r(1-r)\). Then \(D(Q)=u/(2+u)\). At a fixed class \(D(Q)=d x^3\), set \(t=d x^3\). The equation \(u(1-t)=2t\) gives
\[
 ((2r-1)(1-t))^2=(1-t)(1-9t).
\]
After division by \(9d^2\) this is a monic sextic in \(x\). Its six roots are simple for every nonzero \(d\). The signed ordinate and \(x\) recover \(r\) since \(t<1\). Faltings therefore gives finitely many values of \(Q\). For each such value the two rational rectangle ratios \(v,w\) satisfy \((1-v^3)(1-w^3)=Q\). Their genus-two fibre and the two underlying rectangle fibres give finitely many primitive full grids. [Sextic finiteness](https://doi.org/10.1007/BF01388432) · [Rectangle fibres](../lean/WholeSquareScoreSexticLift.lean)

More generally let \(q(1-q)=t(A+Bq+Cq^2)\) with \(B^2-4AC=k^2\ne0\). Completing the square gives
\[
 [2(1+Ct)q+Bt-1]^2=1+(-2B-4A)t+k^2t^2.
\]
If \((-2B-4A)^2\ne4k^2\), fixing the cubic class of \(t\) again produces a smooth monic sextic. The signed ordinate recovers \(q\) wherever \(1+Ct\ne0\). In particular one may select either \(Q(1-Q)/(1+Q)\) or \(Q(1-Q)/((1+Q)(2-Q))\) separately on each grid if the selected classes all lie in one finite set. For the tied score parameter \(\lambda\), the choice \(A=-h,B=1,C=0\) shows that the classes of \(4\lambda(1-\lambda)\) and \(\lambda-h\) together suffice for a finite list of \(\lambda\) at every fixed \(h\notin\{0,1\}\), away from \(\lambda=h\). The finite exceptional value can be included directly. [General discriminant and class fibres](../lean/WholeSquareFourBranchParameter.lean) · [Tied score parameters](WholeSquareParityFrameFiniteness.md)

## Prime support

For primitive \(a,b\), the numerator and denominator displayed in \(D(Q)\) differ by \(18b^2\), and the numerator is coprime to \(b\). Their gcd consequently divides 18. At any prime \(p\mid b\) both are congruent to \(-a^2\), and
\[
 v_p(D(Q)-1)=v_p(18)+2v_p(b).
\]
The class is even locally trivial there. At \(p\ne3\) the unit near 1 lifts through cubing by Hensel's lemma, including \(p=2\). At \(p=3\) this order is at least four, which suffices for the strong form of Hensel's lemma. Whenever \(p\nmid 10\) and \(Q\) specializes to 0 or 1, the numerator and denominator are also units, congruent to \(2b^2,20b^2\). Thus, outside \(2,3,5\), only the four ordinary residue values \(-1,2,-4,5\) can contribute. They are distinct outside \(2,3\). The exponent of the unique linear factor met by \(Q\) must be nonzero modulo three to contribute. This removes every prime of the reduced denominator even when its depth is arbitrarily large. [Homogeneous identities and residue checks](../lean/WholeSquareFourBranchParameter.lean)

## Nine independent classes on the eight-cube ellipse

For any finite set of primes there is one positive, sorted, distinct additive integer table with eight integer cube roots and nine distinct primes outside the set such that
\[
 v_{p_{ij}}(D(Q_{ab}))=
 \begin{cases}
 1 &(a,b)=(i,j),\\
 0 &(a,b)\ne(i,j).
 \end{cases}
\]
Here \(Q_{ij}\) denotes the same product at pivot \((i,j)\), keeping the signed gaps. At each of the nine primes every cell is a unit with a local cube root, and the cubic scores within each parity are pairwise distinct. In particular these nine rational classes on a single table are linearly independent modulo cubes, even after quotienting by the classes supported on the prescribed finite set. The ninth entry fails to be a cube over \(\mathbb Q\).

Use the integral polynomial ellipse table \(F(n)\) with bottom right entry \(J(n)\). Write \(W_{ij}(n)\) for the product of the four adjacent-axis entries and \(N_{ij}(n)\) for the product of their differences from the pivot, so \(Q_{ij}=N_{ij}/W_{ij}\). For each pivot take the integer polynomial \(H=N_{ij}+W_{ij}\). The source lists one modular simple zero \(s\) of \(H\) for each pivot. At \((0,0)\) for instance the prime is 71, \(s=12\), \(H'(s)=35\pmod {71}\), and 24 cubes to the ninth entry modulo 71. The certificate evaluates the first difference modulo the square of the prime, using \(H(s+p)-H(s)\equiv pH'(s)\pmod {p^2}\). It also checks that all cells are units, the parity differences are units, and the other eight pivot fractions avoid all four branch values. [Contact certificates](../lean/WholeSquareFourBranchEllipse.lean) · [Polynomial table, order and ninth-entry obstruction](../lean/WholeSquarePivotDenominatorEscape.lean)

Hensel lifts each certificate to a simple root \(\alpha_{ij}\) of its integer polynomial in characteristic zero. All the indicated nonvanishing tests persist at \(\alpha_{ij}\), including \(J(\alpha_{ij})\ne0\). Take a finite Galois extension containing all nine roots and one cube root of each \(J(\alpha_{ij})\). Infinitely many primes split completely. One elementary proof takes an integral primitive element and applies Schur's theorem to its minimal polynomial. Outside the index and discriminant, a root modulo a prime gives residue degree one, hence complete splitting in this Galois field. Exclude the finitely many additional primes of denominators, derivatives and nonzero test values.

Choose one distinct splitting prime \(p_{ij}\) for each pivot. Over that prime, choose \(n\) congruent to \(\alpha_{ij}+p_{ij}\) modulo \(p_{ij}^2\). Taylor's formula gives \(v_{p_{ij}}(H(n))=1\); the other factors at this pivot and all four factors at the other eight pivots remain units. The chosen ninth cube root is a simple residue root at \(p_{ij}>3\), hence lifts for the specialized \(J(n)\). The Chinese remainder theorem realizes all nine conditions together with \(n\equiv-1\pmod {31}\) and \(n\ge100\). The latter two conditions ensure the global ninth-root obstruction and the required positive distinct ordering. Taking the nine valuations modulo three proves independence. The transfer from modular contacts to arbitrarily large splitting primes is a written argument. [Full local model and primitive-grid scope](WholeSquarePivotDenominatorBalance.md)
