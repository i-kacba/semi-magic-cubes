# A primitive nonclosing Euler branch in each dyadic band

The three-closure set in a root-height window \([B,2B)\) contains at least \(cB\) primitive eight-root crosses for an absolute \(c>0\) and every sufficiently large integer \(B\). The construction uses one fixed rational Euler fibre. Every cross constructed here fails the old modulo-\(31\) condition for the fourth closure. This gives a linear lower bound before deletion, so the deterministic \(O(B^{-1})\) prediction for that eight-root count fails. [Counting framework](WholeSquareRarityCount.md) · [Lean](../lean/WholeSquareRarityEulerDensity.lean)

## Homogeneous roots and exact primitive normalization

Let \(r_i(n,m)\) be the homogenization of \(\mathrm{rawRoot}_i(n)\) to degree two, in the same eight-root order. The three polynomial closure identities are homogeneous of degree six. Form the anchor cross from row roots \((r_0,r_3,r_4)\) and column roots \((r_0,r_2,r_6)\). Its final value is \(r_4^3+r_6^3-r_0^3\).

The integer Bézout identities in `bezout` express both \(R n^3\) and \(R m^3\) as linear combinations of \(r_0,r_3\) with linear coefficients in \(n,m\), where \(R=119505420288\). Thus the binary forms \(r_0,r_3\) have no common projective zero in characteristic zero. For coprime \(n,m\), a prime dividing both forms divides \(R\).

Set \(M=31R\) and impose \(n\equiv-1,\ m\equiv1\bmod M\). In this class a prime dividing the anchor cross would divide \(R\), hence \(M\), and would divide all three archived anchor values \(r_0(-1,1),r_3(-1,1),r_6(-1,1)\). Their integer linear combination with coefficients \(1676171,3410141,-18\) equals \(1\). Hence the anchor gcd, and therefore the eight-root gcd, is exactly \(1\) throughout the branch. Specializing the two homogeneous coordinates to \((-1,1)\) modulo \(31\) also transfers `ellipse_minus_one_mod31` to the fourth closure. The archive lemma is the original closed certificate moved out of the proof of `ninth_non_rational`.

Two linear identities in \(r_0,r_3,r_6\) recover \(201867264n^2\) and \(201867264nm\). Thus a projective cross with \(n\ne0\) determines the slope \(m/n\). Equality of actual crosses with positive \(n\) gives equality of the two integer parameters. No multiplicity factor is needed when counting this primitive branch. [Homogenization and recovery](../lean/WholeSquareRarityEulerDensity.lean) · [Archived residue certificate](../lean/WholeSquarePivotDenominatorEscape.lean)

## Explicit positive windows and the count

For \(n>0\) and \(0\le100m\le n\), the eight roots are positive and strictly increasing in the order \(0,3,2,1,6,7,4,5\). The largest listed root is below \(200000n^2\), and the missing value lies strictly between \((200000n^2)^3\) and \((220000n^2)^3\). The coefficient estimates use \(100nm\le n^2\) and \(10000m^2\le n^2\). In particular all nine values are positive and distinct, including the missing one, and its real cube root gives the height.

Use the integer parameter box
\[
n=M(2000N+i)-1,\qquad m=M(10N+j)+1,\qquad 0\le i,j<N .
\]
Here \(1999MN\le n\le2001MN\), \(0<m\le11MN\), and \(100m\le n\). Let \(L=200000(1999M)^2\) and \(U=220000(2001M)^2\). For \(B\ge L\cdot10^{14}\), take \(s=\operatorname{Nat.sqrt}(\lfloor B/L\rfloor)\) and \(N=s+1\). Then \(s\ge10^7\), \(Ls^2\le B<LN^2\), and \(10N\le11s\). The numerical inequality \(121U\le200L\) gives \(UN^2\le2B\). The strict upper bound on the missing value puts its real cube root below \(2B\), while \(B<LN^2\) gives the lower endpoint. Lean's \(\mathtt{exact\_card\_transfer}\) returns a finite set of exactly the cardinality of the coprime index pairs, with each member in the primitive window and certified nonclosing.

A bad pair has a common prime \(p\). This prime is coprime to \(M\) and divides \(2010N+i+j\) because it divides \(n+m\). Thus \(p\le H=2012N\). For each such \(p\) the indices \(i,j\) lie in one residue each modulo \(p\), so at most \((\lfloor N/p\rfloor+1)^2\) pairs are lost. Extend the union bound to the \(H\) integers from \(2\) through \(H+1\) to obtain
\[
\#\mathrm{bad}\le \frac34 N^2+2N(K+H/K)+H.
\]
Use \(1/4\) for the term at \(2\) and \(1/d^2\le1/(d(d-1))\) for \(d\ge3\), which telescopes to at most \(1/2\) on the tail. For the reciprocal sum, bound the first \(K\) terms by \(1\) and the remaining terms by \(1/K\). At \(K=128768\) and \(N\ge10^7\) the right-hand side is at most \((13/16)N^2\). Thus at least \((3/16)N^2\) crosses survive. The Lean theorem \(\mathtt{dyadic\_density}\) returns a finite set \(C\) of these crosses with
\[
16L\,\#C\ \ge\ 3B.
\]
The pinned kernel checks the polynomial and congruence claims, the exact cardinality transfer, the union bound, and the dyadic lower bound. [Lean declarations](../lean/WholeSquareRarityEulerDensity.lean) · [Pinned audit](../evidence/WholeSquareRarityEulerDensity.kernel.log)

## Uniform deletion and its limit

The entire modulo-\(31\) branch can be deleted at every height. The underlying polynomial ellipse belongs to the single Euler fibre with parameter \((r_0+r_1)/(r_2+r_3)=3/4\), by the homogeneous identity `fixed_euler_fibre`. The written genus-four argument and Faltings allow deletion of that whole fixed fibre beyond a qualitative height cutoff. The same applies to a supplied finite menu of physical ruling fibres and to a supplied finite menu of the normalized axial keys with genus-ten completions. A finite set of full projective lifts gives finitely many primitive grids. `finite_exception_cutoff` converts that finite set into the dyadic cutoff, and `delete_nonclosing` checks preservation of the full-grid set under certified deletions.

The residual Euler locus consists of the still-uncontrolled physical rational points on \(y^2=D(m_E^3,z)/3,\ w^3=F(m_E^3,z)\), allowing both \(m_E\) and \(z\) to vary outside the chosen fibres. In the low-genus analysis, curves dominating both rulings still include higher bidegrees and the graph case with a split cubic character. Fibrewise finiteness supplies a cutoff that depends on the specified fibre. Deleting all fibres in a uniform count would require a single bound on the heights of full completions across the moving family, or a separate estimate for its contribution. The count of all full grids must retain these contributions along with any other unresolved loci. [Fixed and moving Euler fibres](WholeSquareEulerExceptionalCurves.md) · [Cover](WholeSquareEulerCubicSurface.md) · [Dyadic moment](WholeSquareRarityCount.md)
