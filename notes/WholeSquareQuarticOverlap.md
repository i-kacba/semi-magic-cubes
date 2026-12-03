# The exact part of the quartic numerator carried by the nine readings

Let \(g\) be a sorted positive primitive integral grid of roots, \(Z=g_{22}\), \(L=\sum g_{ij}\), \(r=L/3\), and \(m_c=r-g_c>0\). Write \(P=\prod_c m_c\). The numerator here is the fixed split numerator
\[
 N=\frac{\Delta^2}{\gcd\!\bigl(\Delta^2,(K\det g)^2J\bigr)}.
\]
The product \(J\) contains all eighteen ordinary axial differences. Every prime of \(N\) is split and the available height floor is \(16Z^8<N\). [Exact numerator](WholeSquareQuarticNumerator.md) · [Unscaled split support](../lean/WholeSquareRamifiedNumerator.lean)

For a possibly grid-dependent set of cells \(T\), put \(V_T=\prod_{c\in T}m_c\), \(G_T=\gcd(N,V_T^2)\), \(G=\gcd(N,P^2)\), \(B_T=G/G_T\), and \(R=N/G\). At **every** prime, with \(n=v_p(N)\), \(a_T=\sum_{c\in T}v_p(m_c)\) and \(a=v_p(P)\), there are exact formulas
\[
 v_p(G_T)=\min(n,2a_T),\quad v_p(R)=(n-2a)_+,\quad
 v_p(B_T)=\min(n,2a)-\min(n,2a_T),\qquad N=G_TB_TR .
\]
Thus a subset captures the whole common part exactly if \(a_T\ge\lceil\min(n,2a)/2\rceil\) at each prime. The smallest factor \(U\mid P\) whose square covers \(G\) has depth \(\lceil\min(n,2a)/2\rceil\). It is the divisibility square root of \(G\), so every positive integer whose square covers \(G\) is a multiple of \(U\). This removes all dispensable powers from the unsquared product, including the last unnecessary factor at primes of even depth. Since \(G_T\le V_T^2\le(3Z)^{2|T|}\),
\[
 16Z^8<(3Z)^{2|T|}B_TR,\qquad
 |T|\le 3\ \Longrightarrow\ 16Z^2<729B_TR .
\]
Even perfect capture of \(G\) by a triple would force the quadratic lower bound on \(R\). When \(R\) is small, the same inequality applies to lost overlap. These bounds use the exact numerator and allow every rule for choosing the subset. [Lean accounting and bounds](../lean/WholeSquareQuarticOverlap.lean)

## Local obstruction to a bound from the selected readings alone

At \(31\), use the two-gap table of integer values with maximum \(1728+93\cdot31^s\), \(s>0\), and the root residues
\[
 \begin{pmatrix}1&5&9\\5&1&14\\10&19&12\end{pmatrix}.
\]
The two deep gaps both have depth \(s\). All eighteen ordinary differences and both determinants are units. The sum of the residues is \(14\bmod31\) and \(r\equiv15\bmod31\), distinct from every residue in the table. The full local lift therefore has \(v_{31}(G)=0\) and \(v_{31}(R)=v_{31}(N)=4s\). These same positive integer values have real cube-root height \((1728+93\cdot31^s)^{1/3}\). The ratio \(31^{4s}/Z_{\mathbb R}^{6}\) grows unboundedly. [Lean exact local depth](../lean/WholeSquareQuarticOverlapLocal.lean) · [The two-gap values](../lean/WholeSquareCofactorPivotLocal.lean)

The blind profile also works at all sufficiently large split primes. Replace 5 by any primitive cubic phase \(w\), and use the residues \((1,w,9;\ w,1,9w;\ 10,10w,12)\). The base cube values are additive as before. In \(\mathbb Q(w)\) the center \(11+7w\) differs from every entry, both determinants are nonzero, and every ordinary axial difference is nonzero. The last assertion follows from the different base cubes except for the two tied axial pairs, whose phase factors differ by \(w\). The norms to \(\mathbb Q\) of these finitely many nonzero Eisenstein integers bound the exceptional primes. On replacing \(31^s\) by \(p^s\), horizontal and vertical tied pairs of value offsets still differ by \(2p^s\) and \(p^s\), and the other four gaps are units away from the same fixed bad constants. This extends the blind behavior by the same Hensel argument.

## Adaptive subsets and simultaneous full local tables

There is also a complementary local model in which each prescribed prime uses **one particular cell** for its entire overlap. Fix a split \(p>26\), \(s>0\), and a cubic phase \(w\). In the unperturbed table
\[
 F_w=\begin{pmatrix}1&2&3\\w&2w^2&3w\\w&2&3w^2\end{pmatrix}
\]
the cube values are constant in each column, with profile \((1,8,27)\), and \(\sum F_w=3\). Only \((0,0)\) agrees with \(r=1\bmod p\). Indeed the other first-column entries are \(w\), while the other column cubes are different from \(1\bmod p\). The ordinary and mixed determinants are \(6(w^2-w)^2\) and \((w-2)(w-1)^2\), both units.

Work modulo \(p^{2s}\), lift \(w\) to a cubic phase there, and write \(h=p^s\). Keep the first and third column values fixed at their base values and add \(h t\) to the middle one. Add \(i h\) to row \(i\). A root with residue \(F_{ij}\) may be taken as
\[
 F_{ij}+ h\,\frac{F_{ij}}{3B_j}\bigl(i+t\mathbf1_{j=1}\bigr),
 \qquad B=(1,8,27).
\]
Its cube is the desired additive value modulo \(p^{2s}\). The coefficient of \(t\) in the sum of corrections is \((4+2w^2)/24\), which is a unit. The norm of its numerator is \(12\). Choose \(t\) so the sum stays \(3\) and the top-left root stays \(1\). Lean checks the determinant identities and this square-zero correction over a commutative ring. Hensel lifting the roots preserves them modulo \(p^{2s}\). In fact two unit roots of the same residue have \(x^2+xy+y^2\) a unit, so congruence of their cubes at that precision gives congruence of the roots.

For any integral value table matching these residues, all three vertical cube gaps have depth \(s\) and the horizontal gaps are units. Exactly two ordinary axial differences have equal root residues. These have depth \(s\) by the same factorization of \(x^3-y^3\). All other steps are units and both determinants remain units. The exact local depth is therefore \(v_p(N)=6s-2s=4s\). The designated reading has depth at least \(2s\) and all others have depth zero. Consequently \(v_p(G)=4s\), \(v_p(R)=0\), and \(v_p(G_T)=0\) for every subset omitting the designated reading.

The row and column permutations can differ by prime, moving the unique reading anywhere. The ordinary determinant and the mixed minor are unchanged up to sign under these permutations. For the latter, use the determinant of the matrix of roots bordered by a column and row of ones and a bottom-right zero. Fix any finite list of distinct large split primes and depths, permute the two additive offsets at each place, and subtract their initial entries to express the value residues as \(t_0+u_i+v_j\) with \(u_0=v_0=0\). The Chinese remainder theorem on these five integers gives one additive value table for all places. Representatives can be chosen with positive, sufficiently separated increasing offsets to give nine distinct positive real values. Each prescribed root branch lifts over its own local field with the precision above. Assigning a separate prime to each of the nine cells makes every proper subset lose a full prescribed local overlap. A blind place can also be added by CRT.

These are controls for local divisibility after exact credit, including arbitrary choices of the subset. A numerical inequality for the common factor on genuine positive primitive integer root grids remains open. The common value table has real and local roots in this construction. Simultaneous integral roots are the missing global condition. [Lean square-zero correction and gap control](../lean/WholeSquareQuarticOverlapLocal.lean)

## Fixed-support S-unit input

For coprime integers \(x,y\) with \(y\ne0\), write \(H=x^2+xy+y^2\) and \(U=(x-\zeta y)/(x-\zeta^2y)\). Then
\[
 \operatorname{Im}_{\zeta}(U)=-\frac{2xy+y^2}{H},
\]
where \(\operatorname{Im}_{\zeta}(a+b\zeta)=b\). At any prime \(p\ne3\) dividing \(H\), the numerator is a unit. Otherwise \(y\ne0\bmod p\) by coprimality, \(2x+y=0\bmod p\), and \(4H=(2x+y)^2+3y^2\) gives a contradiction. Thus \(U\) can be a unit of \(\mathbb Z[\zeta][1/M]\) only if every such prime divides \(M\). Conversely with \(3\mid M\), this support suffices by clearing \(H\) in \(U\) and its inverse. Each pair is reduced by its own gcd. The five-variable nondegenerate row equation requires the supports of the three reduced pair norms, because the two adjacent ratios occur directly and the far ratio can be recovered by dividing their unit products. [Lean support necessity](../lean/WholeSquareQuarticUnitSupport.lean) · [Existing row equation](RowUnitFiniteness.md)

Even a bound on the support of \(N\) would not by itself bound these reduced norms. On the local table with values \(1+p^s(3i+j)\), choose the separable phase \(w^{i+j}\). At depth \(2s\) the roots have the form
\[
  w^i(1+p^s i)\,w^j(1+p^s j/3)\pmod{p^{2s}}.
\]
Every pair on a line has distinct phase and equal cubed value modulo \(p\), so its cyclotomic norm has positive depth. The determinant of the root table has depth at least \(4s\), and the mixed minor has depth at least \(2s\). In general, adding \(t\) times an arbitrary grid to a separable root table gives \(t^2\mid\det g\) and \(t\mid K\). Here \(t=p^{2s}\), so these credits absorb all of \(2v_p(\Delta)=12s\) in the exact numerator budget. The Kummer monomial basis on the independent additive parameters makes both determinant polynomials nonzero as functions. Their zero loci therefore have proper closed images under the finite map to the additive parameters. Varying higher digits outside these zero loci keeps both local integers nonzero and preserves the valuation comparison. [Lean determinant credits](../lean/WholeSquareQuarticOverlapLocal.lean)

Integrality and primitivity of all nine roots would have to force these pair supports into one finite set independent of the grid. For any proposed finite list there is a split prime outside it and a positive additive value table with nine exact local unit roots and distinct phases on **each** row and column. Every adjacent pair at that place then has a primitive cyclotomic norm divisible by the new prime. This excludes a support proof based on separate local conditions, including an adaptive choice of row or axis. A fixed-support theorem for actual integral grids remains open. For an effective height conclusion one also needs an effective enumeration or height bound for the resulting unit solutions. The existing five-term input gives finiteness and a count. [Lean local support obstruction](../lean/WholeSquareQuarticUnitSupport.lean) · [Pinned audit](../evidence/WholeSquareQuarticOverlap.kernel.log)
