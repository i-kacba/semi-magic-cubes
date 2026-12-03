# The restricted arrangement on planes and hyperplanes

The hereditary comparison proposed in the ambient arrangement argument is \(h_{K_Y+D_Y}+B>(7/2)h\) by a positive linear margin up to bounded terms. On a linear section the loss is the **drop of rank**, reduced by the coincident cell divisors at the same flat. A hyperplane through a positive distinct point retains at least eight of the nine cell divisors. A plane retains at least six. A seven-line plane has a fourfold point where the net rank loss is one, and its real positive chamber reaches that point. This blocks an inference of the proposed lower bound from linear incidence and positivity alone. [Ambient comparison and open step](WholeSquareArrangementHeight.md#3-arithmetic-input-and-the-exceptional-locus)

## The rank formula after restriction

Let \(T\simeq\mathbf P^d\), \(d=2,3\), pass through a positive distinct point of the additive base \(P\simeq\mathbf P^4\). No cell form restricts to zero. Write \(n\) for the number of distinct restricted hyperplanes. Blow up the nonempty restricted flats to get the maximal wonderful model \(Y\), with reduced boundary \(D_Y\). For any such flat \(F\), including hyperplanes, let \(m_F\) be the number of ambient cell forms vanishing on \(F\), \(n_F\) the number of different restricted hyperplanes through it, \(r_F=\operatorname{codim}_T F\), and \(\rho_F\) the rank in the ambient dual space of the same \(m_F\) cell forms.

The ideal of an ambient flat restricts to the ideal of a linear flat of \(T\), or to the unit ideal if the intersection is empty. The maximal restricted model makes these ideals invertible. Their orders on \(E_F\) are one precisely when the original flat contains \(F\). Thus the ambient correction \(B\) has coefficient \(m_F-\rho_F\) at \(E_F\). The blow-up canonical formula and the reduced boundary give
\[
 K_Y+D_Y \sim (n-d-1)H-\sum_F(n_F-r_F)E_F .
\]
If \(C_Y\) denotes the divisor carrying \(B\), the exact comparison is
\[
 K_Y+D_Y+C_Y
 \sim (n-d-1)H+
       \sum_F\big[(m_F-n_F)-(\rho_F-r_F)\big]E_F .
 \tag{1}
\]
The term \(\rho_F-r_F\) is the dimension of the intersection of the annihilator of \(T\) with the span of the affected ambient forms. This explains why counting distinct hyperplanes alone misses the loss. [Wonderful models and their ideal construction, Li, Theorems 1.2–1.3](https://arxiv.org/html/math/0611412v2) · [Ambient projection metrics](WholeSquareArrangementHeight.md#1-model-and-exceptional-heights)

## How many distinct divisors survive

The ambient cell forms are the signed edge vectors of \(K_{3,3}\), given by \(A_i-B_j\) with the common translation factored out. A dependence is a flow with zero sums at all vertices. Three distinct forms are independent. With four forms the only circuit is a rectangle with alternating coefficients of the same magnitude. Five forms have at most one independent flow.

- **Hyperplanes.** The one-dimensional annihilator can support at most one proportional pair. Two pairs sharing a cell would give a relation among three ambient forms. Two disjoint pairs would have to be supported on a rectangle, whose only dependence gives proportionality ratios of magnitude one. At a positive distinct point each such ratio is positive and differs from one. Thus \(n\ge8\). In the case \(n=8\) every rank loss in (1) is compensated. Indeed, if the pair relation belongs to the ambient span of the affected cells, it vanishes on the ambient zero flat. On that flat all nonzero cell forms are differences of two component labels. Two such forms can be proportional only with ratio \(1\) or \(-1\). Hence both cells of the proportional pair vanish on the flat, giving \(m_F-n_F\ge1\). This yields \(h_{K_Y+D_Y}+B\ge4h-O_T(1)\). A generic \(n=9\) hyperplane has no rank drops, giving \(5h+O_T(1)\). For arbitrary \(n=9\) the losses in (1) must still be estimated.
- **Planes.** A proportional group has size at most four, since five ambient forms have rank at least four and only two dimensions can be lost. A group of four is a rectangle and exhausts the two-dimensional annihilator. On the ambient zero flat of that rectangle, the other forms are two copies each of \(X,Y\), and one of \(X+Y\). Any extra pair would therefore require ratio one. A group of three also exhausts the annihilator. An extra pair would give a dependence among those five cells. Its sole circuit must contain both entries of the pair, which again forces ratio one.
- **Disjoint pairs on planes.** If three disjoint pairs collapse, their three pair relations are dependent and every coefficient of that dependence is nonzero, since two pair relations cannot be proportional by the hyperplane argument. Their six cells support a flow with no zero edge. A six-edge subgraph with all its used vertices of degree at least two is a full strip or a six-cycle. The cycle would give ratios of magnitude one. In a strip the opposite row coefficients are \((a,b,-a-b)\) and their negatives, up to scale, exchange of axes and order, with \(a,b>0\). No collapsed pair can join the two cells in a column because their magnitudes match. The induced pairing of the three column labels is a triangle, so the ratios include \(a/b\) and \((a+b)/b\) up to inversion. At a rational cube point both ratios would be cubes, contrary to Fermat for exponent three. Four pairs cannot occur even in the positive distinct real chamber. Each choice of three would give a strip. Any two such strips share the four cells of their two common pairs. Two different strips of the same orientation share only three cells, and a repeated strip would use the same pairs. There are only two orientations.

Thus \(n\ge6\) for planes. At a full rational cube point, \(n=6\) can only be the four-cell rectangle group. In that case the six lines are the common rectangle scale \(\lambda=0\), two lines \(X=0,X+d\lambda=0\), two \(Y=0,Y+e\lambda=0\), and \(X+Y-a\lambda=0\), with \(a,d,e>0\). The only triple intersections are the two at \(\lambda=0\). Their coefficients in (1) are both \(+1\), and the strict scale line also has coefficient \(+1\). Together they give the total pullback of that line, so the comparison is \(4h+O_T(1)\). The lower counts are sharp in the positive distinct real chamber, by imposing a single pair ratio and by fixing the four ratios of a rectangle respectively.

A plane with exactly one triple group has \(n=7\) and also satisfies the comparison with \(4h-O_T(1)\) on rational cube grids. At a flat where that triple vanishes, \(m_F-n_F\ge2\) compensates any rank loss. Off the group divisor the three forms on the ambient zero flat cannot pair up to sign, since their ratios at the physical cube point are distinct positive cubes. If those three contracted graph edges are dependent, they form a triangle. Its signed relation, evaluated on the fixed group ratios, gives a sum of three nonzero signed cubes equal to zero, excluded by positivity and Fermat. Thus the group annihilator has trivial intersection with the ambient span at every other flat. The remaining cases \(n=7\) with two pairs, \(n=8\), and \(n=9\) are not settled just by the counts. [Strip arithmetic and exact examples in Lean](../lean/WholeSquareArrangementLinear.lean)

## A seven-line plane with one uncompensated loss

For \(\rho=8\) use the plane
\[
 y=\begin{pmatrix}
 A&A+D&\rho X\\
 A+\rho D&A+(\rho+1)D&\rho(X+D)\\
 X&X+D&(\rho+1)X-A
 \end{pmatrix}.
 \tag{2}
\]
It is additive and has positive distinct sorted entries, for example at \((A,D,X)=(1,2,20)\). Its two collapsed pairs have cube ratio \(8\). Denote the intersection \(A=D=0\) by \(F\). The four northwest singleton lines meet there, with \(m_F=n_F=4\), \(r_F=2\), and \(\rho_F=3\). Thus (1) has a loss of one at \(F\).

There is no other net correction in (1). The lines \(X,X+D\) meet at a double point whose four ambient cells form a forest, so their two duplicate contributions cancel the rank drop of two. The last line \((\rho+1)X-A\) meets \(X=0\) at a triple point also on \(A=0\), and meets \(X+D=0\) at a triple point also on \(A+(\rho+1)D=0\). In each case the four ambient cells form a rectangle. Its ambient correction \(1\) cancels the restricted correction \(1\). The other intersections are double points, with at most three ambient cells unless already listed. The finite certificate checks all 21 line pairs. Thus
\[
 K_Y+D_Y+C_Y\sim 4H-E_F,\qquad
 h_{K_Y+D_Y}+B=3h+h([A:D])+O(1).
 \tag{3}
\]
Here \(h_{E_F}=h-h([A:D])+O(1)\) by the projection ideal of \(F\); both \([A:D:X]\) and its value table use the same hyperplane height up to bounded terms. With fixed \(A,D>0\), letting \(X\) grow sends the height ratio in (3) to \(3\). The positive distinct sorted inequalities hold for all sufficiently large \(X\). Merely knowing this real incidence type and cube ratios of the duplicate pairs therefore cannot recover \(7/2+\delta\).

The type is compatible with full local cube conditions. At \((1,0,1)\) every value equals \(1\) or \(8\). Nonzero cubes are open in every \(\mathbb Q_p\), so any finite list of local tests can be retained by taking \(D>0\) a sufficiently divisible fixed integer and \(X\to\infty\) in the progression \(X\equiv1\) to sufficient precision. This is a sequence of positive distinct rational value tables with full lifts at the specified places, with the same slope \(3\) in (3). It does not construct an unbounded family of rational cube grids.

**All nine rational cubes on this fixed plane.** Their existence is a separate finite rational-point problem. Divide by the nonzero cube \(A\). First \(D/A>0\) must give three rational cubes \(1+D/A,1+8D/A,1+9D/A\). The three distinct simple zeros and the common pole give a connected degree-\(27\) cube cover of the projective line, with inertia three at four points and genus ten. For each such ratio, \(X/A\) must make \(X/A,\ X/A+D/A,\ 9X/A-1\) cubes. Again the three simple zeros are distinct and the common pole gives the fourth branch point, yielding the same genus. Conversely these two tests give all nine cubes, with the explicit ordering and distinctness checks on (2). Faltings gives qualitative finiteness for this plane. It does not decide whether a positive distinct point exists or give an effective enumeration. The real and finite-place sequences cannot be promoted to counterexamples on the globally cubical locus. On this fixed plane its unknown finite set can be absorbed into an unspecified additive constant in the height comparison. [Lean incidence certificate](../lean/WholeSquareArrangementLinear.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

## Conditional scope and the nonlinear step

Where the lower comparison in (1) has coefficient strictly greater than \(7/2\), truncated Vojta on the restricted resolution gives bounded height outside its own proper exceptional locus. The exceptional set and constants are unspecified. This yields conditional nondensity on those sections, with neither effective bounds nor a deduction that their lower-dimensional exceptions are empty. The example (2) blocks automatic inheritance of the proposed comparison; a different arithmetic upper budget using the restricted incidence might still give a positive comparison there or on other strata.

For a nonlinear exceptional component one needs the reduced pulled-back boundary and its multiplicities on a resolution, and a new height comparison controlling the discrepancies and the canonical contribution. Linear incidence alone does not determine the orders of those nonlinear contacts. A hereditary comparison with the ambient \(7/2\) budget, or a stronger budget adapted to each component, would allow a dimension descent under the corresponding truncated conjectures. Effective finiteness also requires effective constants and effective treatment of the exceptional sets.

Quang's theorem for arbitrary hypersurfaces allows the family to be restricted, but its fixed-\(S\) proximity inequality still does not supply the desired truncated count. Wei's recent Campana result uses \(n+3\) hyperplanes in general position and multiplicity two, so it leaves the concurrent, cubical sections untreated. Grieve's 2026 admissible-pair result gives equivalences between conjectural inequalities and non-density consequences under additional hypotheses. It does not give the needed unconditional hereditary height bound. [Quang, Theorem 1.5](https://arxiv.org/html/2012.07204v2#S1) · [Wei, Theorem 1.2](https://arxiv.org/html/2610.05032v1) · [Grieve, Theorems 1.4 and 1.7](https://arxiv.org/html/2609.36300v1)

Lean checks the additive plane, its seven distinct forms, its physical real-value example, all point corrections, and the strip cube-ratio obstruction. The graph classification, resolution and global height identities, local lifting and genus arguments are written. [Lean](../lean/WholeSquareArrangementLinear.lean) · [Pinned audit](../evidence/WholeSquareArrangementLinear.kernel.log)
