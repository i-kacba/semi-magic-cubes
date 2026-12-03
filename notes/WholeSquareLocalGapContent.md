# Local gcds on all nine cube rectangles

For every sorted additive \(3\times3\) grid of integral roots and every choice of rows \(i<k\) and columns \(j<l\), set \((a,b,c,d)=(g_{ij},g_{il},g_{kj},g_{kl})\). Its mixed root difference is \(m=b+c-a-d\). Put \(r=\gcd(a,b,c,d)>0\) and \((A,B,C,D)=(a,b,c,d)/r\). Define the two positive **reduced cube gaps** and their common inert part by
\[
H=B^3-A^3,\quad V=C^3-A^3,\quad G=\gcd(H,V),\qquad
q=\prod_{\substack{p\mid G\\p\equiv2\pmod3}}p^{v_p(G)}.
\]
Both products in this note run over primes and take value one on empty support. Then
\[
                     r q^2\mid m,\qquad 0<r q^2\le m .
\]
The three row pairs and three column pairs give nine applications. Each uses its own four-root gcd and its own \(G\). The theorem assumes no primitivity of the whole grid. In Lean, `grid_rectangle` takes exactly \(\mathtt{SortedRootGrid}\ g\), \(i<k\), and \(j<l\). That predicate includes injectivity of the nine entries, positivity, strict increase on both axes and additivity of the cubes. [Checked theorems](../lean/WholeSquareLocalGapContent.lean) · [Grid definition](../lean/ResearchClaims.lean)

## Stronger divisor

For the same rectangle, put
\[
   P=\prod_{\substack{p\mid G\\p\equiv2\pmod3}} p^{v_p(H)+v_p(V)}.
\]
The theorem also gives \(r\,\operatorname{lcm}(6,P)\mid m\) and \(r\,\operatorname{lcm}(6,P)\le m\). This preserves the larger of the two valuations when they differ because \(v_p(H)+v_p(V)\ge 2v_p(G)\). In particular, when \(G=1\) the formula still gives \(6r\mid m\).

The two divisibility theorems hold already for every integer quadruple with \(a>0\) and \(a^3+d^3=b^3+c^3\). For degenerate gaps Lean uses its finite prime-factor set for zero (empty) and its valuation convention \(v_p(0)=0\). Ordering enters the size bounds through \(a<b,c\), which implies \(m>0\). For any prime dividing both reduced gaps, if \(A\) vanishes modulo that prime then \(B,C,D\) do too. This contradicts division by the four-root gcd. The cube equation gives the same unit condition for \(D\). At an inert prime the existing mixed-difference lemma now supplies the full exponent \(v_p(H)+v_p(V)\). Coprimality combines the contributions at distinct primes. The reduced mixed difference is a multiple of six, and multiplication by \(r\) recovers the original mixed difference. [Mixed-divisibility lemma](../lean/MixedGapObstruction.lean) · [Prime division of cubes](../lean/RationalGapDenominator.lean) · [Positivity and universal factor six](../lean/CubeRectangle.lean)

## Whole-grid bound

Let \(r_{ij},q_{ij},P_{ij}\) denote these quantities for the four elementary rectangles with northwest corners \((i,j)\), \(0\le i,j<2\). The kernel proves both
\[
\begin{aligned}
 \sum_{i,j<2} r_{ij}q_{ij}^2
   &\le g_{02}+g_{20}-g_{00}-g_{22},\\
 \sum_{i,j<2} r_{ij}\operatorname{lcm}(6,P_{ij})
   &\le g_{02}+g_{20}-g_{00}-g_{22},\\
 g_{02}+g_{20}-g_{00}-g_{22}
   &<\min(g_{02}-g_{00},g_{20}-g_{00}).
\end{aligned}
\]
The middle roots cancel exactly on summing the mixed differences. The last line uses strict increase along the two far edges. The earlier global estimate uses one integer dividing all four grid offsets. These inequalities allow a different integer from each normalized rectangle. [Earlier common-offset bound](../lean/PrimitiveGapContent.lean)

More generally, choose any finite sequences of rows \(u_0<\cdots<u_n\) and columns \(v_0<\cdots<v_t\) in the grid, with \(n,t\ge1\). Both sums over the induced subrectangles are at most the mixed difference of their outer rectangle, which is strictly smaller than each of its two root spans based at the northwest corner. In Lean, \(\mathtt{partition\_bounds}\) quantifies over maps \(u,v:\mathbb N\to\mathrm{Fin}\,3\) strictly increasing on the indicated steps, with \(u_0<u_n,\ v_0<v_t\). The separate telescoping identity holds for every array \(\mathbb N^2\to\mathbb Z\) and all \(n,t\ge0\). [Partition and four-cell theorems](../lean/WholeSquareLocalGapContent.lean)

These are necessary conditions. To obtain an absolute upper bound on the smallest axial cube gap by this route would require an additional argument forcing the local divisors to outgrow an outer root span for every sufficiently large primitive grid. The bounds above give no such growth rate or numerical cutoff.

The verification machine kernel checked the single-rectangle, nine-rectangle and subdivision theorems under Lean 4.33.1. Each of the six printed axiom declarations contains exactly `propext`, `Classical.choice`, and `Quot.sound`. [Verification log](../evidence/WholeSquareLocalGapContent_kernel.log)
