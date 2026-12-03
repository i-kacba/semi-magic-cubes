# Real and finite costs on Heron height cycles

Let \(x_{ij}>0\) be the roots of a semi-magic table, \(Z=\max x_{ij}\), and \(P_i\) the product of the four roots in rectangle \(i\). Use omitted-row and omitted-column order for the marks. The common signed Heron discriminant \(D\ne0\) and traces \(t_i\) obey \(t_i^2-D=4P_i^3\). On the fixed cubic put
\[
  v_i=\frac{t_i/\sqrt D-1}{2},\qquad Q_i=v_i(v_i+1)=P_i^3/D,\qquad
  H_i=\frac{h(v_i)+h(v_i+1)}2 .
\]
Simultaneous conjugation \(v\mapsto-1-v\) commutes with the packet completion, so the existing height propagation applies to \(H_i\). For nonsquare \(D\) the two ordinates have equal absolute height. For square \(D\) this convention averages the two rational signs. It changes either rational branch height by at most \(\frac12\log2\). At every finite place the two positive ordinate logarithms agree. [Fixed-cubic height propagation and inverse](WholeSquareHeronFixedHeightCycle.md)

## The two conjugate factors

Set \(r_i=P_i^3/|D|\) and let \(a_i\) be the archimedean part of \(H_i\).

- If \(D<0\), the ordinates are \((-1\pm \mathrm i\,t_i/\sqrt{|D|})/2\). Both absolute values are \(\sqrt{r_i}\), hence \(a_i=\frac12\log^+r_i\). Here \(r_i\ge1/4\), with equality at \(t_i=0\). The cost is zero throughout \(1/4\le r_i\le1\).
- If \(D>0\), set \(u_i=\sqrt{1+4r_i}=|t_i|/\sqrt D\). The magnitudes are \((u_i-1)/2\) and \((u_i+1)/2\), with their order determined by the sign of \(t_i/\sqrt D\). The exact cost is
  \[
    2a_i=
    \begin{cases}
       \log((u_i+1)/2), & 0\le r_i\le2,\\
       \log r_i, & r_i\ge2.
    \end{cases}
  \]
  The excess over \(\log^+r_i\) is nonnegative and at most \(\log2\). At \(r_i\to0\) the ordinates approach \(0,-1\). At a nonzero-cell real boundary with \(D\to0\), all \(r_i\) diverge and both signs have \(2a_i=\log r_i\) eventually. [Positive distinct smooth boundary](WholeSquareHeronBoundary.md)

## A cycle forces all nine real products to be large relative to \(D\)

If the edges with \(a_i\ge M\) contain a rectangle or a six-cycle and \(M\ge\frac12\log2\), then
\[
 |D|\le
 \begin{cases}
 (4-e^{-2M})e^{-2M}\min_i P_i^3,&D<0,\\
 (4+e^{-2M})e^{-2M}\min_i P_i^3,&D>0.
 \end{cases}                                                     \tag{1}
\]
If (1) fails, the archimedean high-cost graph is a forest. Extending it to a spanning tree leaves four complementary marks with \(a_i<M\).

For \(D>0\) set \(z_i=\log((t_i+\sqrt D)/(t_i-\sqrt D))\). Each of the six Cayley products is one, so every line of \(z\) sums to zero. A packet with sides \(\sqrt A,\sqrt B,\sqrt C\), where \(A,B,C\) are the cubes of the three pair products, has one side greater than the sum of the others. Indeed if \(\sqrt C\) is largest then the second factor of \(D=(C-(\sqrt A+\sqrt B)^2)(C-(\sqrt A-\sqrt B)^2)\) is positive. Exactly the trace opposite the largest side is negative. The negative positions form a permutation. Relabel it to the diagonal and put \(q_i=|z_i|\). Each diagonal of \(q\) equals the sum of its two off-diagonals on both its row and its column. Moreover
\[
  r_i=\frac1{4\sinh^2(q_i/2)},\qquad
  a_i\ge M\quad\Longleftrightarrow\quad q_i\le\eta=2\operatorname{arsinh}\!\left(\frac{e^{-M}}2\right).
\]

In any nonnegative array with these diagonal balances, a cycle of edges \(q_i\le\eta\) forces every \(q_i\le2\eta\). If none of the diagonals is small, the cycle must be the six off-diagonals. If a diagonal is small, its entire row and column are small. A cycle contains an edge outside that cross. By simultaneous relabelling take the small diagonal to be \(q_{00}\). If the extra edge is a diagonal, its cross is small as well, and the remaining diagonal is at most \(2\eta\). If the extra edge is \(q_{12}\), balance gives \(q_{10}+q_{12}=q_{01}+q_{21}\), so \(q_{21}\le2\eta\) and \(q_{22}=q_{20}+q_{21}\le q_{20}+q_{10}+q_{12}\le2\eta\). It also gives \(q_{11}=q_{10}+q_{12}\le2\eta\). The case \(q_{21}\) follows by transposition. It follows that \(1/r_i\le4\sinh^2\eta=(4+e^{-2M})e^{-2M}\). [Cayley packet identities](WholeSquareHeronHabegger.md#cayley-torus-and-quotient-rank)

For \(D<0\), the six packets are triangles. The angles \(\theta_i\in(0,\pi)\) measured opposite their trace satisfy \(t_i/\sqrt{|D|}=\cot\theta_i\), and every row and column of \(\theta\) sums to \(\pi\). Now \(r_i=1/(4\sin^2\theta_i)\), so a costly edge has defect \(\min(\theta_i,\pi-\theta_i)\le\eta=\arcsin(e^{-M}/2)\). A cycle touches at least two rows each with at least two such edges. Each row has an angle at least \(\pi-2\eta\). These angles lie in different columns because \(5\eta<\pi\). Relabel the two heavy angles to positions \(00,11\). The third diagonal angle is at least \(\pi-4\eta\), since the combined mass outside the heavy entries of the first two columns is at most \(4\eta\). All off-diagonal angles are at most \(4\eta\). Subtracting \(\pi\) on the diagonal gives zero marginals. On a diagonal only the upper end \(\pi-\theta_i\) can be within \(\eta\), and off the diagonal only \(\theta_i\) can. Thus the original costly cycle is a \(q_i\le\eta\) cycle in the absolute centered table. The diagonal-balance argument bounds every defect by \(2\eta\), giving \(1/r_i\le 4\sin^2(2\eta)=(4-e^{-2M})e^{-2M}\). [Cycle and angle lemmas in Lean](../lean/WholeSquareHeronRealCycle.lean)

## Combined bound and the remaining condition

For positive primitive integer roots put \(b=\log|D|\), \(s_i=\log P_i\), and \(g_i=\log\gcd(P_i^3,|D|)\). The finite contribution to \(H_i\) is \(F_i=(b-g_i)/2\): a negative valuation of \(Q_i=v_i(v_i+1)\) is twice the valuation of \(v_i\), and a nonnegative valuation gives no positive ordinate logarithm. This identity includes the prime 2. In particular
\[
             2H_i=\max(b,3s_i)-g_i+\varepsilon_i,\qquad
             0\le\varepsilon_i\le\log2
\]
with \(\varepsilon_i=0\) for \(D<0\).

For a cycle \(C\), put \(g_C=\min_{i\in C}g_i\), \(F_C=(b-g_C)/2\), and \(s_*=\min_i s_i\) over all nine marks. If every \(H_i>M\) on \(C\), and \(M-F_C\ge(\log2)/2\), then (1) at \(M-F_C\) gives
\[
                  2M+g_C\le 3s_*+\log 5.                            \tag{2}
\]
Without any threshold assumption one has
\[
                  2\min_{i\in C} H_i
                  \le \max(b,3s_*)-g_C+\log 5 .                     \tag{3}
\]
Indeed pick a minimum-archimedean edge of \(C\). Below the arch threshold its doubled cost is at most \(b-g_C+\log2\). Above the threshold apply (1) at that minimum archimedean cost. Equation (3) lowers the cost of one edge of each cycle when the smallest real product is small and the cycle has sufficient common gcd depth. At a fixed \(M\), (2) also gives the dichotomy that every cycle of \(H_i>M\) either has \(F_C>M-(\log2)/2\) or satisfies (2).

The strongest subtraction from the same projective inverse uses both the exact finite credit \(\Delta_f=\sum_p\Delta_p\) and the archimedean credit
\[
 \Delta_\infty=2\sum_i a_i-\max_e\sum_{i\in S_e}\log r_i\ \ge0 .
\]
Here \(S_e\) is the inverse mask of five positions. The exact height identity gives
\[
            6\log Z+\Delta_f+\Delta_\infty=2\sum_i H_i .
\]
For a tree-complement mask of completion cost \(T\in\{16,18\}\), the budget from this comparison is \((6\log Z+\Delta_f+\Delta_\infty)/(2T)=\sum_i H_i/T\), up to a bounded propagation constant. When \(M=(1/6-\epsilon)\log Z\) with \(0<\epsilon<1/6\), a purely archimedean costly cycle implies \(|D|\le5 Z^{35/3+2\epsilon}\) for \(M\ge(\log2)/2\). The finite contribution can instead dominate at every edge. Since \(P_i\le Z^4\) and \(|D|\le3Z^{12}\), one has \(\sum_i H_i\le54\log Z+O(1)\). Thus if \(b-\max_i g_i>(27/4+\epsilon)\log Z\), every edge is above the best credited budget for sufficiently large \(Z\), entirely from the finite contribution. The latter is a conditional obstruction on a physical grid. [Projective identity and finite credit](WholeSquareHeronFixedHeightCycle.md#finite-place-subtraction)

## A primitive algebraic counterprofile after both credits

Take \(h=1\) or \(-1\), and start from the orthogonal-squares boundary table of sum \(14641\). For positive integers \(n\), multiply its value entries by \(n\) and make the \(2\times2\) change
\[
 m(n,h)=
 \begin{pmatrix}
 12321n&16n&2304n\\
 1296n&7569n+h&5776n-h\\
 1024n&7056n-h&6561n+h
 \end{pmatrix}.
\]
It has positive distinct values for sufficiently large \(n\), preserves all six sums, and has joint integer gcd one. Indeed \(12321n-770(16n)=n\), and \(7569n+h\) is coprime to \(n\). Its nine positive algebraic cube roots give the six Heron identities and satisfy the projective primitivity identity. The discriminant is
\[
 D=n^2(h\alpha n+\beta),\qquad
 \alpha=2(12321\cdot1296+16\cdot7569-2304\cdot5776)2320-4\cdot12321\cdot1296\cdot16>0,
 \qquad \beta=2320^2.
\]
Thus the same construction tests either sign. No member of the progression below has all rational roots.

Write \(L=h\alpha n+\beta\). Let the exceptional set consist of primes dividing 2, the seed entries, \(\beta\), or any of the four nonzero resultants \(c\beta-\sigma\alpha\) of \(L\) with \(cn+\sigma h\). At those finitely many primes impose \(n\equiv2\) to exponents larger than the fixed valuations at \(n=2\) of \(n,L\) and all four changed entries. This keeps those depth vectors bounded and gives \(n\equiv2\bmod4\). In particular \(m_{00}\) has 2-adic valuation one, so its root is irrational. Outside this set the contributions are as follows.

- At \(p\mid n\), with \(k=v_p(n)\), the five unchanged roots in the row-column cross have normalized depth \(k/3\), and the other roots are units. Here \(v_p(D)=2k\). Only the rectangle omitting row and column 0 has a positive doubled-ordinate deficit, equal to \(2k\). Its place gives credit \(2k\log p\).
- At \(p\mid L\), all roots are units and the credit is \(4v_p(L)\log p\).
- At the other good primes \(p\nmid D\) the credit is six times the total root depth. Only the four changed linear factors contribute there.

These valuations are absolute valuations scaled to \(v_p(p)=1\) in the common number field. The weights above each prime sum to one. The inverse projectivizes to the vector of the squared integer values \(m_{ij}^2\), so its projective height remains \(6\log Z\) on this family. Because the four changed linear factors, \(n\), and \(|L|\) all grow as positive constant multiples of \(n\), the exact finite credit is \((2+4+8)\log n+O(1)\). Also \(r_i\asymp n\) for every \(i\). Since the inverse uses five marks, \(\Delta_\infty=(9-5)\log n+O(1)\). Therefore
\[
 \log Z=\tfrac13\log n+O(1),\qquad
 \frac{6\log Z+\Delta_f+\Delta_\infty}{2T}\le\tfrac58\log n+O(1).
\]
The all-unit rectangle at the primes of \(n\) has \(H_i=2\log n+O(1)\), and each of the other eight has \(H_i=\log n+O(1)\). All nine edges are above even the best credited budget. A uniform cheap-cycle argument from the six real identities, primitive integer values and the exact placewise ledger therefore fails on the algebraic-root relaxation, on both signs of \(D\). The simultaneous rational cube condition on the nine values remains essential for this route. [Boundary seed](WholeSquareHeronBoundary.md) · [Polynomial and cross-depth checks in Lean](../lean/WholeSquareHeronRealCycle.lean)

The pinned Lean audit covers the conjugate magnitude algebra, all binary cycle masks, propagation of small signs and centered angles, the finite-cost inequality, the value-table polynomial and primitivity, the cross-depth ledger and the rational budget constants. Trigonometric conversion, permutation matching, product formula and CRT asymptotics are written arguments. [Pinned audit](../evidence/WholeSquareHeronRealCycle.kernel.log)
