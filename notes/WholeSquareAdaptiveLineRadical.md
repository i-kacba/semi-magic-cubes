# Adaptive line contents and the size of the effective S-integral bound

For a sorted primitive grid of nine distinct positive integral cube roots let \(Z\) be the maximum root. On a marked line write \(d\) for the full root content, \(X\) for its largest root after division by \(d\), and \(Q=\operatorname{rad}(d)\). All six choices are allowed. The explicit two-shift estimate gives
\[
B(X,Q)=X^2 3^N,\qquad
N=(18s)^{10206s} Q^{243} X^{11664},\qquad s=1+\omega(Q),\qquad Z<B(X,Q).
\]
Specializing to the exact radical keeps every denominator prime, and the bound has no restriction on the depths of those primes. The denominator estimate from Bérczes–Evertse–Győry is the explicit premise `BEGDenominator` in Lean. [Two-shift specialization](WholeSquareTwoShiftEffectivity.md) · [Theorem 2.1, equation (2.4)](https://arxiv.org/html/1301.7168v1#S2)

## What would absorb the bound

The chosen line and its radical can vary with the grid. A single uniform \(C\) and a per-grid choice with \(B(X,Q)^2\le CZ\) would give \(Z<C\). The checked sufficient comparison \(3^{4N}\le CZ\) uses \(X^2\le3^N\). The exact squared comparison requires
\[
2N\log 3+4\log X\le \log Z+\log C.
\]
It therefore asks for the **whole** \(N\) to be logarithmic in \(Z\), including the cardinality term. In particular \(Q^{243}X^{11664}=O(\log Z)\) would be necessary for this comparison. A polynomial relation between \(Q\) and \(X\) alone still leaves an explicit bound in \(X\), with \(X\) varying across the grids. [Actual and simplified adaptive cutoffs](../lean/WholeSquareAdaptiveLineRadical.lean)

A sufficient comparison can also be expressed using just the radical and line height. Since the \(s-1\) primes of \(Q\) are distinct, \(Q\ge s!\) and \(Q\ge2^{s-1}\). The elementary bound \(s^s\le e^s s!\) gives \((18s)^s\le64Q^7\), hence \(N\le64^{10206}Q^{71685}X^{11664}\). Substituting this expression for \(N\) in \(3^{4N}\le CZ\) gives a sufficient adaptive condition with no cardinality parameter. It is a written numerical majorant of the checked cutoff.

Using the exact coefficient height of the chosen monic cubic \(T(T+H)(T+K)\) retains the same obstruction in kind. Its coefficient \(H+K\) exceeds \(K>X^2\) by cube-gap spacing. The factor \(\exp(1944\widehat h)\) in (2.4) therefore exceeds \(X^{3888}\), even before the support and cardinality factors. This comparison concerns the displayed cubic and its coefficient-height estimate. [Cube-gap spacing](../lean/AxialGapSearch.lean) · [BEG estimate](https://arxiv.org/html/1301.7168v1#S2)

## What the exact contents give

Let \(c_i,e_j\) be the full row and column contents, with normalized heights \(X_i,Y_j\). The crossed factorization gives \(e_j\mid g_{ij}/c_i\) and \(c_i\mid g_{ij}/e_j\), hence \(e_j\le X_i\) and \(c_i\le Y_j\). Compare the largest contents on the two axes. On the axis with the smaller maximum, **every** line satisfies \(d\le X\) and consequently \(Q\le X\). This genuine adaptive bound is too large for the BEG comparison on any of those lines.

Indeed the exact reconstruction gives \(Z^2<(dX)^3\) for every line. If \(d^2\le Z\), then \(Z<X^6\). In particular this applies whenever \(d\le X\), since \(dX\) is a cell root and is at most \(Z\). Since \(N\ge X^{11664}\), every one of those choices has \(N>Z^{1944}\). Crossed coprimality gives \(c_i e_j\le Z\), and the crossed height inequality gives \(Z\le X_iY_j\) for every crossing. At most one orientation can have a line with \(d>\sqrt Z\), and at most one can have a line with \(X<\sqrt Z\). [Crossed content and height](../lean/WholeSquarePhysicalScale.lean) · [Height and exponent floors](../lean/WholeSquareAdaptiveLineRadical.lean)

More generally, if \(d\le Q^k\) for a fixed \(k\ge1\), then \(Z^{162}<N^k\). This follows from \(Z^2<(dX)^3\le(XQ)^{3k}\) and \(N\ge(XQ)^{243}\). Thus bounded prime-power depth, including squarefree content, keeps the displayed BEG upper bound supercritical at large height. Any successful logarithmic comparison would instead need
\[
X=O((\log Z)^{1/11664}),\qquad Q=O((\log Z)^{1/243}),\qquad
d \gg Z^{2/3}/(\log Z)^{1/11664}.
\]
The full split part must also be large by the earlier inequality \(Z<3X^2J^2\). The uniform estimate selecting a line with this combination of properties is open. [Bounded-depth barrier](../lean/WholeSquareAdaptiveLineRadical.lean) · [Full split part](WholeSquareOneLineHeight.md)

## Controls for the support and for the ninth equation

The exact content identities themselves permit six unrelated prime supports. For a table \(g_{ij}=u_i v_j\) with both three-entry gcds one, the full contents are exactly \(u_i,v_j\), and the row and column normalized heights are \(\max v,\max u\). Taking six distinct comparable large primes makes every radical large, with linear size in the corresponding normalized height. This is a control for the content identities. The cube-additive identities would impose separate constraints on this table. [Exact product-table contents](../lean/WholeSquareAdaptiveLineRadical.lean)

The same obstruction to a fixed support persists in an additive integer **value** model with all nine roots at the six assigned places. Choose distinct primes \(p_0<p_1<p_2\) and \(q_0<q_1<q_2\) outside any proposed finite support. Set
\[
u=(p_0,p_1,p_2(p_1^3-p_0^3)),\qquad v=(q_0,q_1,q_2),
\]
taking the \(q_j\) outside the factors of all \(u_i\). Put \(R=M(\prod v_j)^2,\ C=(\prod u_i)^2\), with \(M\) coprime to \(C\) and large enough that successive row spans exceed the column span. Take the positive additive values \(V_{ij}=(R u_i)^3+(C v_j)^3\). Their gcd is one. A prime of \(R\) cannot divide every \(V_{ij}\) because the \(v_j\) have gcd one and \(C\) is a unit there. At any other prime, a common divisor would divide both \(u_1^3-u_0^3\) and \(u_2^3-u_0^3\), which are coprime by the choice of \(u_2\).

At \(p_i\) the first summand has strictly smaller valuation in every cell, and at \(q_j\) the second summand does. The local domination lemma yields all nine cube roots with the lower valuation. Hence each row or column cube content, defined as the largest \(d\) with \(d^3\) dividing its three integer values, carries its assigned prime. Cross contents are coprime because a shared prime would propagate across the whole additive table.

An arbitrary additional finite list of test primes can be included. Choose the six assigned primes outside that list, and make \(M\) divisible by the test primes not dividing \(C\). At such a prime the second summand is a unit. At a test prime dividing \(C\), \(R\) is a unit and \(v_p(C)\ge2v_p(u_i)\) with \(v_p(C)>0\), so the first summand has strictly smaller valuation. This construction supplies distinct positive integer values with simultaneous cubeness at the prescribed finite set of places. [Checked local domination lemma](../lean/WholeSquareAdaptiveLineRadical.lean)

The known centre-missing eight-cube family identifies the exact extra equation in a genuine partial grid. In the fixed-corner chart the perimeter roots are
\[
\begin{pmatrix}
D&P&10D\\
H&*&K\\
9D&R&12D
\end{pmatrix},
\quad K^3-H^3=999D^3,\quad R^3-P^3=728D^3 .
\]
The missing equation is \(g_{11}^3=H^3+P^3-D^3\). For an outer marked line it is one of the cubic equations on the middle translate. For a middle marked line it belongs to the marked primitive triple itself. Even with the centre replaced by its integer value, the largest cubed divisor of each middle line has bounded content. Indeed minimal denominator clearing means that for a prime of \(D\), at least one of \(H,P\) is a unit. If \(d^3\) divides \(H^3,K^3,H^3+P^3-D^3\), then \(d\) is coprime to \(D\), so \(d^3\mid999\) and \(d\le3\). Transposing gives a middle-column bound of 2.

On the balanced subfamily in the existing construction, every line, with the cube-content convention at the two incomplete lines, has \(X\gg_\epsilon Z^{1/2-\epsilon}\). Thus the entire adaptive minimum of the six BEG expressions still exceeds every fixed power of \(Z\) eventually on this partial family, even if the radical term is replaced by 1. This is the obstruction carried by the \(X^{11664}\) term itself. A bound for full grids must use the centre cubic equation or a consequence of simultaneous rational lifting to force a much smaller normalized line or the full logarithmic comparison. [Balanced eight-cube family](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large) · [Middle content lemma](../lean/WholeSquareAdaptiveLineRadical.lean)

The Lean file checks the adaptive cutoff, the exact-content inequalities, the exponent barriers and the indicated arithmetic and local lemmas. The size analysis of the eight-cube family and the construction of the additive value controls are written arguments. [Pinned check](../evidence/WholeSquareAdaptiveLineRadical.kernel.log)
