# The archimedean cube-weight integral

Use the positive coordinates \(a,p,q,r,s\) in the sorted additive chart.
Put \(u=(0,p,p+q)\), \(w=(0,r,r+s)\) and \(v_{ij}=a+u_i+w_j\).
In Lebesgue measure on these five coordinates, let
\[
I(\epsilon)=
\int_{\substack{1\le v_{22}<8\\a\ge\epsilon\\a,p,q,r,s>0}}
       \prod_{i,j}v_{ij}^{-2/3}\,da\,dp\,dq\,dr\,ds .
\]
The smallest value is \(a\). The derivative of the positive cube-root
map contributes \(v^{-2/3}/3\). For that normalization multiply
every bound below by \(3^{-9}\).
The equalities between distinct cells are a finite union of linear
hyperplanes, so imposing distinct values gives the same integral.

For \(0<\epsilon\le1/2\) one has
\[
 8^{-6}\left\lfloor\log_2(1/\epsilon)\right\rfloor
 \ \le\ I(\epsilon)\ \le\ 3240\log(8/\epsilon)+2430 .
\]
In particular \(I(\epsilon)\asymp\log(1/\epsilon)\) as \(\epsilon\) tends
to zero. Both estimates refer to the smooth continuum weight.

## All ordered sectors

Sort the five coordinates as \(x_1\le\cdots\le x_5\) in each of the
\(5!=120\) sectors. The ties have measure zero. Let \(S_k\) be the
set of the first \(k\) coordinates and \(M_k\) the number of cell
supports contained in it. A support consists of \(a\) together with
one initial segment of the row gaps and one of the column gaps.
Hence \(M_k=0\) if \(a\notin S_k\). Otherwise \(M_k\) is the
product of one plus the length of each available initial segment.
This gives
\[
 M_1\le1,\quad M_2\le2,\quad M_3\le4,\qquad
 M_4=\begin{cases}
 6&x_5=q\text{ or }s,\\
 \le3&\text{otherwise.}
 \end{cases}
\]
For example, the maximum at \(k=3\) is attained when \(a,p,r\)
are the three smallest variables. These support counts cover all
nested vanishing strata of the sector decomposition.

Each \(v_{ij}\) is at least the largest coordinate in its support.
Write \(m_k=M_k-M_{k-1}\), with \(M_0=0,M_5=9\).
The weight is bounded above by \(\prod_k x_k^{-2m_k/3}\).
Put \(z=x_5\) and \(t_k=x_k/x_{k+1}\) for \(1\le k\le4\).
Then \(x_i=z\prod_{k=i}^4t_k\), the absolute Jacobian is
\(z^4\prod_{k=1}^4t_k^{k-1}\), and the majorant times this
Jacobian is
\[
 z^{-2}\prod_{k=1}^4 t_k^{\delta_k-1},
 \qquad \delta_k=k-\tfrac23 M_k .
\]
The largest cell is the sum of the five coordinates, so
\(1/5\le z<8\) on the chart. The first three deficits are bounded
below by \(1/3,2/3,1/3\), giving a joint factor at most \(27/2\).
The radial integral is \(39/8<5\). For a noncritical sector
\(\delta_4\ge2\), giving a final factor at most \(1/2\). For a
critical sector \(\delta_4=0\), and \(a\le x_4\) because \(a\)
is among the first four coordinates. Hence \(t_4=x_4/z\ge\epsilon/8\)
and this factor is at most \(\log(8/\epsilon)\). Enlarging the
integration domain to the corresponding product of intervals proves
the bound. There are \(2\cdot4!=48\) critical sectors and \(72\)
other sectors. The three positive deficits exclude an extra
logarithm even where several ratios tend to zero.

## A lower bound in each dyadic layer

For \(t=2^{-n}\), \(n\ge1\) and \(t\ge\epsilon\), take
\[
 q\in[1,2),\qquad a,p,r,s\in[t,2t).
\]
Here \(1\le v_{22}<2+8t\le6<8\) and \(a\ge\epsilon\).
The six values in the first two rows are at most \(8t\), and
the other three are at most \(8\). The weight is at least
\((8t)^{-4}8^{-2}=8^{-6}t^{-4}\). The box has volume \(t^4\).
The half-open intervals in \(a\) make the boxes disjoint, and the
number of allowed layers is \(\lfloor\log_2(1/\epsilon)\rfloor\).
This proves the lower bound. Interchanging the axes gives the
other critical cusp.

The estimates concern a smooth weight on a real domain. Local
densities at finite primes are separate. A comparison between this
integral and the number of actual primitive integer grids remains
open.

Lean works with the restricted Lebesgue integral of the nonnegative
weight. It proves the dyadic lower bound, including the logarithmic
layer count, and checks the support profiles, sector majorant,
critical cutoff, one-dimensional integrals and finite sector budget.
The multivariable ratio substitution and the product-domain estimate
above supply the explicit transport hypothesis of the upper-bound
theorem. [Lean](../lean/WholeSquareRarityArchimedean.lean) · [Pinned audit](../evidence/WholeSquareRarityArchimedean.kernel.log)
