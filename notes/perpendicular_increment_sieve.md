# Bounded perpendicular root increments at a common corner

The search reports that in a positive distinct additive grid of nine cubes
every corner of every two-by-two rectangle has an incident root increment
of absolute value greater than 10,000. The Lean target for this numerical
exclusion is `PerpendicularIncrementBound`. The divisor reduction below
has a kernel proof at arbitrary root height. At every corner, `corner_increment` proves that at least one incident root difference exceeds 100 in absolute value. [Kernel certificate](../lean/CornerIncrementCertificate.lean)

The optimized scan at 10,000
and the exclusions of all its completions still need certificates.

Choose two rows and two columns in a sorted additive grid of distinct positive
cubes. Transpose the rectangle if necessary so its roots in reading order are
\(a<b<c<d\). Write them as
\[
  (a,b,c,d)=(a,\ a+u+m,\ a+w+m,\ a+u+w+m),\qquad 0<u<w.
\]
Here \(u=d-c\) and \(w=d-b\) are the upper corner's root increments.
Convexity gives \((b+c-a)^3+a^3>b^3+c^3=d^3+a^3\), so
\(m=b+c-a-d>0\). Cubes agree with their roots modulo six, giving \(6\mid m\).
The four pairs of step magnitudes, listed in horizontal and
vertical order, are \((u+m,w+m),(u+m,w),(u,w+m),(u,w)\).
If any corner has both magnitudes at most \(K\), then \(w\le K\).
This covers both equal-sign and opposite-sign steps.

## Finite enumeration at unrestricted height

The additive identity \(b^3+c^3-a^3-d^3=0\) is
\[
  3ma^2+3(m^2-2uw)a+m^3-3uw(2m+u+w)=0.
\]
Its constant term must be negative. A nonnegative constant term would imply
\(m^2>2uw\), so every term at \(a>0\) would be nonnegative and the
leading term strictly positive. Thus \(m^3<3uw(2m+u+w)\), which implies
\(m<3K\) when \(w\le K\).

Put \(t=m/6\), \(\ell=w-u\), \(z=a+d\), and \(L=d-a\). The
quadratic discriminant is
\(36(u+m)(w+m)uw-3m^4\). In particular
\[
  r^2=(u+m)(w+m)uw-m^4/12,\qquad r=ma+m^2/2-uw.
\]
With \(M=uw+m(u+w)/2\) and \(Q=\ell^2+12t^2\), we have
\[
  M^2-r^2=(m^2/4)Q,\qquad M+r=(m/2)z.
\]
Therefore \(z\) divides \(N=3tQ\) and \(M-r=N/z\). Since
\(L^2=\ell^2+m^2+4M\), the enumeration recovers the span from
\[
  L^2=\ell^2+m^2+mz+2N/z.
\]
It loops over \(1\le t<K/2\) and \(1\le\ell<K\), factors \(3t\) and
\(Q\), and tests the divisors \(z\) of \(N\). An exact square yields
\(u=(L-\ell-m)/2\), \(w=u+\ell\) and \(a=(z-L)/2\). Retain only
positive integral values with \(w\le K\). The modular square test uses
\(64\cdot63\cdot65\). The largest factor input can be bounded before the
scan, allowing an odd-only table of smallest prime factors.

`admissible_iff` proves both directions for the finite parameters, including
the two parity checks needed to recover integer roots. If the two shorter
edges are at most `K`, then `3(a+d) < 2K²+12K`. For a full sorted grid,
two perpendicular root increments of absolute value at most `K` at any
corner imply `27Z⁶ < 4(K(2K²+12K)²)³` for its greatest root `Z`.
Indeed, let `H,V` be the two perpendicular cube gaps, `X` the root in
the last row at the larger column index and `Y` the root in the last
column at the larger row index. The gap identities give `X²<H` and
`Y²<V`. Additivity and positivity give `Z³<X³+Y³`, hence
`Z⁶<2(H³+V³)`. [Lean proofs](../lean/PerpendicularDivisors.lean)

Consequently every counterexample to the 10,000-increment claim has
`Z < 14,557,044,136`. This equivalence is `perpendicular_bound_iff_finite_height`.
At the smaller cutoff 213, `corner_gt_213_of_height` excludes both increments
being at most 213 whenever `Z ≥ 1,000,000`. The exclusion below that height
reported by Morgenstern still needs a kernel proof. [Formal thresholds](../lean/PerpendicularDivisors.lean)

The previous gap check through \(G=10^{13}\) excludes any completed grid with
an additive gap at most \(G\), in either direction. For the smaller
rectangle gap \(H=b^3-a^3\), the step is \(b-a=u+m\) and
\(2b=z+m-\ell\). Hence
\[
  4H<3(u+m)(z+m-\ell)^2.
\]
Also \(z=L+2a\ge \ell+m+4\), and \(mz<4uw+2m(u+w)\) because
\(2N/z>0\). Using \(u\le K-\ell\), \(w\le K\) in these necessary
bounds gives the divisor interval in the code. For each fixed \(t\) the
positivity condition and the interval only get tighter as \(\ell\) grows.
A rectangle is checked against the exact gap threshold after reconstruction.
[Prior gap check](../evidence/minimum-gap-1e13.log) · [Rectangle enumeration](../evidence/perpendicular_increment_sieve.cpp)

For every retained rectangle, let \(A=a^3\) and \(V=c^3-A\). A third
row starts at a positive cube \(R\) with \(R+H\) a cube. A third
column starts at a positive cube \(C\) with \(C+V\) a cube. The ninth
value is \(R+C-A\). The existing divisor enumeration finds every
positive pair at each gap and includes rows or columns anywhere in the
ordering. The completion then checks the ninth value and all nine
distinctness conditions. [Completion](../evidence/perpendicular_increment_sieve.py) ·
[Divisor search](../evidence/bounded_denominators.py) · [Pair identity](../evidence/complete.py)

## Result

At \(K=10000\), the enumeration checked 250,752,093 divisors in the
necessary intervals across 28,930,085 parameter pairs. It yielded 47,842
distinct rectangles with smaller gap above \(10^{13}\). The largest such
smaller gap was 1,121,041,999,059,046,003. Of these rectangles, 4,976 had
a third row and 281 also had a third column. The exact completion found
239 choices of row and column with positive, distinct values in all nine
cells. In all 239 cases the ninth value lay strictly between adjacent
cubes. The rectangle enumeration took 24 seconds using 262 MiB peak
memory, and completion took 2 minutes 10 seconds on the same host.

## Reproduction

From this directory, in Bash:

```bash
set -o pipefail
build_dir=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra perpendicular_increment_sieve.cpp \
  -o "$build_dir/perpendicular_increment_sieve"
"$build_dir/perpendicular_increment_sieve" 80 0 | \
  python3 -B perpendicular_increment_sieve.py 80 --checked-gap 0 --control
"$build_dir/perpendicular_increment_sieve" 10000 | \
  python3 -B perpendicular_increment_sieve.py 10000
```

The small control compares the exact rectangle set against direct quadratic
discriminant enumeration. At \(K=80\) it found 208 rectangles when
\(G=0\) and 138 when \(G=600000\). Both runs found the known rectangle
\((72,115,165,178)\) with two distinct-positive ninth-cell candidates. Both
ninth cells were noncubes.
