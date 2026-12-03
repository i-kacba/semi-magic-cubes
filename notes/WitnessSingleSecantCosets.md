# R91 single-secant completion on an adjacent gap

On one oriented rectangle from fixed-sum archive record 43, keep
a horizontal signed secant and choose the transverse pair from a
different Mordell–Weil coset. The 25 words \(R+nP+jQ\) with
\(|n|+|j|\le3\) give three positive distinct-value tables. Each
has eight rational roots, only the prescribed axial secant, and
a forced ninth noncube. All three eight-root supports are absent
from the 4,315-row fixed-sum archive under positive rescaling.
[Exact scan](../evidence/WitnessSingleSecantCosets.scan.jsonl)
· [Finite certificate](../lean/WitnessSingleSecantCosets.lean)

## Search frame and comparison

In additive coordinates the original two rows start
\((a,b)=(1989,6318)\) and \((d,e)=(4485,6942)\).
Take the difference of these points on \(Y^3-X^3=b^3-a^3\)
to get the third row's first pair
\[
 (u,v)=(29784339/1744,\;30263571/1744).
\]
The three marks satisfy \(-P_h+Q_h+R_h=0\). The signed affine
line through \((-b,-a),(d,e),(u,v)\) realizes that relation.

The transverse gap \(D=d^3-a^3=82348059456\) is the gap
between the first two rows, which are adjacent since \(a<d<u\).
The original vertical marks are \(P=(a,d)\) and \(Q=(b,e)\).
The catalogue pair \((32,1004)\) scales by \(13/3\), giving
\(R=(416/3,13052/3)\) on the same curve. At the good prime 19,
the Weierstrass reductions of \(P,Q,R\) are
\((11,13),(6,17),(3,9)\). The two original points have period 9
and their 81 pairwise coefficient residues miss \(R\).
Lean transfers the exclusion to arbitrary integer coefficients.
Every tested word therefore lies outside the subgroup of the
two original marks.

Reductions modulo 5, 11 and 29 also prove that \(P,Q,R\)
are independent. After multiplying the reductions by 3, 6
and 15 respectively, the three lists are \((0,T,T)\),
\((0,T,0)\), and \((T,T,0)\), with \(T\) of order two in
each list. Any integral relation therefore has three even
coefficients. The rational curve has no point of order two,
since \(432D^2\) is a rational noncube. Halving an integral
relation with minimal nonzero coefficient norm gives a
contradiction. [Parity reductions and independence](../lean/WitnessSingleSecantCosetsRank.lean)

R88 opens the transverse gap with a signed secant after translating
a whole half triple. R89 adds donors on the larger **outer** gap of
the R88 tables. This search selects the independent point on an
**adjacent** gap and retains exactly one signed secant. The discovery
lookup excludes the measured cube-class signatures of all 19 R89
bands and the gaps \(4118877,1147627\) of the standard control.
It reads the fixed-sum archive from record 41 onward for rectangles
and indexes all records for donor pairs. A signature hit is followed
by an exact cube-ratio test.
[R88](WitnessTranslatedHalfSecants.md) · [R89](WitnessOuterTwistLattice.md)

The chosen rectangle reduces to the known rectangle
\((51,162;115,178)\). On its reduced transverse gap \(1388224\),
R46 used the two original archived marks in its chord generator.
The novelty here is the donor coset and the three resulting
eight-root supports. The reproducible discovery step stops at
the first qualifying frame. The Lean exclusion scope is the
single explicit frame and its 25 words.
[R46 archive class](../lean/WitnessCubeClassJoinBlock2.lean)

## The single secant and the missing cube

Decode \(R+nP+jQ\) as \((z,w)\). The third column is then
\((z,w,r)\) with \(r^3=W=z^3+u^3-a^3\). The value array
after the semimagic permutation is
\[
\begin{pmatrix}
 w^3 & b^3 & u^3\\
 a^3 & W   & e^3\\
 v^3 & d^3 & z^3
\end{pmatrix}.
\]
The generator checks the transverse gap, all nine positive
distinct values, and \(z>b\). The latter inequality makes the
first two columns adjacent as well. The gap identities give all
six equal sums.

On each of the six axial curves, use the affine collinearity
determinant for the three points. Check the unsigned determinant
and each possible single reflection \((x,y)\mapsto(-y,-x)\).
These cover the signed relations up to global reversal.
The hole root \(r\) occurs at most once in any determinant, so
the determinant has the form \(c+mr\). For any real \(r\)
with \(r^3=W\), this determinant can vanish only if \(c=0\)
when \(m=0\), or \(c^3+m^3W=0\) when \(m\ne0\).
Lean checks the prescribed determinant is zero and excludes
all 23 other cases on every admissible word. Thus a real
completion of any control remains in the single-secant chamber.
[Affine determinant and soundness](../lean/WitnessSingleSecantCosetsGeometry.lean)

The eligible words are \((-1,0),(0,-2),(3,0)\).
For \((-1,0)\) the transverse pair is
\((688272/67,705276/67)\) and the missing value is
\(9663670389066596556804480681/1595378921992192\).
The kernel checks exact rational noncubeness for each of the
three values. The other 22 labels are ineligible.
[Three controls and six-sum totals](../evidence/WitnessSingleSecantCosets.scan.jsonl)

## Reproduction

Run at the pinned checkout in the original environment through the shared slot,
with the fixed-sum archive and R89 gap roster in `src`.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessSingleSecantCosets.py > ../jobs/WitnessSingleSecantCosets.frame.json && python3 -B WitnessSingleSecantCosets.py ../jobs/WitnessSingleSecantCosets.frame.json > ../jobs/WitnessSingleSecantCosets.scan.jsonl'
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessSingleSecantCosetsRank
~~~

[Pins, SHA-256 and Lean axiom audit](../evidence/WitnessSingleSecantCosets.kernel.log)
