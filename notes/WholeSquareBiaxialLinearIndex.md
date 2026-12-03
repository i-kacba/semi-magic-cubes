# The two-axis Eisenstein index at full depth

Let the nine positive, distinct roots be sorted and integral, with additive cubes.
For rational roots use their primitive integral representative. Write the physical
horizontal and vertical gap triples as
\[
(H_0,H_1,H_2)=G_H(a,b,a+b),\qquad
(V_0,V_1,V_2)=G_V(c,d,c+d),
\]
where the displayed orders list the two adjacent gaps before the outer one.
Here \(G_H,G_V\) are the gcds of the adjacent gaps on their respective axes.
The two triples \((a,b,a+b)\), \((c,d,c+d)\) are each pairwise coprime. A prime
can occur once in each triple. This is the cross-axis overlap.
Put \(\Delta_A\) for the product of the three physical gaps on axis \(A\)
and \(\Delta=\Delta_H\Delta_V\).

## From physical gaps to linear factors

For each prime put \(h=v_p(G_H)\), \(v=v_p(G_V)\). There are labels \(j_p,i_p\)
and excesses \(e,f\ge 0\) such that
\[
v_p(H_j)=h+e\,1_{j=j_p},\qquad
v_p(V_i)=v+f\,1_{i=i_p},\qquad
v_p(\Delta)=3h+3v+e+f .
\]
An inactive label has excess zero. The four combinations of active axes give
respectively \(3h+3v\), \(3h+3v+e\), \(3h+3v+f\), and \(3h+3v+e+f\).
Labeling a prime by its pair of active labels, including the inactive symbol,
partitions the primitive support even when both axes contain the same prime.
In particular, fixing the cube class of \(\Delta\) only fixes \(e+f\bmod3\)
outside the class support. The content depths in this formula are full integers.

Use \(\mathcal O=\mathbb Z[\omega]\), with \(\omega^2+\omega+1=0\). For any
of the nine edges on one axis, write its sorted endpoints as \(x<y\) and
its physical gap as \(B=y^3-x^3\). Set \(t=\gcd(x,y)\) and
\(x'=x/t,\ y'=y/t\). At \(p\) first remove \(m=v_p(t)\) from each of
the three linear factors. Then
\[
 B=t^3 (y'-x')(y'-\omega x')(y'-\omega^2 x') .
\]
The following depths refer to the normalized factors.

- At a split \(p\), choose a prime \(\mathfrak p\mid p\). If the gap has
  depth \(3m+s\) with \(s>0\), exactly one of the three factors at
  \(\mathfrak p\) carries depth \(s\). The normalized endpoints must
  be units modulo \(p\), and their ratio selects the unique phase.
  At \(\bar{\mathfrak p}\) the phase is negated. At \(s=0\) all three
  factors are units. Thus changing phases can route the depth to different
  linear factors or conjugate places. The full depth of each occurrence is
  retained.
- At an inert \(p\), the nonreal factors of the normalized edge are units.
  Their vanishing in the quadratic residue field would make both normalized
  endpoints zero. The entire excess \(v_p(B)-3m\) lies in \(y'-x'\).
- At \(3\), use \(\lambda=1-\omega\), with \(v_\lambda(3)=2\).
  The nonreal factors each have depth one if \(x'\equiv y'\ne0\bmod3\)
  and depth zero otherwise. In the first case
  \(y'-\omega x'=(y'-x')+\lambda x'\) has one summand of depth at least two
  and one of depth one. The rational excess is \(v_3(y'-x')+1\)
  in that case, and zero otherwise.

For axis \(A\) let \(C_A=\prod t\), \(J'_A=\prod(y'-x')\),
\(L'_A=\prod(y'-\omega x')\), where each product uses all nine edges
on that axis. Each physical gap occurs on three edges. Therefore
\[
 \Delta_A^3=C_A^3 J'_A N(L'_A).
\]
In particular \(C_A\mid\Delta_A\). The unnormalized versions
\(J_A=C_AJ'_A\) and \(L_A=C_AL'_A\) satisfy
\(\Delta_A^3=J_A N(L_A)\).
[Linear factorization and physical gap depths](../lean/WholeSquareBiaxialLinearIndex.lean)

## Exact joint index and the norm classes

Write \(L'_HL'_V=qW\) with \(q>0\) the gcd of the two Eisenstein coordinates
of the product and \(W\) primitive in those coordinates. At a split prime
write
\[
a_A=v_{\mathfrak p}(L'_A),\quad b_A=v_{\bar{\mathfrak p}}(L'_A),\quad
d_A=a_A-b_A\qquad (A=H,V).
\]
The simultaneous congruences with depths \(a_H+a_V,b_H+b_V\) define a lattice of
index \(p^{a_H+a_V+b_H+b_V}\) in \(\mathcal O\). Indeed, modulo the larger power
the two evaluations on the coefficient pair are independent. The determinant
of the evaluation map is a unit since the two roots differ by a unit,
as \((\omega-\omega^2)^2=-3\). Reduction to the two requested precisions
is surjective. At different rational primes the congruences combine by
the Chinese remainder theorem, so their indices multiply. Imposing both
conjugates at the same depth \(n\) gives the rational ideal \(p^n\mathcal O\)
of index \(p^{2n}\).

The common rational depth and the remaining oriented norm depth are exactly
\[
\begin{aligned}
 v_p(q)&=\min(a_H+a_V,b_H+b_V)\\
       &=\min(a_H,b_H)+\min(a_V,b_V)
         +\min((d_H)_+,(-d_V)_+)+\min((-d_H)_+,(d_V)_+),\\
 v_p(N(W))&=\left|d_H+d_V\right|.
\end{aligned}
\]
The two additional minima are the full depths of opposite excess
orientations that become rational when the axes are multiplied.
They contribute twice their sum to the norm. Conjugating an edge
factor reverses its signed contribution and preserves its norm. The index
and \(q^2N(W)\) are therefore invariant under all such choices. Inert primes disappear from \(N(W)\)
by primitivity. At the ramified prime the remaining norm depth is
\(\epsilon\in\{0,1\}\) since removing an integer power of 3 removes an even
uniformizer depth. Thus the exact product after accounting for both
conjugate orientations at every prime is
\[
 \Delta^3=(C_H C_V)^3 J'_H J'_V\, q^2\,3^\epsilon
           \prod_{p\equiv1\bmod3} p^{|d_H+d_V|}.
\]
In particular the oriented product by itself omits \(q^2\).
[Exact content, norm and conjugate evaluation](../lean/WholeSquareBiaxialLinearIndex.lean)

In \(\mathbb Q^\times/N(\mathbb Q(\omega)^\times)\), the identity
\(B=(y-x)N(y-\omega x)\) gives \([B]=[y-x]\) for each edge. Hence
\([J_A]=[\Delta_A]=[G_A\prod_j (B_j/G_A)]\) on each axis, and
\([J'_A]=[\Delta_A/C_A]\). Also \([V_iH_j]\) in this norm quotient is
represented by the product of any two ordinary root differences realizing
\(V_i,H_j\). The quotient on positive rationals records only the parity of
inert prime depths. This follows from splitting, ramification, and
principality in the Eisenstein ring. The split indices and all their
paired rational depths are invisible to either axis's norm class. The
cube quotient instead yields \([J_A]=[N(L_A)]^{-1}\) and retains
split exponents modulo three.

## Full-depth control and the remaining upper bound

Take any split \(p\), positive \(h,v\), and arbitrary \(e,f\ge0\). Choose the
two adjacent horizontal steps with depths \(h\) and \(h+e\), making their
normalized sum a unit when \(e=0\). Do the same at \(v,v+f\) vertically.
This realizes each of the four excess configurations above. Choosing which
adjacent gap is deeper realizes either adjacent excess label. Taking
steps with opposite residues after division by their common power gives an
outer excess instead, at any requested positive depth. Use additive values
\(1+u_i+w_j\) with those steps. At finitely many split primes, CRT imposes
the depths on the same integer steps. Positive representatives can be
chosen with the vertical steps larger than the horizontal span, so all
nine values are positive and distinct.

At each prescribed prime all nine values are \(1\bmod p\). Lift them with
Fourier residues \(\omega^{ij}\), using independent simple roots. A pair
of rows has relative exponents \((k-i)j\bmod3\), which run through all
three phases as \(j\) varies. The column assertion follows by transposition.
Adding arbitrary row and column phases preserves these counts. On each
physical gap the three copies of its depth therefore occupy the real
factor and the two split orientations once each. Put
\(s=3h+3v+e+f\), the full six-gap depth. For the unmodified Fourier lift
the determinants \(D,K\) and all nine ordinary cofactors are units, as in
the existing Fourier control. The inert credits have zero depth, and the
single-pair credit is ineligible because all six gaps are divisible by
\(p\). Consequently
\[
 v_p(E)=v_p(J'_H J'_V)=v_p(q)=s,\qquad v_p(N(W))=0 .
\]
All endpoint gcds are units at \(p\). This gives independently prescribed
primitive excess on both axes with the entire \(p^{v_p(E)}\) invisible
after stripping rational content from the joint norm. It uses full
local cube roots and places no claim on a common rational grid.
[Arbitrary phase lifts and packet counts](../lean/WholeSquareBiaxialLinearIndex.lean)
· [Determinants and cofactors of the Fourier profile](../lean/WholeSquareFaceNormChartLocal.lean)

The rectangular phase difference of the Fourier grid is
\((i-k)(j-\ell)\) in \(\mathbb F_3\) for distinct rows \(i,k\) and columns
\(j,\ell\). Row and column phase shifts leave it unchanged. Clearing
all phases by individual cell shifts makes the residue matrix constant,
so its determinant vanishes. This operation changes the determinant credit
of the physical grid. Choosing \(\omega\) or \(\omega^2\) in each linear
factor instead preserves the determinant and the joint norm index.

For a rational grid write \(\beta=\gcd(\Delta,DKIBP)\), so \(E=\Delta/\beta\).
The missing global estimate for a cubic bound is exactly
\[
 (C_H C_V)^3 J'_H J'_V\,q^2\,3^\epsilon
 \prod_{p\equiv1\bmod3}p^{|d_H+d_V|}
 \ \le\ C^3 Z^9\,\beta^3 .
\]
The index and the two norm classes alone yield the displayed factorization.
At finitely many prescribed places, integral residues of the nine roots
can also be matched by CRT to any finite accuracy, so universal
reciprocity identities for the resulting Eisenstein factors already hold
for such approximants, with extra primes allowed. These approximants
need not satisfy the cube equations as exact equalities. A bound still
requires a global arithmetic constraint from those exact equalities,
controlling the full retained product or forcing additional cancellation
in \(\beta\).
Lean checks the integral product identity including the actual credited
cofactor, the full-depth sums, the two conjugate evaluations, and the
Fourier packet count and lift. The ideal valuations, rational norm
quotient and CRT assembly are the written deductions above.
Definition of the credited cofactor
· [Cubic cutoff](../lean/WholeSquareCubicCofactor.lean) · [Lean audit](../evidence/WholeSquareBiaxialLinearIndex.kernel.log)

