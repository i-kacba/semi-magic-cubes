# Arithmetic of the Hesse power cofactors

For a primitive sorted root grid with additive cubes, let \(G\) be the
opposite-product gcd and let \(k,u,v\) be the even transversal products
after division by \(G^2\), with \(k\) the identity score. Put
\[
 b=\min(u,v),\quad c=\max(u,v),\quad
 \lambda=\frac{k^3+u^3+v^3}{3kuv}=\frac mn,\quad
 w=\frac{u+v}{k},\quad D=m^3-n^3,\quad \delta=\operatorname{den}(w).
\]
Here \(m/n\) and \(w\) have their reduced denominators. These are the
coordinates in the canonical Hesse criterion. The factors furnished by
\(G=RC\) are common to the three even scores and cancel from both ratios.
A further common divisor of \(k,u,v\) can be cancelled in the primewise
calculation. [Canonical coordinates](WholeSquareCanonicalPrimitive.md) · [Hesse power criterion](../lean/WholeSquareIdentityPowers.lean)

## Bounded smaller cycle

If \(b\le B\), the strict order \(0<k<b\) and \(3c^2<b^3\)
give \(\delta\le B\) and \(D^2<729B^{27}\). In fact
\(\delta\mid k\), \(0<D<m^3\), and the reduced numerator \(m\) divides
\(k^3+u^3+v^3\le3c^3\). Consequently the square-free part of
\(\delta\) is at most \(B\) and the fourth-power-free part of \(D\)
is below \(27B^{27/2}\). These bounds apply to the unshortened factors
as well. If \(b\) grows while \(k\) stays bounded, the denominator
bound still holds and \(\lambda>c/(3k)\) forces the parameter to grow. The
Darmon--Granville implication then forces the fourth-power-free
part of \(D\) to grow along any such family.
[Integer score and cap](../lean/WholeSquareHesseGrid.lean) · [Archimedean Hesse bound](../lean/WholeSquareIdentityHesse.lean)

## Shared poles and the exact power

In this section the even triple has been divided by its common gcd.
Write \(S=k^3+u^3+v^3\) and \(Q=u^2-uv+v^2\). Suppose
\(p\mid\delta\) and \(p\nmid n\). Then \(p\mid k\), the two cyclic
scores are units at \(p\), and the equation \(nS=3mkuv\) gives the
full depth of \(k\) in \(S-k^3=(u+v)Q\).

For \(p\ne3\), a nonunit \(u+v\) would make \(Q=(u+v)^2-3uv\)
a unit, so all of the \(p\)-part of \(k\) would cancel from \(w\).
Thus \(u+v\) is a unit and \(Q\) carries the entire \(p\)-part.
Cubing is injective on the unit residues for \(p\equiv2\bmod3\),
so \(Q\equiv0\bmod p\) with \(u+v\) a unit requires \(p\equiv1\bmod3\).
For \(p=3\) the same equation gives \(3^{e+1}\mid S-k^3\) at
\(e=v_3(k)>0\). Then \(3\mid u+v\) and \(v_3(Q)=1\), so
\(3^e\mid u+v\) and the pole cancels.

Every prime of \(D\) is a unit on both \(m\) and \(n\). At each
shared prime of \(D,\delta\), this makes the preceding argument exact:
\[
 p\equiv1\bmod3,\qquad
 v_p(\delta)=v_p(k)=v_p(Q).
\]
Thus the full shared gcd is supported on split primes, and on this
support its \(\delta\)-side exponent is read directly from the
primitive diagonal or the cyclic norm. In particular every nonsplit
prime of \(\delta\) divides \(n\). The shared square-free condition
at a split prime is precisely the parity of that norm depth.
[Prime-power cancellation](../lean/WholeSquareHesseDenominator.lean)

The nonsplit square-free factor of \(\delta\) therefore divides \(n\).
The Darmon--Granville input in the power criterion makes \(n\)
range over a finite set once the fourth-power-free part of \(D\)
is bounded. On that slice it consequently suffices to bound the
split square-free part of \(\delta\) outside \(n\).

There is an additional full-grid restriction at a prime \(p\mid G\)
where the even triple is already primitive at \(p\) after removing
\(G^2\). In the normalized root array the surviving row or column
consists of units, by the strip classification and cube additivity.
The two unit cycles make every off-diagonal entry a unit. The three
odd scores then carry the three respective diagonal valuations.
Their cube sum is divisible by \(p\), which excludes exactly two
nonunit diagonals. The surviving line excludes three, so a shared
prime occurs in exactly one normalized diagonal cell, and its
valuation in \(\delta\) equals that cell's depth. The hypothesis on
the even triple excludes primes requiring an additional projective
cancellation. At those primes the primitive-triple result above
still applies. [Strip and odd-score restriction](../lean/WholeSquareHesseStrip.lean)

## The fourth-power remainder at an inert collision

Let \(p\equiv2\bmod3\) be prime. Suppose the base root is a unit and
the two axial cube offsets on each axis are all divisible by \(p\).
Let \(A\) and \(B\) be the respective minima of their two depths,
equivalently the minima over the three gaps on each axis. These
conditions make all nine roots units, hence \(p\nmid G\). The exact
depth is
\[
 v_p(D)=2(A+B).
\]
To see this, expand the two differences between the diagonal cubed
transversal product and the other even cubed products. Their common
factor is \(p^{A+B}\). The two leading forms after division give a
linear system in the reduced vertical offsets. Its determinant is
the Eisenstein norm of the reduced horizontal offsets, a unit at
an inert prime. At least one difference therefore has exactly
depth \(A+B\). The cube-root product differences have the same
depths, since the base products are units. In
\[
 S-3kuv=(k+u+v)Q(k-u,k-v)
\]
the sum is a unit and the norm doubles the minimum depth. The
reduction of \(\lambda\) is one, so multiplication by
\(m^2+mn+n^2\) adds zero depth at \(p\). This removes the inert
collision prime from the fourth-power-free part exactly when
\(A+B\) is even. For odd \(A+B\) the surviving exponent is two.
[Full-grid expansion and valuation](../lean/WholeSquareHesseInert.lean)

For the product \(P\) of the collision primes with \(A+B\) odd,
the full-grid difference calculation gives \(P^3\mid b-k\).
Indeed \(A+B\) is then at least three. Each such prime divides both
diagonal-to-cycle differences to that depth, and \(G^2\) is a unit
there. The contribution \(P^2\) of this entire collision sector to
the fourth-power-free part thus satisfies \((P^2)^3\le(b-k)^2\).
This controls its size relative to the smaller cycle even when the
larger cycle grows faster. [Product bound](../lean/WholeSquareHesseStrip.lean)

## Local limits of the sieve

The exponent two at an inert prime occurs already in full local
additive grids. Take the cubed entries \(1+pi+p^2j\) and choose
their unit cube roots over \(\mathbf Z_p\) by Hensel. The axial
depths are \(1,2\), so the same leading terms give depth six in
\(\lambda^3-1\). This works at every inert prime. The local
argument uses Hensel in addition to the integer polynomial
calculation.

There are also full local grids with independently prescribed depth
\(e\ge1\) of the cyclic-sum pole and depth \(f\ge1\) of
\(\lambda^3-1\). Take a split prime \(p>3\) at which \(2\) and \(3\)
are cubes. Set the base cube to \(p^{3e}\), the two row arms to
\(2,-2\), and the column arms to \(1,d\) with \(d\equiv-1\bmod p\).
The remaining four cubes are fixed by additivity. Their residues
are \(3,1,-1,-3\), all nonzero cubes. Fix unit cube-root branches.
The two cyclic scores have opposite cubes modulo \(p\) and their
sum can be made a unit by a choice of one cube-root phase. Modulo
\(p\) the even cube sum as a function of \(d\) is \(-4(d+1)\).
The derivative of the analytic equation
\(S-3(1+p^f)kuv=0\) is therefore a unit at \(d=-1\), since
\(k\) carries \(p^e\). Hensel gives \(d\) in this residue class.
The resulting parameter is \(1+p^f\), and the unit sum of the
cycles gives \(v_p(w)=-e\). Infinitely many primes satisfy the
residue hypotheses by complete splitting in
\(\mathbb Q(\zeta_3,\sqrt[3]{2},\sqrt[3]{3})\). The splitting and
analytic Hensel steps are written inputs. [Polynomial for the local seed](../lean/WholeSquareHesseStrip.lean)

The same local seed admits the constant parameter \(\lambda=2\).
Then \(D=7\) and \(n=1\), while the split primes \(p>7\) in the
construction still have \(v_p(w)=-e\). Hence denominator poles of
odd depth can persist even at good reduction and for a fixed
parameter.

These local families show why the shared-prime sieve and the
strip classification alone leave a global step. For growing \(b\),
one needs a bound for the surviving fourth-power residues of \(D\)
and the odd valuation primes of \(\delta\). In particular the
split local model realizes \(e=f=1\) with all nine cube equations
and a unit opposite-product gcd at the prime. The local controls
do not assert the existence of rational or integral grids.
