# Large polar coordinates with two synchronized rows

For every integer \(M\ge0\) there is a primitive integer array of nine distinct
positive cube roots, increasing in both directions, with the following
properties.

- The first and last rows have the same two positive cube gaps \(H<K\).
- The middle row has cube-gap ratio \(K/H\). Its first gap belongs to a
  different rational cube class from \(H\).
- All six lines, including both through the actual middle root, have
  last reduced polar coordinate \(V>M\).
- The additive value required at the center by its left neighbor and
  the top row is a noncube, although the actual center is a cube.

The construction uses the finite polar menu, Faltings' theorem for the
genus-two shift curves, the unbounded exact two-start strips, and the
existing rational-point construction for a diagonal cubic. It permits
the gap ratio to vary with \(M\). [Polar menu](../lean/WholeSquarePolarMenu.lean) ·
[Exact strips](../lean/WholeSquareNormGapLcm.lean) · [Diagonal cubics](triple_universal.md)

## Choosing the rows and columns

Transpose the Pell strip to obtain two rows
\[
                  u=(X,La,Lc),\qquad v=(Y,L(a+9),L(c+3)).
\]
For each Pell index \(n\ge200\), its six roots are distinct, both rows
have the same two positive cube gaps, and \(u_j<v_j\) for all columns.
The strip gives \(\gcd(L,X)=1\) and \(Y^3-X^3\) divisible by \(L^3\),
so \(\gcd(L,Y)=1\) as well. The Pell equation is
\[
                 (2c+3)^2-3(2a+9)^2=78.
\]
Reducing it modulo \(\gcd(a,c)\) gives \(9-243\equiv78\).
Writing the same equation in \(a+9,c+3\) gives the same congruence
modulo \(\gcd(a+9,c+3)\). Each of the two row contents therefore
divides \(312\). As \(c>a>n\), both primitive endpoints exceed
\(3M^2\) for \(n\ge\max(200,936M^2)\) and \(M\ge0\).
The inequality `inverse_height` then gives \(V>M\) for the two
outer rows. Their keys remain fixed during the rest of the
construction.
[Exact strip](../lean/WholeSquarePellStrip.lean) · [Pell equation](../lean/WholeSquarePellRectangle.lean) ·
[Inverse height](../lean/WholeSquarePolarHeight.lean)

Set \(\lambda=K/H\). This is different from two by Euler's theorem on
positive cubes in arithmetic progression. The smooth diagonal cubic
\[
  D_\lambda:\quad (\lambda-1)x^3+z^3=\lambda y^3
\]
has infinitely many rational points by `TripleUniversal.density`,
using the coprime positive ratio \((K-H)/H\) for its two outer
coefficients. The projective points supplied by that theorem have
\(x/y<1\) arbitrarily close to one, so infinitely many are distinct.
The point \((1:1:1)\) makes \(D_\lambda\) an elliptic curve over
\(\mathbb Q\). Its real points form a connected group, since the
chart \(y=1\) is the graph of a continuous real cube root over
\(x\in\mathbb R\) and its closure adds the single real point at
\(y=0\). A rational point of infinite order therefore has dense
multiples in the real circle. Choose two distinct primes \(p,q>3\)
congruent to two modulo three and prime to \(HK(K-H)\). The reduction
is smooth at both. Cubing is bijective in each residue field, so the
point counts are \(p+1,q+1\) from the respective affine charts
and their one point at infinity. Reduction injects prime-to-residue-
characteristic torsion, so \((p+1)(q+1)\) kills all rational torsion.
Test the rational points above by multiplication by this integer
until one survives. Infinitely many multiples of that point lie
arbitrarily close to the key of \(u\) and can be written
\(w=(1,b,c)\) with \(1<b<c\).
[Rational points and positivity](../lean/TripleUniversal.lean)

Exclude `keys M` and the projective keys of all positive starts at
the exact gaps \((H,K)\). To see that the latter set is finite,
normalize by \(u_0\), so the row \(u\) has key \((1:b_0:c_0)\)
and the gaps become \(b_0^3-1,c_0^3-1\). If a normalized start is
\(1+t\), then \((t+1)(t+b_0^3)(t+c_0^3)^2\) is a rational cube.
The cyclic cubic cover has branch points \(-1,-b_0^3,-c_0^3\) and
infinity and has genus two. Faltings gives finitely many rational
values of \(t\), and each start determines at most one key. This removes
every \(w\) for which \((b^3-1)/H\) is a rational cube, since such a
key can be rescaled to a start at \((H,K)\). For each candidate key
the numerator and denominator cube tests decide this exclusion
without computing the fixed-gap fiber. Choose a remaining
\(w\) close enough to the key of \(u\) that the conditions
\[
                         u_j<s w_j<v_j\qquad (j=0,1,2)
\]
define a nonempty interval of scales \(s\). Indeed, at \(w=u/u_0\)
any \(u_0<s<\min_j(v_j/w_j)\) works and all inequalities are open.
For each fixed \(j\) the column key
\((1,s w_j/u_j,v_j/u_j)\) depends injectively on \(s\).
Exclude the finitely many scales that put any such key in `keys M`
or make a middle-row entry equal to an exterior entry. The additive
center would be \(s^3+H\). Take a prime \(p>3\) with \(p\equiv2\pmod 3\)
and \(p\nmid H\). Cubing is bijective modulo \(p\), so \(-H\) has one
nonzero root there. Exactly one of its lifts modulo \(p^2\) still
cubes to \(-H\), since the derivative is a unit. Choose any other
lift. The rationals in that residue class modulo \(p^2\) are dense
in the real interval. For example, take denominators of the form
\(1+Np^2\) and numerators in the chosen class. Each such scale
satisfies \(v_p(s^3+H)=1\).

Choose a rational scale from this class in the interval avoiding
the finitely many excluded points, clear denominators of the nine
roots together, and divide by their common gcd. This preserves every
projective key, every gap ratio, and all the stated cube classes.
For the outer rows the primitive endpoints are unchanged. For the
other four lines `line_in_menu` forces \(V>M\). The one-line
identity \(d=\gcd(Q,h/t)\) applies to all six
primitive lines, with each line's own actual cube-gap gcd \(h\).
The prime that certifies the noncube center is absent from every
polar reduction factor \(d\). Indeed, modulo an inert prime,
\(Q=m^2-mn+n^2=0\) implies \(m^3=(-n)^3\) and hence \(m=-n\).
Then \(3m^2=0\) contradicts coprimality of the steps.
[Polar menu](../lean/WholeSquarePolarMenu.lean) · [Exact line content](../lean/WholeSquarePolarGapGcd.lean)

## The additive condition at the center

Write \(h_i=g_{i1}^3-g_{i0}^3\) and let
\((f_0,f_1,f_2)=(0,1,\lambda)\). The common ratio gives the exact
defect formula
\[
 g_{ij}^3+g_{k\ell}^3-g_{i\ell}^3-g_{kj}^3
    =(f_j-f_\ell)(h_i-h_k).
\]
In the constructed array every rectangle joining the two outer rows
is additive. Every rectangle joining the middle row to an outer row
has nonzero defect when its columns are distinct. In particular
the cube of the actual middle root differs from the value
\(g_{10}^3+g_{01}^3-g_{00}^3\) inferred from the additive model.
When the two outer rows are synchronized and the three ratios are
equal, equality at this one cell is equivalent to additivity of
the whole array. It also recovers the common raw cube-gap content
on the three rows. A uniform polar bound after imposing that equality,
or an exclusion of three distinct starts at the same exact pair
of gaps, remains open.
[Defect and center equivalence in Lean](../lean/WholeSquarePolarMiddle.lean) ·
[Pinned kernel and source hash](../evidence/WholeSquarePolarMiddle.kernel.log)
