# One fixed cube gap and finitely many allowed split denominator primes

Fix \(h\in\mathbb Q_{>0}\) and a finite set \(S\) of primes congruent to \(1\bmod 3\). Call a rational number *allowed* if all split prime divisors of its reduced denominator belong to \(S\). Primes \(2\bmod3\) and the prime 3 may occur freely. There is no bound on any exponent.

1. There are **effectively finitely many** positive rational pairs \(x<y\) with \(y^3-x^3=h\) and **at least one** endpoint allowed.
2. There are effectively finitely many sorted rational root grids with allowed entries and **one prescribed axial cube gap** \(h\). The other gaps are free. The fixed pair of rows or columns may be adjacent or outer.
3. Finiteness still holds when only one endpoint in each of the three parallel pairs realizing \(h\) must be allowed. The choice of endpoint can vary with the pair. The proof of this three-entry version uses Faltings and gives no enumeration bound for the remaining column. [Lean reductions](../lean/OneGapSiegel.lean) · [Grid reconstruction](../lean/OneGapFiniteness.lean)

## A quartic over the rationals

First let \(h=H\) be a positive integer. If \(x=u/d\) is reduced, then \(y=v/d\) in lowest terms with the **same** denominator. Adding an integer to \(x^3\) preserves its reduced denominator \(d^3\). Set \(Q=u^2+uv+v^2\). The factorization \((v-u)Q=Hd^3\) gives
\[
 A=y-x=\frac{Hd^2}{Q},\qquad
 B=3(y^2-x^2)=\frac{3Hd(v+u)}{Q},\qquad
 B^2=12HA-3A^4.
\]
Both \(A,B\) belong to \(\mathbb Z[S^{-1}]\), even if \(S\) contains none of the prime divisors of \(3H\). Their defining expressions in \(x,y\) give denominators dividing \(d^2\). A prime \(p\mid d\) divides neither \(u\) nor \(v\). For \(p\equiv2\bmod3\), cubing is a permutation on \(\mathbb F_p\), hence \(u\equiv v\bmod p\) and \(Q\equiv3u^2\ne0\bmod p\). For \(3\mid d\), one again has \(u\equiv v\bmod3\) and \(v_3(Q)=1\), since \(Q=3uv+(u-v)^2\). The numerators displayed for \(A,B\) both cancel that factor. This proves the exact support assertion. The inverse on \(A\ne0\) is
\[
             x=\frac{B-3A^2}{6A},\qquad y=\frac{B+3A^2}{6A}.
\]
[Common denominator, support, quartic and inverse](../lean/OneGapSiegel.lean)

The polynomial \(f(A)=12HA-3A^4\) has no multiple root in characteristic zero when \(H\ne0\). At a root of \(f'\) one has \(A^3=H\), whence \(f(A)=9HA\ne0\). The smooth projective model of \(B^2=f(A)\) has genus one, as the double cover of the line branches at the four simple roots. Siegel's theorem gives finiteness of its affine \(S\)-integral points. The effective theorem below applies directly to the same quartic. For rational \(h=m/d_0\) in lowest terms, multiply both roots by \(d_0\). The integer gap becomes \(H=m d_0^2\). Multiplication by \(d_0\) introduces no new denominator primes. The equal-denominator argument now applies even when only one original root was allowed. [Siegel's theorem for elliptic curves, Silverman, Chapter IX](https://www.math.brown.edu/johsilve/AECHome.html) · [Effective hyperelliptic theorem](https://arxiv.org/abs/1301.7168)

## Explicit bound and an example

Write \(s=1+|S|\), \(P=\prod_{p\in S}p\), with empty product one, and \(\operatorname{ht}(a/b)=\log\max(|a|,b)\) for a reduced rational with \(b>0\). For the scaled pair above, Theorem 2.2 of Bérczes–Evertse–Győry gives
\[
 \max(\operatorname{ht}(A),\operatorname{ht}(B))
 \ \le\ (16s)^{54272s}\,P^{1280}\,(12H)^{12800}.
\]
Here the field is \(\mathbb Q\), its degree and absolute discriminant are one, \(n=4\), the multiplier of \(B^2\) is one, and the coefficient height is \(\log(12H)\). This yields a finite search by bounding the denominator of \(A\) by the exponential of the displayed bound, retaining its permitted prime factors, and checking \(0<A^3<H\) and whether \(12HA-3A^4\) is a rational square. These general numerical bounds are too large for routine enumeration. [Theorem 2.2, equation (2.6)](https://arxiv.org/html/1301.7168#S2.Thmtheorem2)

For \(H=7\) and \(S=\{19\}\) the pair \((17/38,73/38)\) gives \((A,B)=(28/19,3780/361)\). The original denominator contains both 2 and 19. The transformed coordinates retain only 19. This verifies membership and the inverse, and makes no completeness claim for that example. [Exact certificate](../lean/OneGapSiegel.lean)

## Completing the grid

For a fixed horizontal gap between columns \(j<k\), enumerate the three row pairs using the pair result. The first two entries in column \(j\) determine a positive vertical cube gap. For each candidate, a second pair search along that vertical gap determines the first entry of the remaining column. Additivity then determines the cubes of the other two cells, whose positive rational roots are unique if they exist. This is effective. It suffices to mark one endpoint in each of the three horizontal pairs and one endpoint of that last vertical pair. Transposition exchanges rows and columns. The Lean all-entry theorem invokes the existing reconstruction directly. [Reconstruction](../lean/OneGapFiniteness.lean) · [Horizontal and vertical specialization](../lean/OneGapSiegel.lean)

With just three marked endpoints in the horizontal pairs, their finite lists still fix column \(j\) up to finitely many choices. Given such a column, put \(b=x_{1j}^3-x_{0j}^3\) and \(c=x_{2j}^3-x_{0j}^3\). Every column is a triple on \(z_1^3-z_0^3=b,\ z_2^3-z_0^3=c\), with \(0<b<c\). Its smooth projective model has genus 10. Over \(\overline{\mathbb Q}(t)\) the three cube classes \(t,t+b,t+c\) are independent by their valuations at their three distinct zeros. They give a connected cover of degree 27, with ramification index 3 at those zeros and at infinity, and no other branching. At infinity both ratios to \(t\) are local cubes because their leading units are one. Riemann–Hurwitz gives \(2g-2=27(-2+4\cdot2/3)=18\). Faltings supplies a finite set of rational triples, so the finite column choices give finitely many grids. This last step allows unrestricted denominators in all six unmarked cells. [Faltings](https://doi.org/10.1007/BF01388432) · [Finite-set reduction](../lean/OneGapSiegel.lean)

## The shifted Mordell coordinates

The proposed argument over \(K=\mathbb Q(\zeta_3)\) also works. Write \(z=\zeta_3\). For integer \(H\), put \(U=12Hd/(v-zu)\), \(V=36H(v+zu)/(v-zu)\). The denominator is nonzero because \(H\ne0\). Applying the usual cubic transformation to \(y,zx\) gives \(V^2=U^3-432H^2\), with inverse \(y=(V+36H)/(6U)\), \(zx=(V-36H)/(6U)\). The Mordell cubic is nonsingular since \(H\ne0\). The norm of \(v-zu\) is \(Q\). Every prime divisor of \(Q\) divides \(3H\) or is a split prime dividing \(d\), by \((v-u)Q=Hd^3\) and the inert-prime calculation above. The identity \(Q/(v-zu)=v-z^2u\) therefore exhibits both coordinates as integral outside the finitely many places above \(3H\) and \(S\). Siegel's theorem gives the pair result here as well. [Norm support and shifted formulas](../lean/OneGapSiegel.lean)

## Proof boundary

The pinned mathlib source supplies neither Siegel's \(S\)-integral point theorem nor Faltings's rational-point theorem. Lean proves the reductions with explicit finiteness premises. The implications for pairs and all-entry grids need only finiteness of the rational \(S\)-integral quartic points. The three-mark implication also takes finiteness of the specified triples. The unconditional mathematical conclusions use the cited external theorems. These results allow arbitrary inert denominator primes and arbitrary powers in the fixed finite \(S\). Dropping the fixed-\(S\) condition even for pairs changes the problem: positive-rank examples, including gap 7, have infinitely many positive rational pairs. [Unrestricted pairs](single_gap_limits.md)

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checked the module against formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All 15 public theorems compiled without warnings. Each `#print axioms` reports exactly `propext`, `Classical.choice`, and `Quot.sound`.
