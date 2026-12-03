# A forbidden cube class on each distinct parity triple

Let $\Delta>0$ be the product of the six axial cube gaps in a primitive sorted full grid. Split its six transversal root products by parity and cube each product. For either resulting triple $(A_0,A_1,A_2)$ with distinct entries, put $V=(A_1-A_0)(A_2-A_0)(A_1-A_2)$. Then
\[
                     4\Delta V\notin\mathbb Q^{\times 3}.
\]
Permuting the three entries changes at most the sign, and $-1$ is a rational cube. The exclusion therefore applies to both parities away from a tie. On either single tie it applies to the distinct opposite triple. No admissible grid has two ties. This eliminates one explicit class uniformly, but the remaining classes have no known uniform bound. [Physical exclusion](../lean/WholeSquareParityMordell.lean) · [Double-tie exclusion](../lean/WholeSquareBalancedTrace.lean)

## Two positive abscissae

Choose $A_0=a^3$ on the even side or $A_0=z^3$ on the odd side, where $a$ and $z$ are respectively the smallest and largest of all six transversal root products. Put $p=A_1-A_0$, $q=A_2-A_0$, and $J=e_2(A)-e_2(B)=\pm\Delta$ for the opposite triple $B$. For each opposite root product $s>0$ set $t=s^3-A_0$. The equal sums and products of the two cubed triples give
\[
              t(t-p)(t-q)=Js^3 .
\]
With $C=4pqJ$ and $K=C(p-q)$ define
\[
        X=C\,s/t,\qquad Y=C(2pq/t-p-q).
\]
Completing the square gives $Y^2=X^3+K^2$. Both $p$ and $q$ have the same sign. Also $J$ and $t$ have the same sign, so every marked $X$ is positive. For two distinct positive opposite scores $u<v$ the identity
\[
    u(v^3-A_0)-v(u^3-A_0)=(v-u)\{uv(u+v)+A_0\}>0
\]
gives distinct abscissae. On the even reference triple choose the opposite scores $x,z$. On the odd reference triple choose $a,b$. These choices still work if the opposite triple has a tie. [Point equation and physical choices](../lean/WholeSquareParityMordell.lean)

If $K=k^3\ne0$, scaling by $k^2,k^3$ puts both points on $y^2=x^3+1$. The existing Lean two-isogeny descent proves that $2$ is the only positive rational abscissa on this curve. Indeed, setting $T=x+1$ gives $T^2-3T+3=T(y/T)^2$, whence $T=1$ or $3$. Positivity leaves $x=2$. This contradicts the distinctness of the two abscissae. Every step through the exclusion uses the rational entries and is proved in Lean. [Descent](../lean/CubeProgressions.lean) · [Transfer and audits](../evidence/WholeSquareParityMordell.kernel.log)

## Torsion and the marked points

The order bound works for every short model $E_D:Y^2=X^3+D$ with $D\ne0$. Let $P$ have finite order $n$. Choose primes larger than the numerator magnitude and denominator of $D$, the primes 2 and 3, and the abscissa denominators in the finite orbit $\{[i]P:0\le i<n\}$. The existing homomorphism at a good prime sends every nonzero point in this orbit to an affine point. Its restriction to the orbit is injective, so the order of the reduced $P$ is exactly $n$. At primes $p\equiv2\pmod3$, cubing permutes the field and the curve has $p+1$ points. Thus $n\mid p+1$ for every such prime above the bound. [Order preservation](../lean/WholeSquareMordellSquareTorsion.lean) · [Reduction homomorphism](../lean/ExclusiveDiagonalReduction.lean) · [Finite-field count](../lean/WholeSquareJointReciprocityReduction.lean)

Two applications of Dirichlet's theorem suffice. A large prime $p\equiv2\pmod{15}$ excludes $5\mid n$, because $p+1\equiv3\pmod5$. Now $5$ is coprime to $3n$. Taking a large prime $p\equiv5\pmod{3n}$ gives both $n\mid p+1$ and $p+1\equiv6\pmod n$, hence $n\mid6$. Both prime choices use Mathlib's Dirichlet theorem. The finite-orbit argument supplies the order comparison directly.

On $E_K:Y^2=X^3+K^2$ with $K\ne0$, a nonzero 2-torsion point has $Y=0$ and $X^3=-K^2$, which gives $K=(-K/X)^3$. Conversely, for $K=k^3$ its unique nonzero 2-torsion point is $(-k^2,0)$. For an affine 3-torsion point the tangent calculation gives $X(X^3+4K^2)=0$. The second factor would force $Y^2=-3K^2$. The two remaining affine points $(0,\pm K)$ are killed by three. The group killed by six is the product of the groups killed by two and three, via $P\mapsto([3]P,[2]P)$ with inverse $(A,B)\mapsto A-B$. The full rational torsion subgroup therefore has order six for cubic $K$ and order three otherwise. [Torsion classification](../lean/WholeSquareMordellSquareTorsion.lean)

`grid_nontorsion` combines `grid_marks` with `grid_exclusions` on each available parity. The two positive, distinct abscissae are outside the three-point torsion subgroup, so each marked point has infinite order. This gives positive rank on the distinct side of either tie, and `grid_nontorsion_both` gives the conclusion on both parities away from ties. [Grid application](../lean/WholeSquareParityMordellTorsion.lean) · [Pinned torsion audit](../evidence/WholeSquareMordellSquareTorsion.kernel.log)
