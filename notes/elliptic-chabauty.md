# Genus-2 quotients and Chabauty methods for the fixed gap pair

Scope: the fixed pair of translated triples from the source example, scaled to

```
C10:  Y^3 - X^3 = p W^3,   Z^3 - X^3 = q W^3,   p = 152551,  q = 8727992
```

The known points are `(1:1:1:0)`, `A = (24:55:206:1)` and `B = (115:178:619:3)`. A third row of the
square is a rational point of `C10` with `W != 0`. All computations below are pure Python with exact
arithmetic, because no Sage, Magma or PARI is installed here. Each script runs in seconds.

## Result

**No Chabauty-Coleman or elliptic-Chabauty argument along these lines can determine `C10(Q)`.**
Every abelian variety reachable here has Mordell-Weil rank at least its dimension, with exact or
reduction-based certificates:

- **The 7 factors of `J(C10)`.** Each of `J(H1)`, `J(H2)`, `J(H3)` has rank `>= 2 =` dim. Each of the
  four `x^3+y^3=m` factors has rank `>= 1 =` dim. So `rank J(C10)(Q) >= 10 =` genus.
- **Elliptic Chabauty for `H1` via `E+` over `K1 = Q(152551^(1/3))`.** The rank condition
  `rank E+(K1) = 2 < 3` holds, but the method returns infinitely many `l`-adic candidates. Every
  `phi(R)` with `R` in `H1` has trace zero, and `E+(K1) (x) Q` is trace-zero as well. So this is
  `rank J(H1)(Q) = 2 = genus` in disguise. An earlier version of this note claimed the method
  applies; that claim is withdrawn.
- **Descent refinements of the branches of `A` and `B`.** The 9 diagonal cubics over `Q(zeta_3)` per
  branch all have `rank_Z[zeta] >= 1`, so `Res_{k/Q}` has rank `>=` dim, and none has rank 0.

The one standard unconditional route left is **quadratic Chabauty** (Balakrishnan-Dogra) on a
genus-4 quotient with `rho_NS = 2`. It requires `rank J(H2)(Q) = 2`; the current bound leaves 2 or 3
open (see "Next step").

## Structure

`C10` has genus 10 and is a `mu_3^3`-cover of the `x = (X/W)^3` line, branched over
`0, -p, -q, oo`. Its Jacobian splits over `Q` (Kani-Rosen) into seven factors:

| factor | function | model | rank (certified) |
|---|---|---|---|
| `H1` | `XY/(ZW)` | `h^2 = v^6 + (4q-2p) v^3 + p^2` | **2** |
| `H2` | `XZ/(YW)` | `h^2 = v^6 + (4p-2q) v^3 + q^2` | 2 or 3 |
| `H3` | `YZ/(XW)` | `h^2 = w^6 - 2(p+q) w^3 + (q-p)^2` | 2, 3 or 4 |
| `E_XY` | | `x^3 + y^3 = p` | 1..4 |
| `E_XZ` | | `x^3 + y^3 = q` | 1..2 |
| `E_YZ` | | `x^3 + y^3 = q - p` | 1..3 |
| `E_XYZ` | | `pZ^3 - qY^3 + (q-p)X^3 = 0` | 1..5 |


The monic `H3` coordinate in the table is also the one used by `independence.py`.
The reciprocal has sextic model `(h/w^3)^2 = (q-p)^2 (1/w)^6 - 2(p+q) (1/w)^3 + 1`.
`zeta_descent.py` uses the reciprocal character, represented by
`((x+p)(x+q)/w)^3 = x(x+p)^2(x+q)^2` after clearing denominators.
The `w = X/Z` below is the coordinate of the genus-four curve `Q13`.
[Coordinate identities](../lean/WholeSquareGenusTenCharacters.lean)

By Riemann-Hurwitz, each `C10 -> H_j` is étale of degree 9; `C10` is the trivial
`(1-zeta)`-covering of `H_j`. Each order-3 element such as `(zeta,1,1,zeta)` acts freely on
`C10`, and the quotient has genus 4:

| quotient | model | Jacobian | QC condition `r < g + rho - 1 = 5` |
|---|---|---|---|
| `Q12` | `t^3 (s^3 + q) = s^3 + p` (`s = X/W`, `t = Y/Z`) | `J(H1) x J(H2)` | holds iff `rank J(H2)(Q) = 2` |
| `Q13` | `w^3 (u^3 + q - p) = u^3 - p` (`u = Y/W`, `w = X/Z`) | `J(H1) x J(H3)` | holds iff `rank J(H3)(Q) = 2` |
| `Q23` | `y^3 (z^3 - q + p) = z^3 - q` (`z = Z/W`, `y = X/Y`) | `J(H2) x J(H3)` | holds iff both are 2 |

Here `rho = 2` because `J(H_j)` is `Q`-simple with `End = Z`. Indeed `J(H_j)` is `Q`-isogenous to
the trace-zero part of `Res_{Kj/Q} E+`, and `E+` has no CM.

Each `H_j: h^2 = v^6 + a v^3 + b^2` has the involution `v -> tau^2/v` (`tau^3 = b`) over
`Kj = Q(b^(1/3))`. With `U = v/tau + tau/v` and `W = h (v + tau)/(tau^2 v^2)` the quotients are
`E+- : W^2 = (U +- 2)(U^3 - 3U + a/b)`. In Weierstrass form this is `y^2 = x^3 + (3x + t)^2`, with
`t = -(a/b - 2)` for `E+` and `t = a/b + 2` for `E-`. These curves are defined over `Q` and have the
rational 3-torsion point `(0, t)`.

## Certificates

```
python3 -B zeta_descent.py --control    # (1-zeta) descent vs known ranks of x^3+y^3=m
python3 -B zeta_descent.py              # Selmer bounds of the 7 factors           -> zeta-descent.log
python3 -B isogeny_descent.py --control # cross-check of the 3-isogeny code (a = 0)
python3 -B isogeny_descent.py           # rank E+-(Q) for H1, H2, H3                -> isogeny-descent.log
python3 -B independence.py              # phi(A), phi(B) independent in E+(Kj)      -> independence.log
python3 -B independence.py --exact      # exact G_A, G_B in E+(Q(152551^(1/3)))
python3 -B chabauty_obstruction.py      # Tr(G_A) = Tr(G_B) = O, exact              -> chabauty-obstruction.log
python3 -B kcurves.py                   # diagonal cubics over Q(zeta) for A and B  -> kcurves.log
```

**Upper bounds** come from the `(1-zeta)`-Selmer group over `k = Q(zeta_3)`.
- All branch points are rational and `k` has class number 1, so the descent map `x - a_i` takes
  values in `(k^*/cubes)^2`.
- Local images were generated from torsion, local points and, at `lambda = 1 - zeta`, degree-2
  divisors over the unramified quadratic extension. Each image reached its predicted dimension.
- `J[1-zeta]` is a trivial Galois module, so the fake and true Selmer groups coincide
  (Stoll-van Luijk, Acta Arith. 159 (2013), Thm 5.1 and §1).
- `sqrt(-3) = rho - rho^2` gives `rank J(Q) <= dim Sel - dim J[1-zeta]`.

**`rank E+(Q) = 0` for `H1` and `H2`** comes from a 3-isogeny descent (Cohen-Pazuki). At every bad
prime, local images on both isogenous curves were found from local points; by local duality their
dimensions must sum to `dim H^1(Q_l, mu_3)`, and they did.

**Lower bounds `rank J(H_j)(Q) >= 2`.** `E+(Kj)` has no 2-torsion. The images of `phi(A)` and
`phi(B)` in `E(F_q)/2E(F_q)` at 40 degree-one primes are independent.

**Elliptic-Chabauty obstruction (`chabauty_obstruction.py`).**
- For `R` in `H1`, `Tr_{K1/Q} phi(R) = phi_*(R + rho R + rho^2 R) = 3 phi(P_0) = O`. The
  `rho`-orbits are the fibres of `H1 -> P^1`, and `P_0` (`v = 0`) maps to the 3-torsion point `T`.
- The check is exact: the three conjugates of `G_A` lie on the rational line
  `y = lam x + mu`, and likewise for `G_B`.
- With `rank E+(Q) = 0`, the `l`-adic closure of `E+(K1)` is, up to torsion, an open subgroup of
  the 2-dimensional trace-zero group `A+(Q_l) ~ J(H1)(Q_l)`. That group contains `phi(H1(Q_l))`.
- So each known point has a whole `l`-adic arc of candidates. It follows, though it was not
  computed separately, that the Hensel test of the 2x2 Jacobian `d(u0, p u1 u2 - 1)/d(n1, n2)` at
  a known point is singular, and that Magma's `Chabauty(MWmap, Ecov, p)` would report
  `N = infinity`.
- `rank E+(K1) < [K1:Q]` is necessary for elliptic Chabauty but not sufficient. The image of the
  curve must not lie in a proper sub-abelian-variety of `Res E` whose rank is at least its
  dimension. Here it lies in `A+`.

**Descent refinements (`kcurves.py`).**
- For a point put `L1 = Y - zeta^i X`, `L2 = Z - zeta^j X`, `L3 = Z - zeta^k Y` with
  `i = j - k`, so that `L2 - L3 = zeta^k L1`. Writing `L_r = c_r * cube` gives the point
  `(1:1:1)` on the diagonal cubic `c2 B^3 - c3 C^3 - zeta^k c1 A^3 = 0` over `k`.
- `(i,j,k) = (0,0,0)` is the rational coefficient-sieve cubic: `(31,151,182)` for `A`, `(7,49,7)`
  for `B`.
- Upper bounds `rank_Z[zeta] <= 1` or `<= 2` come from the same `(1-zeta)` descent over `k`.
- Lower bound `>= 1` for all 18 curves: `3 P0 - H` is non-torsion. The tangent map is
  multiplication by `-2` on `P - O`. If `3 P0 - H` were torsion, the return time of `P0` would be
  the same modulo every good degree-one prime. Two primes with different return times are found for
  each curve.
- So no refinement containing a known point has a rank-0 diagonal cubic. Every such factor has
  `rank Res_{k/Q} >= 2 =` dim.

**Bounded searches.** `H1`, `H2`, `H3` have no rational `v` with `|num| <= 6000` (`H1`) or
`|num| <= 40000` (`H2`, `H3`) and `den < 300..400`, other than the images of `A` and `B`.

## Quadratic Chabauty at the fixed gaps

The parity calculation gives 3-adic Selmer corank three for `J(H2)`. Its Mordell–Weil rank is
three if the 3-primary Tate–Shafarevich group is finite. Rank two would imply that this group
has positive corank. This narrows the prospects for the genus-four quotients `Q12` and `Q23`,
whose expected rank-four cases require `rank J(H2)(Q) = 2`. [Parity and descent](h2_rank.md)

The alternative quotient `Q13: w^3 (u^3 + q - p) = u^3 - p`, using `u=Y/W` and `w=X/Z`,
has genus four and `J ~ J(H1) x J(H3)`. Its two factors supply two independent Néron–Severi
classes. If `rank J(H3)(Q)=2`, then `r=g=4 < g+rho-1`, so the quadratic Chabauty inequality
holds. The implementation requires Coleman integration and `p`-adic heights.

The 3-adic Selmer corank of `J(H3)` is even and is either two or four. The existing
`(1-zeta)`-Selmer space has conjugation eigenspaces of dimensions three and three. A sharper
3-adic Selmer corank bound of three would give corank two by parity. A direct Mordell–Weil
rank bound of two, for example from an exact 2-descent, would also suffice for `Q13`.

Magma's 2-descent returns an upper bound of four for `J(H3)` under GRH. The public calculator
reaches its time limit during the unconditional class group calculation. A prepared
Fisher–Yan pairing script needs a runtime that can load the package and complete the descent.
[Computations and script](h3_rank.md)

Mordell-Weil sieving alone cannot close a branch that contains a known point. Every Chabauty-type
argument there needs a quotient of rank below dimension (or below `g + rho - 1` for QC).

## References

- B. Poonen, E. F. Schaefer, *Explicit descent for Jacobians of cyclic covers of the projective
  line*, J. reine angew. Math. 488 (1997) 141-188.
- M. Stoll, R. van Luijk, *Explicit Selmer groups for cyclic covers of P^1*, Acta Arith. 159
  (2013) 133-148, [arXiv:1108.3364](https://arxiv.org/abs/1108.3364).
- H. Cohen, F. Pazuki, *Elementary 3-descent with a 3-isogeny*, Acta Arith. 140 (2009) 369-404.
- N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. 562 (2003) 27-49.
  Magma: [Elliptic Curve Chabauty](https://magma.maths.usyd.edu.au/magma/handbook/text/1568).
- J. S. Balakrishnan, N. Dogra, *Quadratic Chabauty and rational points I: p-adic heights*, Duke
  Math. J. 167 (2018) 1981-2038 (finiteness for `r < g + rho - 1`).
- J. S. Balakrishnan, N. Dogra, J. S. Müller, J. Tuitman, J. Vonk, *Explicit Chabauty-Kim for the
  split Cartan modular curve of level 13*, Ann. of Math. 189 (2019), and *Quadratic Chabauty for
  modular curves: algorithms and examples*, Compositio Math. 159 (2023) (QCMod).
- E. Kani, M. Rosen, *Idempotent relations and factors of Jacobians*, Math. Ann. 284 (1989).
