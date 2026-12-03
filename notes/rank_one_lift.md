# The rank-one lift in class (7,49,7)

Scope: the fixed gap pair `p = 152551`, `q = 8727992` and the curve
`C10: Y^3 - X^3 = p W^3, Z^3 - X^3 = q W^3`. The class `(7,49,7)`, normalized `(1,7,1)`, has the
diagonal cubic `E_D: A^3 + 7B^3 = C^3`, whose Mordell-Weil group is `<P> + <T>` on `y^2 = x^3 + 784`.
The known row `B = (115:178:619:3)` is `-P`. The local sieve in `rank_one_sieve.py` leaves
`n ≡ -1 (mod 65520)` with `t = 0`.

## Result

The uniqueness question reduces to rational points on the following curves.

1. **Class.** Among the seven surviving descent classes, only `(7,49,7)` has `c/a` a cube. So a
   rational point of `C10` with `W != 0` lies in this class exactly when `(Z-X)/(Y-X)` is a rational cube.
2. **Quadratic lift.** Write `U = (Z-X)/(Y-X) = (C/A)^3`. The point lifts exactly when `-3 Q(U)` is a
   rational square, where `Q(U) = (pU^2-q)^2 - 4pq U(U-1)^2`. The quartic `h^2 = -3Q(U)` is the plane
   cubic `E_XYZ: (q-p)X^3 - qY^3 + pZ^3 = 0`, projected from `O = (1:1:1)`. So the lift curve is the
   fibre product `D' = E_D x_{P^1} E_XYZ`, of genus 19. The Jacobian of `E_XYZ` is
   `E: Y^2 = X^3 - 432K^2` with `K = 606653841157`. That is the large-cover curve, up to 3-isogeny,
   and its rank is 5.
3. **W-cube.** On `E_XYZ` the following identity holds exactly:
   `(X^2+XY+Y^2) T + p (X+Y+Z)(Z-X)(Z-Y) = F`, with `T = (q-p)X - qY + pZ` the tangent at `O`.
   It gives `gW g1^2 g2^2 = 7x f^3`, where
   - `gW = (Y^3-X^3)/(pX^3)`, `g1 = (Z-X)/(Y-X)`, `g2 = (Z-Y)/(7(Y-X))`;
   - `x = (X+Y+Z)/T`;
   - `f = -(Z-X)(Z-Y)/(7X(Y-X))`.

   The map `X_E = -3192K x`, `Y_E = 12K G3/(Z T^2)` is an isomorphism `(E_XYZ, O) -> E`. Here
   `G3 = -3qY^2 (T-(q-p)(X+Y+Z)) - 3(q-p)X^2 (T+q(X+Y+Z))`, and the identity is checked modulo `F`.
4. **Exact criterion.** Third rows in class `(7,49,7)` correspond to the points
   `R = (X:Y:Z) in E_XYZ(Q)` with `X^3, Y^3, Z^3` not all equal and the following three numbers rational cubes:

   ```
   (Z-X)/(Y-X),    (Z-Y)/(7(Y-X)),    7(X+Y+Z)/((q-p)X - qY + pZ)
   ```

   The first condition excludes the exceptional point on `T=0` other than `O`. The polynomial
   identity forces `X+Y+Z=0` there, giving `(X:Y:Z)=(p+q:q-2p:p-2q)` and `g1=q/p`, outside the
   rational cube class. Also `X=0` on the plane cubic would require `Z^3/Y^3=q/p`.

   The third condition alone says that `X_E(R) / (456K)` is a cube. Equivalently, `R` lifts to the
   genus-4 hyperelliptic curve

   ```
   D13:  Y^2 = 456^3 K W^9 - 432,      W^3 = X_E/(456K),
   ```

   and `B` maps to `W = 1/42`. `D13` is the cyclic cubic cover of `E_XYZ` branched at the coset
   `O + E[1-zeta]`, which consists of `O`, `(1:z:z^2)` and `(1:z^2:z)`. It is the smallest cover in the
   `(Z/3)^3` tower (genus table in the log) that carries the W condition.
5. **Jacobians.**
   - `J(D2) ~ E x A4` for `D2: h^2 = -3Q(w^3)` with `w^3 = U`. The same holds for `D3` and `D5`, the
     covers for `g2` and `g1 g2^2`. Each `A4` has dimension 4 and is simple over `Q`, because its
     Frobenius polynomial is irreducible.
   - `J(D13) ~ E x A3`. The automorphism `W -> zeta_9 W` gives `A3` complex multiplication by `Q(zeta_9)`.
     Frobenius traces vanish at `l ≡ 4,7 (mod 9)`. At `l ≡ 1 (mod 9)` the characteristic polynomial
     defines `Q(zeta_9)`.

## Rank conditions for Chabauty

- Every cover in the tower maps to `E_XYZ`, of rank 5 and dimension 1. The quadratic lift adds only
  `E_XYZ`, and the class adds only `E_D`, of rank 1 and dimension 1. Neither gives an abelian variety of
  rank below its dimension. A Mordell-Weil sieve cannot isolate the known point either.
- The usable conditions are:
  - **Chabauty-Coleman on `D13`.** If `rank A3(Q) <= 2`, the projection to `A3` supplies an
    annihilating differential and a finite local candidate set. Its differential space is spanned by the three
    differentials `dW/Y, W dW/Y, W^3 dW/Y`; the fourth, `W^2 dW/Y`, comes from `E`. PARI's
    `hyperellpadicfrobenius` provides Kedlaya's algorithm for the Coleman integrals.
  - **Chabauty on `D2`.** It applies if `rank A4(Q) <= 3`.
  - **Quadratic Chabauty on `D2`.** The two known independent Néron–Severi classes give the
    rank condition `rank A4 = 0`. Further classes could relax it.
- `A3` is the smallest target. Proposed rank bound: a `(1-zeta_9)`-descent over `Q(zeta_9)`, which has
  class number 1. Start from the factorization `(Y - 12√-3)(Y + 12√-3) = 456^3 K W^9`. The `S`-units
  are supported over 2, 3, 19 and the primes of `K`. The Hecke `L`-function route is out of reach
  because the twisting conductor at these primes is too large.

## Height bound and bounded checks

- The PARI search at naive height at most `10^6` lists just the affine base coordinates `w = 2`,
  `v = 1`, `m = 2/7` and `W = 1/42` on `D2`, `D3`, `D5` and `D13`, respectively. Each is the
  base coordinate of the image of `B`, with the two signs of the hyperelliptic coordinate counted
  together. Separate runs extended the limits to `10^7` for `D2` and `3*10^7` for `D13`.
- Every other lift has `log H(U) > 5,730,000,000`. On `E_D`, `U=56/(y+28)`, so
  `h(U) >= h(y)-log(84)` and the curve equation gives `2*h(y) >= 3*h(x)-log(785)`.
  Voutier and Yabuta's Theorem 1.3 gives `h(U)>3*hat_h(nP)-13` with `hat_h=(1/2) lim 4^(-j)
  h(x([2^j]P))`. The bit length of the numerator or denominator of `x([32]P)`, whichever is larger,
  is 1322. Applying the other bound in Theorem 1.3 to `[32]P` gives `hat_h(P)>0.4453708`.
  Combine this with `|n|>=65519` from the sieve. The Python script verifies the inequalities using
  exact rational bounds for the logarithms. [Height bounds](https://arxiv.org/abs/1305.6560)
- Fourteen chord-generated rational points of `E_XYZ` were tested against the criterion. Only `B` passes.

```
python3 -B rank_one_lift.py              # exact identities  -> rank_one_lift.log
python3 -B rank_one_lift_pari.py 1000000  # needs cypari2    -> rank_one_lift_pari.log
```
