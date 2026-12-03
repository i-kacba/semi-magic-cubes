# Rank of J(H2) for the fixed gap pair

`H2: h^2 = v^6 + (4p-2q) v^3 + q^2`, `p = 152551`, `q = 8727992`. Known: `2 <= rank J(H2)(Q) <= 3`
(see [elliptic-chabauty.md](elliptic-chabauty.md)).

## Result

**The 3-adic Selmer group `Sel_{3^oo}(J(H2)/Q)` has Z_3-corank exactly 3.** This is unconditional. So
either `rank J(H2)(Q) = 3`, or the rank is 2 and `Sha(J(H2)/Q)[3^oo]` is infinite. If Sha is
finite, the rank is 3. The global root number is `-1`, which agrees.

No third independent point has been found, so `rank = 3` is not yet proven.

Consequences for quadratic Chabauty:

- `Q12` and `Q23` need `rank J(H2)(Q) = 2`. Proving that is now equivalent to proving that
  `Sha[3^oo]` is infinite, so these routes are effectively closed.
- `Q13` needs `rank J(H3)(Q) = 2`. The same computation gives an **even** 3-adic Selmer corank for
  `J(H3)` (root number `+1`). The lower rank bound of two and the `(1-zeta)` descent upper
  bound of four on the corank leave two or four. A sharper 3-adic Selmer corank bound of three
  proves `rank J(H3)(Q) = 2` without a finiteness assumption on Sha. A direct Mordell–Weil rank
  bound of two also suffices.

## Argument

1. `J(H2)` is Q-isogenous to `A+`, the trace-zero part of `Res_{K/Q} E+`. Here
   `K = Q(1090999^(1/3))`, `E+: y^2 = x^3 + (3x + t)^2` and `t = 4(q-p)/q`. Selmer coranks are
   isogeny invariant and compatible with restriction of scalars. Hence
   `rk_3(J(H2)/Q) = rk_3(E+/K) - rk_3(E+/Q)`.
2. `E+` has the rational 3-torsion point `T = (0, t)`. Let `phi: E+ -> E' = E+/<T>` be the Velu
   isogeny. Its normalisation is checked through the period lattices. For an isogeny of degree
   `p`, `rk_p(E/F)` is congruent mod 2 to `sum_v ord_p(#coker phi_v / #ker phi_v)` (Cassels; see
   T. Dokchitser, *Notes on the parity conjecture*, §4,
   [arXiv:1009.5389](https://arxiv.org/abs/1009.5389)). The local terms are:
   - at `v` not above 3: the Tamagawa ratio `c_v(E')/c_v(E+)`;
   - at `v | 3`: additionally `N(v)^{ord_v phi'(0)}`, where `phi'(0) = u_v(E')/u_v(E+)` comes from
     the scalings to minimal models (Schaefer);
   - at each archimedean place: `1/3` (`T` is real).
3. `h2_rank_parity.gp` gives an even sum over Q for all three factors. Over K it is **odd for
   H2**, and even for H1 and H3. Control: `J(H1)` has certified rank 2 and Selmer bound 2, so its
   corank is 2, and the computation does give even.
4. Bounds:
   - The corank is at least the rank, which is at least 2 (`phi(A)`, `phi(B)`).
   - It is at most 3. The `(1-zeta)`-Selmer group over `Q(zeta)` has dimension 5, and
     `J[1-zeta]` has dimension 2, so the `Z_3[zeta]`-corank `r` of `Sel_{lambda^oo}` is at most 3.
   - `rk_3(J/Q) = r`, because the twist `J^(-3)` is Q-isogenous to `J` (via `lambda`, below).
   - An odd corank in `[2, 3]` must be 3.

## Structure found on the way

- **Rational points of `J(H2)` are `lambda`-divisible modulo torsion.** Complex conjugation splits the
  `(1-zeta)`-Selmer group from `zeta_descent.selmer` (`h2_rank_sigma.py` -> `h2_rank-sigma.log`):
  - `Sel^+` (dimension 2) is exactly the torsion image;
  - `Sel^-` has dimension 3.

  Hence `J(Q) ⊂ lambda J^(-3)(Q) + torsion`. Here `J^(-3)` is the Jacobian of
  `-3h^2 = v^6 + (4p-2q)v^3 + q^2`, which has no real points.
- **The same divisibility on the elliptic side.** `PA + 2T = phihat(QA)` and
  `PB + 2T = phihat(QB)` for points `QA, QB` of `E'(K)` (`h2_rank_points.gp`). Their canonical
  heights over K are `17.29` and `23.19`, against `51.9` and `69.6` on `E+`.
- **A plane cubic model of `E'`.** `E'` is `C1: n^3 - m^3 - 6mn = 2t`, with flex origin
  `O = (1:1:0)` and `E'(Q) = {O}`.
  - A rational point `(X:Y:Z:W)` of `C10` gives `(m, n) = (YZ/(XW th), 2Y/X + Z/(W th))`, where
    `th^3 = 1090999`. QA and QB come from the rows A and B.
  - Every point of `E'(K)` has trace `O`, so its conjugates lie on a rational line. The line for
    QA is `288m - 660n + 3025 = 0`.
  - Pure-cubic sections are classified by a rational Hessian pair `(h1, h2)` on the line, with
    `G(h1) * Hs(h1)` a square (`Hs = G - 1147 abc`). The family `abc = 0` is exactly the image of
    `H2(Q)`.
- **Candidates for the third generator.** The tame part of the `phi`-Selmer group of `E'(K)`
  (`h2_rank_selmer.gp`) has dimension 5 and contains `alpha(QA)` and `alpha(QB)`. The local
  conditions above 3 are not imposed. If `Sha[phi] = 0`, the true group has dimension 3.

## Negative searches

- `H2(Q)` with `|num|, den <= 2*10^5` (PARI `hyperellratpoints`): only the known points.
- No rational line with section field `K` was found, other than those of `±QA` and `±QB`, in
  three searches:
  - Hessian points with `abc != 0` up to height 5000;
  - the `abc = 0` families up to 600–2000;
  - the family through `O` up to 1500.

  Calibration shows that the Hessian height is small only for the `abc = 0` family. For `QA+QB`
  it is about `4*10^13`, so this search only covers special points.

## Remaining step to prove rank 3

Find `Q3` in `E'(K)` outside `<QA, QB>`, then append it to `PTS` in `h2_rank.gp`. That script
certifies independence by mod-2 images (`E+(K)[2] = 0`). Two descents were tried:

- **2-descent over K.** Simon's `ell.gp` stalls on factoring a 127-digit cofactor of its
  polynomial discriminant. A plain `bnfinit` of the degree-9 field `K(E[2])` (root discriminant
  `1.6*10^7`) did not finish in 40 minutes.
- **`phi`-descent.** `M = K(sqrt(-3))` has regulator `4.2*10^7` and
  `Cl(M) = [6,6,3,3,3,3,3]`. Before the coverings can be searched, the Selmer class
  representatives need LLL reduction with log-weights of size about 10^3–10^8.

With Magma, `TwoDescent` or `ThreeDescent` of `E'` over `K`, followed by a point search on the
coverings, is the direct route.

## Reproduce

```
python3 -m venv /tmp/h2venv && /tmp/h2venv/bin/pip install cypari2    # PARI 2.19
/tmp/h2venv/bin/python -I h2_rank_run.py h2_rank_parity.gp   # parity, ~1 min   -> h2_rank-parity.log
/tmp/h2venv/bin/python -I h2_rank_run.py h2_rank.gp          # model, points, root numbers -> h2_rank.log
/tmp/h2venv/bin/python -I h2_rank_run.py h2_rank_selmer.gp   # tame phi-Selmer, ~3 min -> h2_rank-selmer.log
python3 -B h2_rank_sigma.py 1                                 # Sel^+/Sel^- split, pure Python -> h2_rank-sigma.log
```
