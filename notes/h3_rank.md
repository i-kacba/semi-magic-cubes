# Rank of J(H3): attempt to certify rank 2

`H3: y^2 = x^6 - 2(p+q) x^3 + (q-p)^2` with `p = 152551`, `q = 8727992`. Quadratic Chabauty on
`Q13` needs `rank J(H3)(Q) = 2`.

## Result

The Mordell–Weil rank remains between two and four. The 3-adic Selmer corank is either two or
four, so finiteness of the 3-primary Tate–Shafarevich group would give Mordell–Weil rank two or
four.

- **Lower bound 2:** the points from rows A and B.
- **3-adic Selmer corank:** it is even ([h2_rank_parity.gp](../evidence/h2_rank_parity.gp)) and at most 4
  (`(1-zeta)`-Selmer dimension 6 minus `dim J[1-zeta]` = 2). So it is 2 or 4.
- **2-Selmer, conditional on GRH:** `RankBound(J) = 4` in Magma 2.29.

Both descents give an upper bound of four. If the rank is two, the `(1-zeta)`-Selmer group
carries two dimensions of `Sha[1-zeta]` over `Q(zeta)`. If the rank is four, the total rank on
`Q13` is six, beyond the quadratic Chabauty threshold of five that the two known
Néron–Severi classes give.

For comparison, the GRH 2-descent for `J(H2)` gives `RankBound = 3`. This agrees with the
3-adic corank 3 established in [h2_rank.md](h2_rank.md).

## Data

| quantity | J(H2) | J(H3) | source |
|---|---|---|---|
| `(1-zeta)`-Selmer dim, `Sel^+ / Sel^-` | 5, 2/3 | 6, 3/3 | `h2_rank-sigma.log`, [h3_rank-sigma.log](../evidence/h3_rank-sigma.log) |
| parity of 3-adic corank | odd | even | [h2_rank-parity.log](../evidence/h2_rank-parity.log) |
| 3-adic corank | 3 (proved) | 2 or 4 | |
| 2-descent `RankBound`, GRH | 3 | 4 | [h3_rank-magma.log](../evidence/h3_rank-magma.log) |
| known points, heights | 17.29, 23.19 (on `E'(K)`) | 17.287, 23.187 (on `J`) | [h3_rank_points.m](../evidence/h3_rank_points.m) |
| Kummer search, naive height ≤ 2200 | nothing new | nothing new | `h3_rank-magma.log` |

For H3 the conjugation eigenspaces of the `(1-zeta)`-Selmer group both have dimension three.
A sharper descent would have to identify which additional Selmer classes lie in the Kummer image.

## Why certification failed

Rank 2 would follow from either of these:

- **2-adic:** compute the actual dimension of `Sel^2(J(H3))` and the rank of its Cassels–Tate
  pairing. If the Selmer dimension is four, rational 2-torsion is trivial, and the pairing has
  rank two, the Mordell–Weil upper bound is two.
- **3-adic:** show the 3-adic Selmer corank is at most 3; parity then forces 2. This needs a
  second `(1-zeta)` or `phi`-descent, or the Cassels-Tate pairing on the `(1-zeta)`-Selmer group.
  `Sel^+` and `Sel^-` each contain one unexplained class.

None of this is available here:

- **Genus-2 Cassels-Tate pairing.** Magma 2.29 has it built in only for elliptic curves:
  2-coverings, and coverings for 2- or 3-isogenies. For genus 2 there is the package by Fisher
  and Yan, [TomAFisher/Cassels-Tate-pairing--Genus-2](https://github.com/TomAFisher/Cassels-Tate-pairing--Genus-2)
  (commit `56c26b9`), with `TwoDescentGenus2` and `CasselsTatePairingGenus2`. It cannot run on
  the public calculator: its intrinsics must be loaded with `Attach`, it is 72 kB against the
  50 kB input limit, and the 2-descent alone uses 32 of the 60 s. [h3_rank_ctp.m](../evidence/h3_rank_ctp.m)
  is the ready script for a local Magma.
- **Descent over K3 instead.** The elliptic-curve route would use `E+` over `K3 = Q((q-p)^(1/3))`,
  since `J(H3)` ~ the trace-zero part of `Res_{K3/Q} E+`. But `ThreeIsogenyDescent` and
  `ThreeIsogenySelmerGroups` reject curves not defined over Q. `TwoSelmerGroup(E+/K3)` exceeds
  the 60 s calculator limit (degree-9 class group). In local PARI, the same degree-9 `bnfinit`
  did not finish in 40 minutes for the analogous H2 field.
- **Cyclic-cover descent.** `RankBound(f, 3)` needs a squarefree `f`. The trigonal model
  `v^3 = x(x+p)^2(x+q)^2` has branch exponents 1, 2, 2, 1.
- **Unconditional 2-descent.** Without `SetClassGroupBounds("GRH")`, the class group proof does
  not finish in 60 s. Even with it, the result would only be 4.
- **Kummer search** to naive height 2200 (4000 exceeds the limit) finds only known points. That
  is too low for generators of canonical height ≥ 17.

To decide the rank, do one of the following with a full Magma licence or longer runtime:

- run [h3_rank_ctp.m](../evidence/h3_rank_ctp.m): the Fisher–Yan Cassels-Tate pairing on `Sel^2(J(H3))`.
  A computed upper bound of two gives `rank J(H3)(Q) = 2`, with the class group calculations
  conditional on GRH. A zero pairing leaves the Selmer upper bound unchanged.
- build the `phi`-Selmer coverings of `E+/K3` explicitly (as in [h2_rank_selmer.gp](../evidence/h2_rank_selmer.gp))
  and pass them to `CasselsTatePairing(cov1, cov2, phi)`, which accepts a general field;
- find two more independent points; this would prove rank 4 and close `Q13` as well.

## Reproduce

Magma (public calculator, 60 s limit, run from this directory):

```
curl -s --data-urlencode input@h3_rank_twodescent.m https://magma.maths.usyd.edu.au/xml/calculator.xml
curl -s --data-urlencode input@h3_rank_points.m     https://magma.maths.usyd.edu.au/xml/calculator.xml
python3 -B h2_rank_sigma.py 2 > h3_rank-sigma.log      # pure Python, uses zeta_descent.py
```

To check `h2_rank_parity.gp` (H1, H2, H3 parities):

- Existing cypari2 environment (PARI 2.19.1), re-checked on 2026-11-30 against
  `h2_rank-parity.log`:

  ```
  python3 -I h2_rank_run.py h2_rank_parity.gp
  ```

- Fresh environment:

  ```
  python3 -m venv /tmp/h2venv && /tmp/h2venv/bin/pip install cypari2
  /tmp/h2venv/bin/python -I h2_rank_run.py h2_rank_parity.gp
  ```
