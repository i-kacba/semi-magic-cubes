# The six-gap divisor is exact

`2^6·3^6·7^4·13^2` divides the product of the six axial cube gaps of every
integer cube grid. That is proved in `SixGapProduct.lean`. This note proves
the converse half, in the local fields:

- no exponent can be raised at 2, 3, 7 or 13;
- no other prime is forced at all.

Both are kernel-checked with only the standard axioms
([log](../evidence/six_gap_sharpness_lean.log)). Each witness is a positive additive
integer value grid `y_ij = A_i + B_j` with nine distinct cells, and every
cell has an actual cube root in `ℤ_[p]`.

**Gap product.** `gapProduct y` is the signed product of the three column-0
value gaps over row pairs `01, 02, 12`, times the three row-0 value gaps over
column pairs. Every row of an additive grid has the same three gaps, and so
does every column. `gapProduct_cubes` unfolds it on cube values `g³` of an
integer root grid to six cube differences, written the same way as the
expression defining `SixGaps.gapProduct`. The file does not import that
declaration; the cross-file identification is separate.

## Sharp exponents at 2, 3, 7, 13

`sharp_two`, `sharp_three`, `sharp_seven`, `sharp_thirteen` in
[SixGapSharpness.lean](../lean/SixGapSharpness.lean):

| `p` | grid `y` | gap product | `v_p` |
|---|---|---|---|
| 2 | `[[513,521,504],[457,465,448],[576,584,567]]` | `−513874368` | 6 |
| 3 | `[[19898,19682,19656],[19952,19736,19710],[20412,20196,20170]]` | `−17352305118720` | 6 |
| 7 | `[[330,351,349],[337,358,356],[323,344,342]]` | `−547428` | 4 |
| 13 | `[[2179,2192,2183],[2205,2218,2209],[2198,2211,2202]]` | `1618344` | 2 |

The grids adapt the offsets in
[global_descent_determinant.md](global_descent_determinant.md#prime-factors-forced-in-the-gap-product).
All nonzero cells of those tables are already local cubes. Their defects:

- repeated values at all four primes;
- zero cells at 2 and 3;
- nonpositive cells at 2, 3 and 13.

Perturbations by multiples of `p`-powers, found by a small search, remove the
zero and repeated cells. The new offsets are `A=(0,−56,63), B=(1,9,−8)` at 2,
`A=(−27,27,487), B=(242,26,0)` at 3, `A=(0,7,−7), B=(−13,8,6)` at 7, and
`A=(−13,13,6), B=(−5,8,−1)` at 13. A common shift of `A` by a multiple of a
large `p`-power then makes every cell positive, without changing any gap or
any cell's cube class.

A cell `p^{3k}u` is a cube once `a³ ≡ u` holds modulo `p` (for `p ≠ 3`) or
modulo 27 (for `p = 3`), with `p ∤ a`, by Hensel's lemma. At 3 the derivative
`3a²` has norm `1/3`, which is why the modulus is 27. The exact valuation
comes from `p^e ∣ Δ` and `p^{e+1} ∤ Δ`.

## No other prime is forced

`noFurtherForcedPrime` in [SixGapUnforced.lean](../lean/SixGapUnforced.lean) proves
`NoFurtherForcedPrime`. It follows from `unforced_all`, which adds
positivity: every prime `p ∉ {2,3,7,13}` has such a grid with
`p ∤ gapProduct y`.

- **Lifting (`lift`).** Take residues for any `p ≠ 3`, with distinct row
  residues, distinct column residues and nine sums that are nonzero cubes
  mod `p`. The cells `α'_i + β'_j + 2p(i+3j)`, with `α', β'` the least
  residues, are then positive and distinct. They are cubes by Hensel, and
  the six gaps are units.
- **`p ≡ 2 (mod 3)`, `p > 5` (`unforced_two_mod_three`).** Use residues
  `0,1,2` and `1,2,3`. Fermat's little theorem makes `s^{(2p−1)/3}` a cube
  root of `s` mod `p`.
- **Every `p ≥ 67` (`unforced_large`), by double counting.** Cubing has
  fibres of size at most 3, so there are at least `(p−1)/3` nonzero cubes
  (`card_cubes`). Each column residue therefore meets that many row residues
  whose sum with it is a nonzero cube. If no three rows shared three columns,
  `p·C(m,3) ≤ 2·C(p,3)` would follow (`exists_triple`). That fails for
  `p ≥ 67` (`choose_ineq`).
- **Explicit residue grids at 37, 43, 61.** These are lifted the same way.
- **Explicit integer grids at 5, 19, 31.** No zero-free residue grid exists
  at these primes, so each grid has a cell of valuation 3: `750 = 5³·6`, and
  matched zero residues lifted to `p³` times a unit.

```
python3 -B six_gap_sharpness.py
```

[Script](../evidence/six_gap_sharpness.py) · [Output](../evidence/six_gap_sharpness.log). Check the two Lean modules,
in order, with the build recipe in the [README](README.md) (`SixGapSharpness`, then
`SixGapUnforced`).
