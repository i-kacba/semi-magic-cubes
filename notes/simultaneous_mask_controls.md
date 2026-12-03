# One grid per mask at 2, 3, 5 and 7

**Status.** Kernel-checked in Lean for the four places 2, 3, 5 and 7 together. It is not a global
realization and says nothing about other primes.

For each of the 25 labelled 9/27 patterns, [SimultaneousMaskControls.lean](../lean/SimultaneousMaskControls.lean)
gives one set of six integer marks. The nine cells `r_i - c_j` are positive, pairwise distinct
and strictly increasing along rows and columns. These same cells have cube roots in `ℤ_2`, `ℤ_3`,
`ℤ_5` and `ℤ_7` whose nine rectangle edge products are `D` times a nonzero fourth power. The class
table `D` (entries 9 or 27) is the same at all four primes, and its class-27 rectangles form the
given pattern (`simultaneous_mask_controls`, `sims_cover`).

**Construction.** No tree or pattern enumeration is repeated. For each mask,
[simultaneous_mask_controls.py](../evidence/simultaneous_mask_controls.py) reads, from the four Lean files, the
local certificate with that class table in `EdgeProductTwoAdic`, `EdgeProductThreeControls`,
`EdgeProductFiveAdic` and `EdgeProductSevenAdic`. Each certificate depends on its cells only
modulo `p^(3k+K)`: the cell is `p^(3k)·u` with `w³ ≡ u (mod p^K)`, and the edge and class data
involve only the approximate roots `p^k·w`. CRT gives marks congruent to all four certificates'
marks, modulo the largest `p^(3k+K)` of each. Adding `(10+10i)·M` to `r_i` and `3j·M` to
`-c_j`, with `M` the product of the four moduli, orders the cells and makes them distinct.
`transfer` shows a congruent cell meets the same certificate with `u` replaced by
`cell/p^(3k)`, and the four existing `grid_realize` theorems then apply unchanged.

**Branches at 7.** The 7-adic roots are those fixed by the 7-adic certificate's approximate
roots `w`. In the convention of [edge_product_seven_adic.py](../evidence/edge_product_seven_adic.py), the
root in cell `(i, j)` is `7^k·w₀·ω^b`, where `w₀ ≡ ±1 (mod 7)` and `ω ≡ 2 (mod 7)` is the
Teichmüller cube root of unity. The branch table `b` for each mask is in
[simultaneous-mask-controls.log](../evidence/simultaneous-mask-controls.log) and in the Lean data comments.
At 2, 3 and 5 the cube roots are unique.

The CRT moduli lie between `10^32` and `10^77`.

**Check.** Build oleans of the four imported modules (each imports Mathlib only) into a private
directory `D`, then compile with `D` on `LEAN_PATH`. From `.oma/formal-conjectures`:
`lake env lean --root=../semi-magic-cubes -o D/X.olean ../semi-magic-cubes/X.lean` for
`X ∈ {EdgeProductTwoAdic, EdgeProductThreeControls, EdgeProductFiveAdic, EdgeProductSevenAdic}`,
then `LEAN_PATH=$LEAN_PATH:D lake env lean ../semi-magic-cubes/SimultaneousMaskControls.lean`.
The four modules take about 15 s each and this file about 7 s.
