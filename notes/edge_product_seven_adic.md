# Nine rectangle products at 7

**Result.** The prime 7 removes none of the 25 labelled patterns of
[the 3-adic classification](edge_product_three_adic.md). All four symmetry
orbits occur: empty, block, two lines and all but one. For every labelled
pattern there is a positive integer six-mark grid `r_i−c_j` with nine
distinct cells, increasing along rows and columns, together with a choice of
actual 7-adic cube roots of its cells. With that choice, the nine rectangle
edge products lie in `9·Q₇^{*4}` or `27·Q₇^{*4}` exactly as the pattern
prescribes. This is kernel-checked: `seven_adic_controls` and
`controls_cover` in [EdgeProductSevenAdic.lean](../lean/EdgeProductSevenAdic.lean),
with only the standard axioms ([log](../evidence/edge_product_seven_adic_lean.log)).

A rational grid's roots are one of the 3⁹ branch choices of its cells'
7-adic cube roots. A 7-adic obstruction to a pattern would therefore have
to hold for every grid, every valuation and every branch. The explicit
realisations rule that out for all 25 patterns.

**Scope.** This is the restricted case where every product is in class 9 or
27. It does not classify the class-27 sets outside the 25, and the global
question is untouched.

## Local facts at 7

- **Cubes.** A nonzero 7-adic number is a cube exactly when its valuation is
  `3k` and its unit part is `±1 (mod 7)`. It then has three cube roots
  `7^k w ω^b`, where `ω ≡ 2 (mod 7)` is a cube root of unity in `Z₇`.
  Hensel applies because 3 is a unit and `ρ²+ρw+w²` is a unit whenever
  `ρ ≡ w (mod 7)`.
- **Fourth powers.** `Z₇^{*4}` is the set of units with square residue
  `1, 2, 4 (mod 7)`. So class 9 means valuation `≡ 0 (mod 4)` and a square
  unit residue, and class 27 means valuation `≡ 0 (mod 4)` and a non-square
  unit residue.
- **Fixing an edge's class.** An edge known to precision `7^K` with
  valuation below `K` has a determined class. The certificate fixes each
  branch through the approximate root `w` of each cell.

The [six-gap note](global_descent_determinant.md#prime-factors-forced-in-the-gap-product)
gives `7⁴ | Δ` for the product `Δ` of the six cube gaps of every integral
grid, by a written residue argument without a Lean certificate. It was used
only as an exploratory guide. All 25 controls are consistent with it, with
`v₇(Δ)` between 17 and 36. It gives no pattern obstruction.

## Controls

Base grids came from random 7-adic crosses with random branch choices. Each
orbit appeared between 5 and 130 times per run of 60,000 samples, the
all-but-one orbit least often. With one base grid per orbit and its
branches fixed, the classes are constant on `marks + 7^N Z₇⁶` with
`N = 9, 10, 9, 9` for the empty, block, two-lines and all-but-one patterns.
Permuting rows and columns and transposing, with the branches moving
along, gives all 25 labelled patterns. Lifting the marks mod `7^N` gives
the positive increasing controls. `grid_realize` turns each finite
certificate into nine roots in `ℤ₇`, using Hensel for cube roots and for
fourth roots of `a⁴+7t` with `a` a unit. The 25 certificates are checked by
`decide +kernel`. The script recomputes every class at precision `7^120`.

```
python3 -B edge_product_seven_adic.py
cd .oma/formal-conjectures && lake env lean ../semi-magic-cubes/EdgeProductSevenAdic.lean
```

[Script](../evidence/edge_product_seven_adic.py) · [Output](../evidence/edge_product_seven_adic.log)

**Remark (not formalized).** The controls at 2, 3, 5 and 7 are open
conditions on the six marks and the chosen branches. The Chinese remainder
theorem and a large positive shift therefore realise each of the 25 patterns
at all these places and the real place at once.
