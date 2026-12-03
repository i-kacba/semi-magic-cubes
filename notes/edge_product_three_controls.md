# 3-adic controls for the 25 class patterns

**Status.** Kernel-checked in Lean, at the single place 3. This is the realizability direction
for the table in [edge_product_three_adic.md](edge_product_three_adic.md). It is not a global
realization and says nothing about other primes.

For each of the 25 labelled patterns (empty, the nine blocks, the six pairs of full lines, the
nine "all but one"), [EdgeProductThreeControls.lean](../lean/EdgeProductThreeControls.lean) gives six
integer marks. Their nine cells `r_i - c_j` are positive, pairwise distinct and strictly
increasing along rows and columns. Each cell has a cube root in `ℤ_3`, unique there. With these
roots, every rectangle edge product equals `9·s⁴` or `27·s⁴` for some nonzero `s ∈ ℤ_3`, and
the class-27 rectangles form the given pattern (`three_adic_controls`, `controls_cover`).

The marks are those of `binary_marks` in
[edge_product_three_adic.py](../evidence/edge_product_three_adic.py), one binary tree per pattern; no tree or
pattern enumeration is repeated. [edge_product_three_controls.py](../evidence/edge_product_three_controls.py)
turns them into exact certificates, and `--lean` prints the data block. `grid_realize` derives
the realization from such a certificate:

- Hensel at 3: if `w³ ≡ u (mod 3^K)` with `3 ∤ w` and `K ≥ 3`, the cube root of `u` agrees
  with `w` modulo `3^(K-1)`.
- Each approximate edge is `3^v·o` with `3 ∤ o` and `v + 2 ≤ K`, so the true edge is
  `3^v·o·(1 + 3t)`.
- Per rectangle, `∏ o ≡ 1 (mod 3)` and `Σ v ≡ 2` or `3 (mod 4)`. Since `1 + 3ℤ_3` consists of
  fourth powers, the product is `9·s⁴` or `27·s⁴`.

The certificates use working precisions `K` from 13 to 25 and marks below `3^39`.

Check (about 15 s): from `.oma/formal-conjectures`, run
`lake env lean ../semi-magic-cubes/EdgeProductThreeControls.lean`. It imports Mathlib only.
