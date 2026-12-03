# Nine rectangle products at 5

**Result.** The prime 5 removes none of the 25 labelled patterns of
[the 3-adic classification](edge_product_three_adic.md). All four symmetry
orbits occur: empty, block, two lines and all but one. For every labelled
pattern there is a positive integer six-mark grid `r_i−c_j` with nine
distinct cells, increasing along rows and columns. Its cells have actual
5-adic cube roots, and its nine rectangle edge products lie in
`9·Q₅^{*4}` or `27·Q₅^{*4}` exactly as the pattern prescribes. This is
kernel-checked: `five_adic_controls` and `controls_cover` in
[EdgeProductFiveAdic.lean](../lean/EdgeProductFiveAdic.lean), with only the standard
axioms ([log](../evidence/edge_product_five_adic_lean.log)). Since these are explicit
realisations, no 5-adic obstruction exists for any of the 25 patterns, at
any valuations.

**Scope.** This is the restricted case where every product is in class 9 or
27. It does not classify the class-27 sets outside the 25, and the global
question is untouched.

## Local classes at 5

`Z₅^{*4} = 1+5Z₅`, so the class of `P` in `Q₅^*/Q₅^{*4}` is its valuation
mod 4 and its unit part mod 5. Class 9 means valuation `≡ 0 (mod 4)` and
unit `≡ 4 (mod 5)`; class 27 means valuation `≡ 0 (mod 4)` and unit
`≡ 2 (mod 5)`. Cubing is bijective on `Z₅^*`, so a cell is a 5-adic cube
exactly when its valuation is a multiple of 3. Its root is `5^k w` for any
`w` with `w³ ≡ u (mod 5^K)`, up to `O(5^{K+k})`. Hensel applies because 3 is
a unit and `ρ²+ρw+w²` is a unit: the form `x²+xy+y²` has no nontrivial
zero mod 5. An edge known to precision `5^K` with valuation below `K` has a
determined class.

## Controls

One base grid per orbit came from explicit 5-adic residue trees of the six
marks. Their classes are constant on `marks + 5^N Z₅⁶` with
`N = 15, 4, 19, 26` for the empty, block, two-lines and all-but-one
patterns. Permuting rows and columns and transposing gives all 25 labelled
patterns. Lifting the marks mod `5^N` gives the positive increasing
controls. `grid_realize` turns each finite certificate into nine roots in
`ℤ₅`, using Hensel for cube roots and for fourth roots of `1+5t`. The 25
certificates are checked by `decide +kernel`. The script recomputes every
class at precision `5^120`.

```
python3 -B edge_product_five_adic.py
cd .oma/formal-conjectures && lake env lean ../semi-magic-cubes/EdgeProductFiveAdic.lean
```

[Script](../evidence/edge_product_five_adic.py) · [Output](../evidence/edge_product_five_adic.log)

**Remark (not formalized).** The controls at 2, 3 and 5 are all open
conditions on the six marks. The Chinese remainder theorem and a large
positive shift therefore realise each of the 25 patterns at 2, 3, 5 and the
real place at once. A cut must come from another prime or a global argument.
