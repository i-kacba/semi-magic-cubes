# Nine rectangle products at 2

**Result.** The prime 2 removes none of the 25 labelled patterns of
[the 3-adic classification](edge_product_three_adic.md). Each pattern has a
positive integer additive grid whose nine cells are 2-adic cubes and whose
nine rectangle products lie in `9·Q₂^{*4}` or `27·Q₂^{*4}` exactly as the
pattern prescribes. This is kernel-checked: `two_adic_controls` and
`controls_cover` in [EdgeProductTwoAdic.lean](../lean/EdgeProductTwoAdic.lean), with
only the standard axioms ([log](../evidence/edge_product_two_adic_lean.log)).

**Scope.** This concerns only the restricted case where every product is
in class 9 or 27. It does not classify which other class-27 sets occur
at 2. The global question is untouched.

## Slope criterion for one rectangle

For roots with `a³+d³=b³+c³` put `m=b+c−a−d`, `n=b²+c²−a²−d²` and
`P=(b−a)(c−a)(d−b)(d−c)`, so `12P=m⁴(1+3z²)` with slope `z=n/m²`.
Since `1/12 ≡ 2⁻²·11` modulo `Q₂^{*4}`, the class of `P` is read from
`1+3z²`:

| `z` in `Q₂` | `1+3z²` | class of `P` |
| --- | --- | --- |
| unit, `z ≡ ±1 (mod 32)` | `4w`, `w ≡ 1 (mod 16)` | 27 |
| unit, `z ≡ ±11 (mod 32)` | `4w`, `w ≡ 11 (mod 16)` | 9 |
| `v₂(z)=−k`, `k ≥ 3` odd, unit part `≡ ±3 (mod 8)` | `4^{−k}·(3ζ²+4^k)` | 9 |
| all other `z` | | neither |

For a unit `z` with `z² ≡ 1+8s (mod 64)` one has `(1+3z²)/4 ≡ 1+6s (mod 16)`,
and `P ≡ w·11`; so `s ≡ 0` (`z ≡ ±1 mod 32`) gives 27 and `s ≡ 7`
(`z ≡ ±11 mod 32`) gives 9. The other rows are the same residue computation. The script checks the table
exhaustively over residues. The necessity direction, which is what an
exclusion would use, is proved for rational rectangles in integer form:
`rectangle_class27` and `rectangle_class9` (write `m=2^μ m'`, `n=2^ν n'`
with odd parts; class 27 forces `ν=2μ` and `n'² ≡ m'⁴ (mod 64)`).

## Positive controls

Write the cells as `r_i−c_j`. A cell of 2-adic valuation `3k` and odd part
`u` is a 2-adic cube. Its root is `2^k w` for any `w` with
`w³ ≡ u (mod 2^K)`, up to `O(2^{K+k})` (Hensel, and `ρ²+ρw+w²` is a unit).
An edge `δ` known to precision `2^K` with `v₂(δ)+4 ≤ K` has a determined
class, since `1+16Z₂ = Z₂^{*4}`. Four base grids, one per symmetry orbit,
were found by local search over 2-adic crosses. Their classes are constant
on `marks + 2^N Z₂⁶` with `N = 12, 28, 61, 74` for the empty, block,
two-lines and all-but-one patterns. Permuting rows and columns and
transposing gives every labelled pattern. Lifting the marks mod `2^N` to
integers with `0 < r_i−c_j` increasing along rows and columns then gives
the 25 positive controls.

`grid_realize` turns such a finite certificate into nine roots in `ℤ₂`
(Hensel for cube roots and for fourth roots of `1+16t`). The 25 certificates
are checked by `decide +kernel`. The script recomputes every class
independently at precision `2^400` and cross-checks each one against the
slope criterion.

```
python3 -B edge_product_two_adic.py
cd .oma/formal-conjectures && lake env lean ../semi-magic-cubes/EdgeProductTwoAdic.lean
```

[Script](../evidence/edge_product_two_adic.py) · [Output](../evidence/edge_product_two_adic.log)

**Remark (not formalized).** The 2-adic and 3-adic controls are both open
conditions on the six marks. By the Chinese remainder theorem, plus large
positive shifts, each of the 25 patterns is therefore realized
simultaneously at 2, at 3 and at the real place by one positive integer
grid of 2- and 3-adic cubes. Excluding any pattern needs other primes or
a global argument.
