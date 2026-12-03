# No allowed root grid over 𝔽₁₆₂₁

Lean file: [RowUnit1621.lean](../lean/RowUnit1621.lean), imports Mathlib only. Standard axioms only, no
`sorry` or `native_decide` ([log](../evidence/row_unit_1621_lean.log), `lake env lean`, Lean 4.33.1, 67 s).

**Statement.** Let `z ∈ ZMod 1621` satisfy `z²+z+1 = 0`, so `z = 1436` or `z = 184 = 1436²`.
A pair of roots is allowed, `Allowed z a b`, when `a³ ≠ b³` and `(a−zb)¹⁶² = (a−z²b)¹⁶²`. In
other words, `(a−zb)/(a−z²b)` is a tenth power in `𝔽₁₆₂₁ˣ`, since `1620 = 10·162`. A pair with
one zero end and one nonzero end is always allowed.

```lean
theorem no_allowed_grid {z : ZMod 1621} (hz : z ^ 2 + z + 1 = 0) (g : Fin 3 → Fin 3 → ZMod 1621)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (hrow : ∀ i j k, j ≠ k → Allowed z (g i j) (g i k))
    (hcol : ∀ i j k, i ≠ k → Allowed z (g i j) (g k j)) : False
```

The theorem needs no normalization. `hadd` is the last field of `ResearchClaims.SortedRootGrid`,
and either prime above 1621 in `ℤ[ζ]` can supply `z`.

**Proof.**

1. **Choose `z`.** The two roots give the same relation with its sides swapped, so the proof
   works with `z = 1436`.
2. **Normalize.** The top row has at most one zero, so after swapping columns 0 and 1 we may
   assume `g 0 0 ≠ 0`. Scaling by `(g 0 0)⁻¹` then makes the corner `1`.
3. **Corner triples.** Each interior cell `b = g i j`, with column head `x = g 0 j` and row
   head `a = g i 0`, gives a corner triple `(x,a,b)`. Here `x` and `a` are allowed with `1`,
   `b³ = x³+a³−1`, and `b` is allowed with `x` and with `a`.
4. **Kernel enumeration.** The kernel enumerates over residues with `decide +kernel`:
   - `nbrs_eq` checks the 160 neighbors of `1`.
   - `cands_complete` checks a bit-packed cube-root table: every `b` lies among `r, 1436r, 184r`
     for the stored root `r` of `b³`.
   - `triples_eq` checks all 335 corner triples over the 160² head pairs.
   - `rows_eq` checks all 60 rows `(x,y,a,b,c)`. Each row joins two triples with the same `a`
     that satisfy `x~y` and `b~c`.
   - `rows_misfit` checks that no two rows with the same head row have `a~a'`, `b~b'` and
     `c~c'`.

`residue_core` is the residue form of the theorem. `allowed_val` and `cube_val` convert field
facts to residues.

**Counts.** These match the independent search: 1689 head rows `(1,x,y)` with `x<y`, and 30
rows with `x<y` (60 counting both orders), with no compatible pair.
[row_unit_1621.py](../evidence/row_unit_1621.py) mirrors the Lean checker and regenerates the data block
(`--write`). It also checks the corner triples against a brute-force run over all `b`.

```
python3 -B row_unit_1621.py
cd .oma/formal-conjectures && lake env lean ../semi-magic-cubes/RowUnit1621.lean
```

**Scope.** This is a purely local statement over `𝔽₁₆₂₁`. Deriving `Allowed` for the pairs of an
integer grid from its row and column unit structure is a separate arithmetic bridge, not covered
here.
