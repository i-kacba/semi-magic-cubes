# The primitive row census as an exact bounded obstruction

Completeness of the row-class census of [witness_search.md](witness_search.md) §§15–16 (`witness_search_row_classes.py`). Formal statements in [PrimitiveRowCensus.lean](../lean/PrimitiveRowCensus.lean) and [PrimitiveRowCensusBox.lean](../lean/PrimitiveRowCensusBox.lean). Both are pinned to Lean 4.33.1 and formal-conjectures `9097e2f`; check logs: [census](../evidence/primitive_row_census_lean.log), [box](../evidence/primitive_row_census_box_lean.log). Neither file uses `sorry` or `native_decide`, and the axioms are at most `propext`, `Classical.choice` and `Quot.sound`. The certificate generator is [primitive_row_census_box.py](../evidence/primitive_row_census_box.py).

## What the census computes, and why it is exact

A row is `r = (x, y, z)` with `H = y³ − x³`, `K = z³ − x³` and content `g = gcd(H, K)`. It is primitive (`Row.Prim`) when `0 < x < y < z` and `gcd(x, y, z) = 1`. The census uses the shape `(H/g, K/g)` and the base `x³/g`.

| Census step | Lean | Statement |
|---|---|---|
| reported denominator `g / gcd(g, x³)` | `Row.Prim.census_den`, `Row.Prim.base_den` | for a primitive row it equals `g`, and `x³/g` is already reduced |
| row ↔ admissible base | `Row.Prim.atBase`, `row_of_atBase`, `base_inj` | primitive rows of shape `(m, n)` are exactly the admissible bases `AtBase [0,m,n] T` of `PrimitiveRowFibers`, one to one |
| collision key `(y³−x³)/(z³−x³)` | `shape_eq_iff_key`, `shape_eq_iff_proportional` | one shape ⇔ `H₁K₂ = H₂K₁` ⇔ the gap pairs are proportional |
| class test `is_cube(den₁·den₀²)` | `cube_div_iff` | `den₁/den₀` is a rational cube ⇔ `den₁·den₀²` is an integer cube |
| collision in one class | `collision_iff_gaps`, `collision_iff_scale` | one shape and one cube class ⇔ some `t > 0` makes the row `t·r` have exactly the two gaps of `s` |
| proportional rows | `eq_of_proportional` | two primitive rows that differ by a positive rational factor are equal |

## The bounded obstruction

- `CensusTriple N` says there are three distinct primitive rows with `z ≤ N`, all of one shape, whose contents lie in one rational cube class.
- `BoundedSolution N` says there are three distinct positive rational rows over one gap pair `0 < H < K`, and each is a positive multiple of a primitive integer row with `z ≤ N`.
- `bounded_iff N : BoundedSolution N ↔ CensusTriple N`. The census triple is exactly the bounded obstruction, including primitivity of each row and positivity and distinctness of the three rows.
- `start_normal`: every positive row of a gap pair is a positive multiple of a primitive integer row. The proof goes through `primitive_shape`, `PrimitiveRowFibers.scaled_row` and `row_of_atBase`.
- `official_iff_exists_bounded` and `official_iff_exists_census`: the official statement is equivalent to `∃ N, CensusTriple N`.
- `census_iff_bases`: `CensusTriple N` is exactly the data of `PrimitiveRowFibers.official_iff_three_denominators` whose largest cell `num + den·n` is at most `N³`.
- `census_slopes` and `official_of_census_slopes`: a census triple is three distinct slopes `(y − x)/(z − x)` on the single quartic of `SlopeQuarticFibers`, with `k = K/H` of the first row. This route recovers the official square through `official_iff_three_slopes`, as a cross-check.

## Kernel-checked box `z ≤ 40`

The box gives `no_census_triple_40 : ¬ CensusTriple 40` and `no_bounded_solution_40 : ¬ BoundedSolution 40`.

- **Coverage** (`enum40`, `enum_sound`). The kernel enumerates every `x < y < z ≤ 40` and tests primitivity. For each primitive row it recomputes the exact shape and checks that the row's code is in the bucket for the shape's hash. Nothing about the table is trusted.
- **Bucket test** (`buckets40`, `no_triple_of_checks`). No code may have two other codes with the same exact key whose class is not excluded. A class is excluded only by a prime `p ≡ 1 (mod 3)`, `p ≤ 199`, at which `g₀g₁²` is a nonzero non-cubic residue (`nonCube_sound`, via Fermat in `ZMod p`). `no_triple_of_checks` is proved for an arbitrary table and an arbitrary `N < 4096`.
- **Control** (`control_pair`). The box contains a same-class pair: the taxicab rows `(2, 9, 33)` and `(15, 16, 34)` have the same gaps `(721, 35929)`.
- **Cost.** 23 s and a cgroup peak of 2.26 GB under a 3 GiB cap. The data string has SHA-256 `c86a30f96782625c9fc38bed467a9f44e05ed612fad27b2a1dbc43bf3b197f12` (`primitive_row_census_box.py 40 11`).

## Census counts and the certified shape (1,513)

`witness_search_row_classes.py` agrees with an independent exact brute-force count at two bounds:

| Bound | Primitive rows | Shapes with ≥ 2 rows | Same-class pairs | Triples |
|---|---|---|---|---|
| `N = 40` | 8,410 | 3 | 1 | 0 |
| `N = 120` | 235,258 | 60 | 1 | 0 |

The table counts above remain computational. On the specific shape `(1, 513)`, `PrimitiveRowCensus513.mem_iff` proves that `(1, 8, 64)`, `(15, 16, 72)` and `(9, 16, 120)` are exactly the primitive rows through height 120. Their contents 511, 721 and 3367 represent distinct cube classes by `contents` and `same_class_iff`. [Complete shape certificate](../lean/PrimitiveRowCensus513.lean) · [Kernel output](../evidence/primitive_row_census_513_lean.log)

## Open

- `CensusBox4000Goal := ¬ CensusTriple 4000` is stated in Lean and not proved. The `z ≤ 4000` run and all of its counts are uncertified: 8,869,054,978 rows, 21,474 shapes, 233 same-class pairs and the float-key exactness argument.
- The per-row kernel design does not scale. A prototype at `N = 80` (69,256 rows) took 7 minutes and 7–10 GiB, then failed on `maxRecDepth`. A certificate for 4,000 needs a different design, for example compact partitioned certificates or a mathematical reduction of the candidate shapes.
