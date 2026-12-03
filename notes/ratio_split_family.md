# One split prime: a mod-9 cubic-residue test beyond the inert family

Lean file: [RatioSplitFamily.lean](../lean/RatioSplitFamily.lean), with log
[ratio_split_family_lean.log](../evidence/ratio_split_family_lean.log).
- The log records a clean sequential build of the whole import closure from empty oleans, with
  the sha256 of every source.
- Pinned Lean 4.33.1, no errors or warnings.
- All 17 printed results use only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`. The two finite tests use kernel `decide`.

`RatioDescentFamily.lean` is unchanged.

Survey (Python and PARI, external evidence only):
[ratio_split_family_scan.py](../evidence/ratio_split_family_scan.py), output
[ratio_split_family_scan.log](../evidence/ratio_split_family_scan.log).

## Results (unconditional)

| Lean | Statement |
|---|---|
| `minimal_of_noPoint` | If `¬ PositivePoint 3 (k³)` and `k ≥ 2`, then `0, 3, k³, k³+3` is a minimal non-realizable offset set (`RectangleProperSubsets.minimal`). |
| `minimal_0_1_3` | The same for `0, 1, 3, 4` (ratio 3, `k = 1`). |
| `inertMembers_cert` | Kernel certificates, by explicit prime factorizations, for all 16 inert-family `k ≤ 400`: `1, 2, 11, 17, 23, 41, 46, 80, 82, 173, 227, 257, 290, 293, 334, 382`. |
| `grid_inertMembers`, `minimal_inertMembers` | For each of these `k`: the grid exclusion of `3/k³` and `k³/3`, and the minimal rectangle (`k ≥ 2`). |
| `family_three_cube_split` | Family theorem with one split prime, below. |
| `no_positivePoint_3_343`, `grid_3_343`, `minimal_0_3_343` | `k = 7`. Ratios `3/343` and `343/3` are impossible in every sorted rational cube grid, and `0, 3, 343, 346` is minimal. |
| `no_positivePoint_3_2197`, `grid_3_2197`, `minimal_0_3_2197` | `k = 13`: the same for `3/2197`. |

- `k = 7` and `k = 13` are outside the inert family. Their `κ = 8k³(9 − k⁶)` contains the split
  prime `q = k`:
  - `κ = 2⁶·5·7³·17·173` for `k = 7`;
  - `κ = 2⁷·5²·11·13³·1097` for `k = 13`.
- Completeness of the inert list below 400 is a computation (scan log); Lean certifies only the
  listed members.

## The family theorem

`family_three_cube_split k x`. Hypotheses:
- `3 ∤ k`;
- `q = N(π)` is prime, where `π = x₁ + x₂ζ`;
- every prime factor of `k(9 − k⁶)` is `≡ 2 (mod 3)` or equals `q`;
- `Test9 π` holds.

Conclusion: `E(3, k³)` has no rational point with `X > 0`. Three new ingredients feed the
existing `RatioDescentFamily.no_point`, together with `S1_cube` and the uniform 3-adic
termination:

- **`class_split`.** Unique factorization in `ℤ[ζ]` gives `L₁ = s ζ^i ρ (√−3)^j γ³` with
  `ρ ∈ {1, π, π², π̄, π̄²}`.
  - Strip the inert primes, `π`, `π̄` and `λ`.
  - A prime of `ℤ[ζ]` dividing `q` is associated to `π` or `π̄`.
  - `split_pow` reduces `π^a π̄^b`.
- **`local9`.** This is the 3-adic condition on `H : t³ − v³ − 6ntvw = 72nw³`, for every `n`
  with `3 ∤ n`.
  - Every primitive point has `3 ∣ w`; the case `3 ∤ w` dies modulo 27.
  - Then `t = v + 3m`, `m = 2nw' + 3n'`, and one more digit of `H`, modulo 81, gives
    `n' ≡ nw' (mod 3)`.
  - Hence `L₁/√−3 ≡ (v + 6nw' + 6n') + 0·ζ (mod 9)`: a rational unit modulo 9.
  - The alternative `j = 0` would put `L₁ ≡ c√−3 (mod 3)` on a `λ`-unit class, which `Test9`
    also excludes.
- **`Test9 π`.** This is the explicit finite test. For each nontrivial `ζ^i ρ` and each
  `γ mod 9`, the product `ζ^i ρ γ³` is not `≡` a rational unit (mod 9). The kernel decides it
  over 1215 cases.

**Cubic-residue meaning (observed, not proved in Lean).** For all 76 values `k ≤ 400` with
exactly one split prime `q`, `Test9 π_q` passes exactly when 3 is a cubic non-residue mod `q`.
This is the classical condition `4q ≠ x² + 243y²`.
- Passing `q`: 7, 13, 31, 37, 43, 79, 97, 109, 163, 373.
- Failing `q`: 61, 67, 73, 103, 997, …

The equivalence is consistent with cubic reciprocity, but Lean only uses the finite test.

## Scope of the test (computation)

- Up to 400 there are 76 values `k` with exactly one split prime. Nineteen pass `Test9`:
  `k = 7, 13, 26, 28, 31, 35, 37, 62, 74, 86, 97, 109, 163, 208, 224, 343, 373, 377, 395`.
- Lean proves `k = 7` and `k = 13`. Every other passing `k` needs only its factor list and one
  `decide`.
- PARI, single-split `k ≤ 40`:
  - every passing `k` (7, 13, 26, 28, 31, 35, 37) has rank 0;
    - for `k = 28` and `k = 37`, the 2-descent only gives the bound `[0, 2]`;
  - every failing `k` (5, 8, 10, 22, 29, 32, 34, 40) has rank 1.
  - So the test is sharp on this range. When it fails the surviving class is a genuine point,
    not a missing local condition.

## Remaining conditional classes

- No unconditional infinite family is claimed. The theorem's hypotheses are explicit and
  decidable for each `k`.
- With two or more split primes, `Test9` imposes only two conditions on a larger class group.
  - Example: `k = 19`, `q = 19, 73`, rank 1.
  - Further classes need local conditions at the split primes themselves (Rédei-type cubic
    residue symbols). These are not formalized here.
- When 3 is a cubic residue mod `q`, the class `ζ^i ρ` passing the test was a genuine
  rank-one point in every case checked. No local test can remove it.
