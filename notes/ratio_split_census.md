# The split census for `E(3, k³)`, `k ≤ 400`

Lean file: [RatioSplitCensus.lean](../lean/RatioSplitCensus.lean), with log
[ratio_split_census_lean.log](../evidence/ratio_split_census_lean.log).
- Pinned Lean 4.33.1, one sequential low-priority job.
- The module compiles in under a minute with no errors or warnings.
- All 22 printed results use at most `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`. The finite checks use kernel `decide`; primality uses
  `norm_num`.
- Dependencies are a clean sequential build from empty oleans in this session. Their sources are
  byte-identical to [ratio_split_family_lean.log](../evidence/ratio_split_family_lean.log).
- `RatioSplitFamily.lean` and `RatioDescentFamily.lean` are unchanged.

Data generator: [ratio_split_census.py](../evidence/ratio_split_census.py), using PARI.
- `ratio_split_census.py` prints the census summary, saved in
  [ratio_split_census.log](../evidence/ratio_split_census.log).
- `ratio_split_census.py lean` prints the data blocks pasted into the Lean file.
- Lean re-checks every block. Nothing in the results depends on trusting PARI.

Notation: `N(k) = k(9 − k⁶)`, and the range is `1 ≤ k ≤ 400` with `3 ∤ k` (267 values).

## Results (unconditional)

| Lean | Statement |
|---|---|
| `test9_iff` | **Exact finite criterion.** `Test9 π ↔ (π mod 9) ∈ pass9`, a proved table of 45 of the 81 residues. |
| `pass9_assoc`, `test9_of_znorm` | The table is closed under the six units and under conjugation. So `Test9` depends only on the prime `q = N(π)`. |
| `assoc_of_znorm` | Two elements of `ℤ[ζ]` with the same prime norm are associates, possibly after conjugation. |
| `splitKs_eq`, `splitMembers_cert` | The 19 single-split members, each with an explicit factorization of `N(k)`. |
| `noPoint_splitMembers`, `grid_splitMembers`, `minimal_splitMembers` | For each member: `E(3, k³)` has no positive point; `3/k³` and `k³/3` are excluded in every sorted rational cube grid; `0, 3, k³, k³+3` is a minimal non-realizable rectangle. |
| `inert_complete` | `Inert k ↔ k ∈ inertMembers` (16 values). |
| `split_complete` | `SingleSplit k ↔ k ∈ splitKs` (19 values). |
| `coverage`, `census_partition` | Every one of the 267 values has a certificate. The four lists are disjoint with sizes `16 + 19 + 223 + 9`. |
| `cubic_match` | Finite range only: for each of the 124 census primes `q`, `Test9 π_q ↔` 3 is not a cube in `ZMod q`. |

The two criteria are exactly the hypotheses of the existing family theorems:
- `Inert k`: every prime factor of `N(k)` is `≡ 2 (mod 3)`. This is the hypothesis of
  `family_three_cube`.
- `SingleSplit k`: some `π` has prime norm `q ∣ N(k)`, every other prime factor of `N(k)` is
  `≡ 2 (mod 3)`, and `Test9 π` holds. This is the hypothesis of `family_three_cube_split`, plus
  `q ∣ N(k)`.
  - In words: `N(k)` has exactly one split prime, and its `π` passes the table. By
    `test9_of_znorm`, the choice of `π` does not matter.

Each criterion implies `¬ PositivePoint 3 (k³)` for every `k` with `3 ∤ k`, not only `k ≤ 400`.

Single-split members:

| `k` | 7 | 13 | 26 | 28 | 31 | 35 | 37 | 62 | 74 | 86 |
|---|---|---|---|---|---|---|---|---|---|---|
| `q` | 7 | 13 | 13 | 7 | 31 | 7 | 37 | 31 | 37 | 43 |

| `k` | 97 | 109 | 163 | 208 | 224 | 343 | 373 | 377 | 395 |
|---|---|---|---|---|---|---|---|---|---|
| `q` | 97 | 109 | 163 | 13 | 7 | 7 | 373 | 13 | 79 |

- Excluded ratios `3/k³`: `3/343`, `3/2197`, `3/17576`, `3/21952`, `3/29791`, `3/42875`,
  `3/50653`, `3/238328`, `3/405224`, `3/636056`, `3/912673`, `3/1295029`, `3/4330747`,
  `3/8998912`, `3/11239424`, `3/40353607`, `3/51895117`, `3/53582633`, `3/61629875`.
- Their reciprocals are excluded too.

## The residue criterion

`Test9 π` quantifies over `i < 3`, `a < 5` and all `γ mod 9`. Three facts reduce it:
- `cast9 (ζ^i · rep π a) = pzeta i · prep (π mod 9) a`, so the test depends only on `π mod 9`.
- The cubes of `ℤ[ζ]/9` are exactly the five residues `(0,0), (1,0), (3,6), (6,3), (8,0)`. Both
  inclusions are proved by `decide`.
- The kernel decides all `81 · 15 · 5` residue cases against the 45-element list.

Example: `π₃₇ = 7 + 3ζ ≡ (7, 3)` passes. `π₆₁ = 9 + 4ζ ≡ (0, 4)` fails.

## Certificates for rejected values

Each value outside the two member lists has one certificate. The 124 primes involved, the
largest being 61162987, are proved prime by `norm_num` in four chunks.

| List | Size | Certificate | Refutes |
|---|---|---|---|
| `failCerts` | 223 | `(k, q, π)`: a prime `q ≡ 1 (mod 3)` divides `N(k)`, `N(π) = q`, and `π mod 9 ∉ pass9`. | Both criteria. |
| `multiCerts` | 9 | `(k, p₁, p₂)`: two distinct primes `≡ 1 (mod 3)` divide `N(k)`. | Both criteria. |

Why the certificates refute the criteria:
- **`fail` against `SingleSplit`.** `SingleSplit` forces the norm of its `π'` to be `q`.
  - By `assoc_of_znorm`, `π'` is then a unit times `π_q` or `π̄_q`.
  - The table is closed under both, so `Test9 π'` fails.
- **`multi` against `SingleSplit`.** `SingleSplit` would force `p₁ = N(π') = p₂`.
- **Both against `Inert`.** Each certificate exhibits a split prime dividing `N(k)`.
- **Inert members against `SingleSplit`.** A norm is never `≡ 2 (mod 3)` (`znorm_mod_three`).

The generator picks whichever certificate needs the smaller primes. `multiCerts` covers
`k = 91, 133, 182, 217, 247, 259, 266, 301, 364`.
- Only `k = 91` and `k = 364` have no failing split prime: their split primes 7 and 13 both pass.
- Those two curves would need the Rédei-type conditions described in
  [ratio_split_family.md](ratio_split_family.md).

The 223 `fail` values include all 57 values `k` with exactly one split prime that fails the test.
Example: `k = 5`, `q = 61`, rank 1.
- That exactly 57 such values exist (76 single-split values minus 19 members) is computation
  only. Certifying "exactly one split prime" for a rejected `k` would need full factorizations
  with primes up to about `10¹⁸`.
- The Lean results do not need it: one failing split prime refutes `SingleSplit`.

## Cubic residues (finite range)

The general equivalence, `Test9 π_q` iff 3 is a cubic non-residue mod `q`, is consistent with
cubic reciprocity. Lean proves it here only for the 124 census primes (`cubic_match`):
- **Passing `q`** (7, 13, 19, 31, 37, 43, 79, 97, 109, 163, 373):
  `3^((q−1)/3) mod q ≠ 1`, hence not a cube. This is Euler's criterion, the direction that needs
  only Fermat.
- **Failing `q`**: an explicit cube root of 3 modulo `q`, for example `4³ ≡ 3 (mod 61)`.

Outside the census primes the equivalence stays a conjecture-level remark. No Lean statement
uses it.

## Remaining limits

- The census covers `k ≤ 400`. Infinitude of either family is not claimed.
- When two or more split primes all pass the table (`k = 91, 364` in this range), these methods
  do not exclude the `S2`-classes.
