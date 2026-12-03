# Exclusive diagonal sieve at scale 133

Setting: a row with gaps `H = 152551`, `K = 8727992`, primitive steps `q, t, v = q + t`
(`RowDifferenceLabelHeight.Differences`). Each step is `twist i · rootDen i³`, where
`twist 0 ∣ 3H`, `twist 1 ∣ 3(K-H)`, `twist 2 ∣ 3K` and `rootDen i` is the full exclusive
split-prime part (`diagonal_twist`). Write `(A, B, C)` for the twists and `P_i` for `rootDen i`:
`A·P₀³ + B·P₁³ = C·P₂³`, with pairwise coprime terms.

## Kernel-checked result

Lean 4.33.1; axioms `propext`, `Classical.choice`, `Quot.sound`; build commands and hashes are in
[ExclusiveDiagonalSieve.log](../evidence/ExclusiveDiagonalSieve.log).

[ExclusiveDiagonalSieve.lean](../lean/ExclusiveDiagonalSieve.lean) imports only Mathlib.
`mem_classes` proves that `(A, B, C) ∈ classes`, a list of 44 triples, for all naturals
`A, B, C, P₀, P₁, P₂` with:
- `A ∣ 3·152551`, `B ∣ 3·(8727992-152551)` and `C ∣ 3·8727992`;
- `P_i ≡ 1 (mod 3)` and `P_i` odd;
- pairwise coprime terms and the diagonal equation;
- `¬ 3 ∣ A·B·C`.

The 32·48·128 = 196,608 divisor triples are enumerated by `decide +kernel`. The tests are:
1. pairwise coprime coefficients;
2. `A + B ≡ C (mod 18)`, since `P ≡ 1 (mod 6)` gives `P³ ≡ 1 (mod 18)`;
3. `3 ∤ ABC`;
4. at each split prime `l ∈ {7,13,19,31,37,61,151,631}` dividing one coefficient, the ratio of
   the other two is a cube mod `l` (Euler's criterion).

[ExclusiveDiagonalSieveRow.lean](../lean/ExclusiveDiagonalSieveRow.lean) gives `row_classes`: for every
`r : Row` with `r.H = 152551` and `r.K = 8727992`,
`(twist 0, twist 1, twist 2) ∈ classes`. It discharges the hypotheses from the row:
- `three_free`: `3 ∤ q, t, v`. The identities `q·N₀₁·(K-H) = t·N₁₂·H` and
  `q·N₀₁·K = v·N₀₂·H` hold, with `N_xy = x² + xy + y²`. Modulo 9 the norms satisfy
  `9 ∤ N₀₁, N₁₂` and `3 ∣ N₀₁ ⇔ 3 ∣ N₁₂ ⇔ 3 ∣ N₀₂`, using `gcd(a, w) = 1`.
- `rootDen_mod`: `rootDen i ≡ 1 (mod 6)`, because every prime factor is `≡ 1 (mod 3)`.

Without the 3-adic input the same tests leave 60 triples. The 16 extra triples all have
`3 ∣ ABC`. All 44 survivors have `v₂(C) ∈ {1, 3}`, so the 2-adic inert-parity argument adds nothing here.

## Comparison with the existing fixed-gap descent

This descent is the same as the one in `fixed_seed_descent.py` (README, "Local signatures of
the full equations"). The README triple `(a, b, c)` is the cube-free part of `(b-a, c-b, c-a)`.
Here `(b-a, c-b, c-a) = h·(A·P₀³, B·P₁³, C·P₂³)`. So the projective classes in `(ℚ*/ℚ*³)³`
agree: README `(a:b:c) = cubefree(h)·(A:B:C)`. Here `cubefree(h)` is supported on 3, 7 and 19,
and the factor 3² is the one the README cancels. The README's seven surviving triples correspond
to seven of the 44:

| README | here | status in README |
|---|---|---|
| (1,151,26) | (1,151,26) | excluded at all heights, rank-2 MW sieve (Python) |
| (7,1,1) | (7,1,8) | excluded at all heights, rank-1 MW sieve (Python) |
| (37,1,38) | (37,1,38) | excluded at all heights, rank-2 MW sieve (Python) |
| (4921,1,1) | (4921,1,8) | excluded at all heights, rank-3 MW sieve (Python) |
| (7,49,7) | (1,7,8) | contains row B: `P = (1,1,1)` |
| (31,151,182) | (31,151,182) | contains row A: `P = (1,1,1)` |
| (152551,8575441,1090999) | (1147,64477,65624) = (H, K-H, K)/133 | `P = (1,1,1)` gives `E = Kq-Hv = 0`, the W=0 limit |

The other 37 of the 44 are excluded only by the README's local-signature sieve in Python
(primes 3 to 997), not by a kernel proof.

## Fresh tests

Scripts: [exclusive_diagonal_sieve.py](../evidence/exclusive_diagonal_sieve.py) is pure Python and recomputes the 60 and
44 triples, the README map and the disc test. [exclusive_diagonal_sieve_pari.py](../evidence/exclusive_diagonal_sieve_pari.py)
needs cypari2 and was run with PARI 2.19.1. The output is in the matching `.log` files.

- **Global points on the 44 cubics (PARI script).**
  - Method: `E: y² = x³ + 16(ABC)²`. Each point gives `(y+4k)/(8k) = A P₀³/(C P₂³)`, and
    `y + 4k` has divisor `3(T) - 3(O)` with `T = (0,-4k)`. The cubic has a rational point iff
    `A²B` lies in the Kummer image of `E(ℚ)`. The ranks come from PARI `ellrank` (lower bound
    equals upper bound), with generators saturated at 3.
  - Result: 38 of the 44 cubics have rank 1 to 5 and infinitely many rational points. Six have
    rank 0: `(1,1,2)`, `(1,1,38)`, `(1,1,1262)`, `(1,1,23978)`, `(1,1,114842)` and
    `(37,140581,1262)`. For these, `O`, `T` and `-T` are the degenerate points with some `P_i = 0`.
    The other torsion points give only `(1:1:1)` on `(1,1,2)`, where every `P_i = 1`.
  - So these six classes admit no third row, assuming PARI's rank bounds. All six are also killed
    by the README sieve.
- **Integer square of `RowSlopeSquare.disc` (Python script).** Combined with the diagonal
  equation and `P_i` odd, `≡ 1 (mod 3)` and prime to inert primes, it kills none of the 44 at the
  moduli `2⁵, 3⁴, 5², 7², 11², 13², 17, 19², 23, 29, 31², 37², 41, 43, 47, 53, 59, 61², 67, 71, 73`.
- **Inert-prime Mordell–Weil condition.** For a prime `l ∤ 6ABC`, `l ∣ P₀P₁P₂` iff the point
  reduces into `{O, ±T}` mod `l`. The exclusive cubes carry no inert prime, so for every inert
  `l ∤ 6ABC` a third-row point avoids `⟨T⟩` mod `l`.

## Why sieves cannot finish

Each of the three classes left over, `(1,7,8)`, `(31,151,182)` and `(1147,64477,65624)`, contains the
point `P = (1,1,1)`. It satisfies every condition used above: all the congruences, the local
signatures at every prime, the inert-prime condition (it has no prime factors) and the disc
square. What separates a third row is `P_i > 1` for each `i`, plus `E > 0` for the last class.
Neither is a local or Mordell–Weil-sieve condition. Any exclusion of these three classes therefore
needs a global method on the lift curves (see `rank_one_lift.md` and `elliptic-chabauty.md`). No
local or MW sieve can do it. A height bound per class also stays available.
