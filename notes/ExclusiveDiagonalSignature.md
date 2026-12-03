# Exclusive diagonal signatures: from 44 classes to seven

`ExclusiveDiagonalSignatureRow.row_seven` (kernel-checked, Lean 4.33.1, standard axioms) states:
for every `r : Row` with `r.H = 152551` and `r.K = 8727992`,

```
(r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ seven
seven = [(1,151,26), (7,1,8), (1,7,8), (31,151,182), (37,1,38), (4921,1,8), (1147,64477,65624)]
```

These are exactly the seven classes of `fixed_seed_descent.py`. The map is in
[ExclusiveDiagonalSieve.md](ExclusiveDiagonalSieve.md): README `(a:b:c) = cubefree(h)·(A:B:C)`. The
Lean proof needs no README input. Build commands, hashes and axioms are in
[ExclusiveDiagonalSignature.log](../evidence/ExclusiveDiagonalSignature.log). The build takes about 20 s, with peak
anonymous memory about 1.5 GB.

## Argument

Let `(a, b, c, w)` be the row and `h = gcd(b-a, c-b)`. The three root differences are
`b-a = h·A·P₀³`, `c-b = h·B·P₁³` and `c-a = h·C·P₂³`, with `(A, B, C) = twist`.

Fix a prime `l ≡ 1 (mod 3)` and write a positive integer as `l^j·u` with `l ∤ u`. Its class in
`ℚ_l*/ℚ_l*³` is `(j mod 3, u^((l-1)/3) mod l)` (`HasSig`). The class is multiplicative
(`sig_mul`), unique (`sig_unique`) and trivial on cubes (`sig_cube`). So the class of each
difference is the common class `s` of `h` combined with the class of `A`, `B` or `C`
(`combine`, `sig_scale`). The class of `h` is unknown, so the test asks for a common shift
`s ∈ {0,1,2} × μ₃`.

`sig_diff` reads the class of a difference `y - x` off the residues of `x, y` modulo `l`:
- **`l ∤ y - x`:** the class is `(0, d^((l-1)/3))`, where `d` is the residue of `y - x`.
- **`l ∣ y - x`:** use `(y-x)(x²+xy+y²) = g·w³`, where `g` is the gap of the pair. The norm
  factor is `≡ 3x² ≢ 0 (mod l)`. So the class is that of `g` divided by `(0, (3x²)^((l-1)/3))`.
  This holds for every valuation of `w`.
- **Both `x, y ≡ 0 (mod l)`:** impossible. It would force `l³ ∣ g`, or `l` dividing both `a`
  and `w`.

So the class triple of every row is a function of `(a, b, c, w) mod l`. Every residue class is
covered, including:
- `w ≡ 0` (the chart at infinity), where `l ∣ w` and `a` is a unit;
- `a ≡ 0`;
- the bad primes 7 and 19, which divide all three gaps (`v₇ = 1, 2, 1` and `v₁₉ = 1, 1, 1`).

`rowCheck` enumerates every residue pair `(a, w) ≢ (0, 0)` modulo `l`. It looks up all cube
roots `b, c` of `a³ + Hw³` and `a³ + Kw³` in the table `cubeRoots l`, and `mem_cubeRoots` shows
the table is complete. It certifies that each tuple's signature triple lies in the explicit list
`allowed_l`. The lists have 27, 15 and 21 triples for `l = 7, 19, 67`. Each check is done by
`decide +kernel`.

`final` decides, for all 44 classes at once, which pass the shifted test at all three primes. Only
the seven do: 7 removes 24 classes, 19 removes 11 and 67 removes 2. `seven_of_data` states this for
plain naturals with the row hypotheses. `row_seven` instantiates it with `row_classes` and the
parent's `Differences`.

## What is left

- [The five-twist theorem](../lean/ExclusiveDiagonal3926TranslationFive.lean) removes `(7,1,8)` and `(1,151,26)` from the seven. For `(37,1,38)` the [checked row exclusion](../lean/ExclusiveDiagonal1406Row.lean) requires the rational and dual descent hypotheses. The sieve for `(4921,1,8)` awaits a kernel proof. [Kernel output](../evidence/exclusive_diagonal_3926_translation_five_lean.log)
- **Three classes contain `P = (1,1,1)`:** `(1,7,8)` (row B), `(31,151,182)` (row A) and
  `(1147,64477,65624)` (`E = 0`). No local test can exclude them. See
  [ExclusiveDiagonalSieve.md](ExclusiveDiagonalSieve.md).

`python3 -B exclusive_diagonal_signature.py` recomputes the lists `allowed_l`, `mu_l` and the
reduction 44 → 20 → 9 → 7, using the same definitions as the Lean file.
