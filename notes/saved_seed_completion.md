# Complete columns for the saved six-cube gap pairs

[SavedSeedCompletion.lean](../lean/SavedSeedCompletion.lean) covers every line `H K` of
[seeds-20000.txt](../evidence/seeds-20000.txt). It uses the standard axioms only, and [the log](../evidence/saved_seed_completion_lean.log) has the kernel output.

## Statements

`rows` is the list of 6,355 saved pairs in file order (`rows_length`).

- `two_starts`: every saved pair has exactly two positive integers `a` such that both
  `a³ + H` and `a³ + K` are cubes. The roots are unbounded.
- `not_pairwise_coprime`: take two different positive columns `g·x` and `g·y` with the gaps of a
  saved pair and any common factor `g`. The six roots `x i`, `y j` are never pairwise coprime.
- `not_pairwise_coprime_div`: the same statement with `g` equal to the joint gcd `jointGcd u v` of
  the six roots of two integral columns `u`, `v`.

The second statement uses all fifteen pairs of the six roots. Pairs within one column count as
well as the nine cross pairs. Six of the saved pairs have all nine cross gcds equal.

## Method

Let `b = a + d` with `b³ = a³ + H`. Then `d ∣ H` and `d³ < H < 18200³`. As a result, `d` is coprime to the
part of `H` that has no prime factor up to 18200. The generator records the primes `p ≤ 18200`
that divide `H` for each pair. Most first gaps factor completely over these primes; 449 keep a
larger cofactor. The kernel checks the following:

- every listed prime by trial division below `135²`;
- the coprimality of the remaining cofactor with `F = lcm(1, …, 18200)`;
- `d ∣ F` for every `1 ≤ d ≤ 18200`.

`mem_divs` then places every possible step `d` in the enumerated divisor list (335,064 steps in
total). For each step, untrusted Newton iterations propose the only possible `a`. This is accepted
only through the exact equation or a strict bracket of the increasing map
`a ↦ (a + d)³ − a³`. Whether `a³ + K` is a cube is decided by an exact cube or a strict bracket
`c³ < a³ + K < (c + 1)³`. The 32 batches `ok0` … `ok31` check 200 pairs each (the last one 155) with
`decide +kernel`. The whole module took 34 minutes of wall time on a heavily loaded host.

## Scope and trust boundary

- [SavedSeedFile.lean](../lean/SavedSeedFile.lean) imports the text with `include_str`. Its `file_eq` proves by definitional equality that the literal is the canonical decimal encoding of `rows`. The build logs record the SHA-256 of the file that Lean read. `file_decodes` proves unique decoding, and `file_two_starts` applies the divisor certificate to every pair in the file. [Kernel output](../evidence/saved_seed_file_lean.log)
- The statements concern the literal saved pairs only. They do not prove that the discovery
  search found every pair up to 20000, and they do not treat rational columns.

## Reproduce

```bash
python3 -I saved_seed_completion.py seeds-20000.txt SavedSeedCompletionData.lean
```

Build `SeedUnitRows`, `SavedSeedCompletionData`, `SavedSeedCompletion` and `SavedSeedFile` in that order with the
README recipe.
