# Third rows with two split primes, w ≤ 254616

For the two known rows with offsets 0, 1147, 65624 at scale 133, a third base gives positive
`a, w` with `gcd(a,w) = 1` and

```
b³ = a³ + 152551·w³,   c³ = a³ + 8727992·w³.
```

`ThirdRowDenominator.compatible_iff` is this reduction. The known bases are `w = 1, a = 24` and `w = 3, a = 115`.

## Lean result

[ThirdRowFiniteTwo.lean](../lean/ThirdRowFiniteTwo.lean) proves the following. Its kernel tables are [ThirdRowFiniteTwoCert.lean](../lean/ThirdRowFiniteTwoCert.lean), the search modules `ThirdRowFiniteTwoSearch1.lean` to `ThirdRowFiniteTwoSearch12.lean` and their assembly `checked` in [ThirdRowFiniteTwoChecked.lean](../lean/ThirdRowFiniteTwoChecked.lean). [third_row_finite_two_gen.py](../evidence/third_row_finite_two_gen.py) generates all four kinds of file.

- `core`: no solution for `w = I·pᵉ·q^f ≤ 254616` with primes `p < q`, both `≡ 1 (mod 3)`, `e, f > 0`, and `I > 0` without prime divisors `≡ 1 (mod 3)`. There is no bound on `a`, `b` or `c`.
- `no_two_split`: the same for any `w ≤ 254616` whose prime divisors `≡ 1 (mod 3)` are exactly two primes `p ≠ q`.
- `not_compatible_two_split`: `¬ Compatible T` when `T.den = 133·w³` for such a `w`.

The analytic bound `w ≤ 254616` for at most two split primes and the one-split case belong to the parent and are not repeated here. [Kernel output](../evidence/third_row_finite_two_lean.log)

## Coverage argument

Put `h = b − a`, `D = 152551·w³` and `N = 3a² + 3ah + h²`, so `D = h·N`.

1. `h³ < D < (54w)³`, so `h < 54w`.
2. `K = I³/cN(I)` divides `h` by `OneGapDenominator.inert_dvd`, with `cN(I) = 3` if `3 ∣ I` and `1` otherwise.
3. A prime `r` with `r ∤ 3a` cannot divide both `h` and `N`, since `N − h(3a+h) = 3a²`. For `r = p` this gives `P³ ∣ h` or `p ∤ h`, where `P = pᵉ`, and likewise for `Q = q^f`. Both primes are prime to `K`.
4. With `h = K·k`, `k` divides `cN(I)·152551·P³·Q³`. Removing `P³` and `Q³` by the two alternatives leaves `k = X·s` with `X ∈ {1, P³, Q³, P³Q³}` and `s ∣ cN(I)·152551`. The divisor lists have 16 and 32 entries.
5. `I³ ≤ 3h < 162w` gives `I < 346`. From `p < q`, `p² < pq ≤ w`, so `p ≤ 504`, and `7q ≤ w` gives `q < 36374`. Also `e ≤ 6` and `f ≤ 5`.

For every candidate the kernel checks `h ∣ D`. It then requires `(4·D/h − h²)/3` to be a square, using residues modulo 64, 63, 65 and 11 before `Nat.sqrt`, and recovers `a`. A survivor must have `gcd(a,w) ≠ 1`, or `a³ + 8727992·w³` must fail `ThirdColumn.notCube`. `visit_spec` proves that a passing candidate excludes the row.

The 1915 split primes below 36374 are stored in 44 literal segments. The kernel checks that each segment equals the filter of its range by `splitTest`, and every prime `≡ 1 (mod 3)` passes that test (`splitTest_of_prime`). The 182 values of `I` are the filter `goodI` on `[0,346)`, and `goodI` uses an exact primality test.

## Size

About 727,000 candidate gaps over 40,572 triples `(I,P,Q)`. They are split into 158 kernel theorems in 12 modules, because the kernel cache grows with every reduction and a process retains some memory after each theorem. One `Nat.sqrt` reduction costs about 2 ms and 200 KB, so the residue filter runs first.

A sequential build on a loaded shared machine took about 50 minutes. The table module took 9 minutes at 2.35 GB, and each search module took 20 seconds to 9 minutes at no more than 2.1 GB of anonymous memory.

## Independent computation for every w ≤ 254616

[third_row_finite_two_search.py](../evidence/third_row_finite_two_search.py) enumerates, for every `w ≤ 254616` with any number of split primes, all first gaps allowed by the same valuation rules. It finds 25 primitive solutions of the first equation, and both equations hold only for `(w,a) = (1,24)` and `(3,115)`. The four first-equation solutions with two split primes are `w = 2613, 4953, 16510, 95927`, each rejected by the last cube. Direct enumeration of all `h < 54w` gives the same first-equation solutions for `w ≤ 2500`. [Log](../evidence/third_row_finite_two_search.log)

The Python run is not a proof for `w` with three or more split primes, and this file has no Lean result for them.

## Build

From `.oma/formal-conjectures`, with `ThirdColumnCompletion`, `OneGapDenominator` and the `ThirdRowDenominator` closure on `LEAN_PATH`:

```bash
for module in ThirdRowFiniteTwoCert $(seq -f 'ThirdRowFiniteTwoSearch%g' 1 12) \
    ThirdRowFiniteTwoChecked ThirdRowFiniteTwo; do
  lean -j 1 -R ../semi-magic-cubes -o "$out/$module.olean" "../semi-magic-cubes/$module.lean"
done
```

The search modules depend only on `ThirdRowFiniteTwoCert` and can be built in parallel. `-j 1` keeps one kernel cache alive per process. `python3 -B third_row_finite_two_gen.py` in this directory regenerates every file except `ThirdRowFiniteTwo.lean`.
