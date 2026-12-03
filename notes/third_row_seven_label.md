# No row label with denominator 7³ at scale 133

A primitive row `a < b < c` with root denominator `w`, `b³ = a³ + 152551w³` and `c³ = a³ + 8727992w³`, has four rational labels `L_k = 3·other_k/w³`, one for each form `b−a, c−b, c−a, a+b+c`. `RowLabelDenominators.Row.label_den` gives `den L_k = (rootDen k)³`. Here `rootDen k` is the part of `w` made of split primes that divide only form `k`. Any third row needs all four labels nonintegral (`ThirdRowExclusivePatterns.third_row_patterns`).

## Result

[ThirdRowSevenLabel.lean](../lean/ThirdRowSevenLabel.lean):

- `label_den_ne`: for every primitive row with `H = 152551`, `K = 8727992` and every form `k`, `(r.label k).den ≠ 343`.
- `rootDen_ne_seven`: equivalently `r.rootDen k ≠ 7`.

All four forms are covered, the sum form included. There is no bound on `a, b, c, w`. Every other split prime of `w` is allowed. Kernel output: [third_row_seven_label_lean.log](../evidence/third_row_seven_label_lean.log).

## Proof

Write the label as `n/343`. Then `gcd(n, 7) = 1`, and `label_le` gives `0 < n ≤ N = 343·6·8727992 ≈ 1.80·10¹⁰`.

1. **Rational chart step.** `ThirdRowSevenLabelChart.chart_of_label` handles every prime `p ≠ 3` not dividing the reduced denominator. For every `m` with `m·d ≡ n (mod p)` it gives `RowThreeSplitCharts.Chart p k m`. When `p ∤ w` the finite chart applies with `(a/w, b/w, c/w)`. When `p ∣ w` the chart at infinity applies with `(b/a, c/a)`. Its all-equal point `b ≡ c ≡ a` forces the label to vanish mod `p`, since `n·3a² ≡ 0`. This extends `RowThreeSplitReduction.row_chart` from integral labels to any denominator.
2. **Masks.** At the 23 primes of `RowThreeSplitMasks.table` and at the five further primes 223, 227, 229, 233 and 239, `n·343⁻¹ mod q` is a set bit of the chart mask. The new masks are checked by the existing `RowThreeSplitLocalSieve.certCheck` in [ThirdRowSevenLabelMasks.lean](../lean/ThirdRowSevenLabelMasks.lean).
3. **CRT wheel.** [ThirdRowSevenLabelWheel.lean](../lean/ThirdRowSevenLabelWheel.lean) writes `n = r + M·t` with `M = 163·157`. Only residues `r` passing the two wheel masks are visited, about 1,560 of 25,591 per form. For such `r` the conditions on `t < T = N/M + 1` are rotations of fixed periodic bitsets. At modulus `q` the rotation is `s = r·M⁻¹ mod q`, because `M(t+s) ≡ r + Mt`. The condition `7 ∤ n` is one more rotated bitset. The kernel intersects 27 bitsets of about 700,000 bits per class and checks the result is zero. The largest number the kernel builds has about `T + q` bits, about 88 KB, rather than 18 billion bits.
4. **Coverage.** `no_numerator` proves that a passing `n ≤ N` would set bit `n / M` of the class `n mod M`. For each form the four search modules `ThirdRowSevenLabelSieve<k>A/B/C.lean` and `ThirdRowSevenLabelSieve<k>.lean` check every residue `r < M` in 16 kernel theorems, one for each interval of 1,600. `all_k` assembles them.

## Why the extra primes and 7 ∤ n are needed

The 23 table masks leave 11, 12, 9 and 33 numerators `n ≤ N` for the four forms. These figures come from an independent numpy scan in `third_row_seven_label_gen.py` over the same wheel. Each form has two survivors that no chart prime can remove, namely `343·known k`. These are the integral labels of the two known rows written over 343, and they are divisible by 7. The primes 223, 227, 229, 233 and 239 remove every other survivor. Before writing the Lean files, the generator checks that no class keeps a bit for any form across the whole `t`-range, which reaches `M·T = 17,962,220,536`.

## Files

| File | Content |
| --- | --- |
| `ThirdRowSevenLabelChart.lean` | rational chart step `chart_of_line`, `chart_of_label` |
| `ThirdRowSevenLabelMasks.lean` | masks and `certCheck` certificates at 223–239 (generated) |
| `ThirdRowSevenLabelWheel.lean` | wheel definitions and soundness (`testBit_classRes`, `no_numerator`) |
| `ThirdRowSevenLabelSieve<k>A/B/C.lean`, `ThirdRowSevenLabelSieve<k>.lean` | 4 kernel chunks each for form `k`, and `all_k` (generated) |
| `ThirdRowSevenLabel.lean` | `label_den_ne`, `rootDen_ne_seven` |
| `third_row_seven_label_gen.py` | untrusted generator with the exact survivor simulation |

## Build

From `.oma/formal-conjectures`, with the closure of `RowLabelDenominatorsIntegral` and `RowThreeSplitLocalSieve` on `LEAN_PATH`. `RowThreeSplitLabelSieve` is not needed.

```bash
for module in ThirdRowSevenLabelChart ThirdRowSevenLabelMasks ThirdRowSevenLabelWheel \
    $(for k in 3 0 1 2; do echo ThirdRowSevenLabelSieve${k}{A,B,C,}; done) \
    ThirdRowSevenLabel; do
  lean -j 1 -R ../semi-magic-cubes -o "$out/$module.olean" "../semi-magic-cubes/$module.lean"
done
```

Each search module took 0.5 to 6 minutes on the loaded machine and peaked at 1.8 to 2.4 GB of anonymous memory. A whole form takes about 6 minutes of kernel time. The kernel cache grows by about 0.4 GB per chunk theorem and is not fully released between theorems, so each module holds only four chunks.

The check used the snapshotted oleans of the `RowLabelDenominatorsIntegral` and `RowThreeSplitCharts` closure, each newer than its source. `SuppliedShapeTriples`, `RowThreeSplitMasks` and `RowThreeSplitLocalSieve` were rebuilt from source.
