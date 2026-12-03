# Upper bound for the root determinant

For every sorted integer root grid `g` (`SortedRootGrid`) with smallest root `a = g 0 0`:

```
729 · a^15 · det (Matrix.of g) ≤ 62 · SixGaps.gapProduct g
```

This is `det_upper_int` in [RootDeterminantUpper.lean](../lean/RootDeterminantUpper.lean), with the
constant `62` of the [written bound](global_descent_determinant.md). The constant is proved
admissible, not optimal: the proof bounds the three positive terms and drops the three
negative ones, so it says nothing about the best constant. It holds for every
sorted grid, so for every choice of positive gaps, and uses only the standard axioms
([log](../evidence/root_determinant_upper_lean.log)). `det_upper_real` is the same statement for
positive sorted real grids, with the six cube gaps written out.

**Proof.** The proof follows the written argument in six steps.

1. Write `g i j³ = A i + B j` with `A i = g i 0³` and `B j = g 0 j³ − a³`, so that
   `g i j = f(A i + B j)` with `f s = s^{1/3}`.
2. Newton replacements on rows and columns give `det g = Δ · det E` (`det_newton`), where
   `Δ` is the product of the six gaps. `E k l` is the mixed divided difference of orders
   `k, l` of `(u,v) ↦ f(u+v)`.
3. Each entry lies between the infimum and the supremum of `f^{(k+l)}` over `[a³, ∞)`,
   divided by `k! l!` (`entry_bounds0/1/2`). First the inner difference in `v` is bounded,
   then the outer one in `u`, whose derivatives are inner differences of `f'` and `f''`.
   Order 1 uses the mean value theorem. Order 2 applies it to `h − (lo/2) t²` and
   `(hi/2) t² − h`, which gives the exact factor `1/2`.
4. The derivatives are `f^{(n)}(s) = P n · s^{1/3−n}`, with
   `P = 1, 1/3, −2/9, 10/27, −80/81`. Their signs are constant and their absolute values
   decrease in `s`, so the bound for entry `(k,l)` is `|P(k+l)|/(k! l!) · a^{1−3(k+l)}`.
   The entry `E 0 0` equals `a`.
5. In the `3 × 3` expansion the three positive terms are at most `40/729`, `20/729` and
   `2/729` times `a^{-15}`. The three other terms are nonpositive (`det_le_of_bounds`).
6. Multiplying by `Δ > 0` gives the claim.

**Remaining dependency.** None for this statement. The universal factor `36 | D` and the
`M | D` credit are separate results.
