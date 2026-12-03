# Row phases with a single split prime

The arithmetic input to the single-split row classification. Lean: [SingleSplitPhase.lean](../lean/SingleSplitPhase.lean), using `RowUnitEquation.phase` and the local lemmas of [RationalGapDenominator.lean](../lean/RationalGapDenominator.lean).

Fix a prime `p ≡ 1 (mod 3)` and `z ∈ ℚ_p` with `z² + z + 1 = 0`. Such a `z` exists (`exists_root`): Cauchy's theorem gives an element of order 3 in `(ℤ/p)ˣ`, and Hensel's lemma lifts it, since `(2t + 1)² = −3` is a unit. Let `Phases p z` be the elements `(A + Bz)/pⁿ` with integers `A, B` and `A² − AB + B² = p²ⁿ`.

- `Phases` is a submonoid containing `z` and `−1`, and it is closed under inverses: the inverse of `A + Bz` is its conjugate `(A − B) − Bz` (`inv_mem`).
- For positive integers `x, y` whose cube gap `y³ − x³` has no split prime other than `p`, `phase z x y = (x − zy)/(x − z²y)` lies in `Phases` (`phase_mem`).
- Two elements of `Phases` with equal `p`-adic valuation have equal sixth powers (`pow_six_eq`).
- `row_kernel` packages these for a row `0 < a, b, c` with the hypothesis on all three gaps.

## Proof

- **Membership.** Remove `g = gcd(x, y)`. For the coprime pair, `phase = (x − zy)²/Q` with `Q = x² + xy + y²`, and `(x − zy)² = (x² − y²) + (−2xy − y²) z`.
  - An inert prime of `Q` would divide both coordinates.
  - A split prime of `Q` divides the cube gap, because `Q | y³ − x³`, so it is `p`.
  - If `3 | Q`, then `x ≡ y (mod 3)`, `Q = 3k` with `3 ∤ k`, and `3` divides both coordinates.
  - Hence `Q = e·pᵏ` with `e ∈ {1, 3}` dividing both coordinates. The norm identity `(x² − y²)² − (x² − y²)(−2xy − y²) + (−2xy − y²)² = Q²` gives `A² − AB + B² = p²ᵏ`.
- **Kernel.** Let `u·pⁿ = A + Bz` with `|u|_p = 1`. The conjugate also has norm `p⁻ⁿ`, and `|1 + 2z|_p = 1`, so `pⁿ | B` and then `pⁿ | A`. Hence `u = A₀ + B₀z` with `A₀² − A₀B₀ + B₀² = 1`. That gives the six Eisenstein units, all sixth roots of unity (`pow_six_of_norm`).
- **Equal valuations.** Apply the kernel to `u·v⁻¹`.

No unique factorization in `ℤ[ζ]` is used. The classification of the row and the exclusion of the grid belong to `SingleSplitRow`.
