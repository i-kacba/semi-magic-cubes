# Proposition 3: what is kernel-checked

This note covers Proposition 3 of [twisted_cubic_reduction.md](twisted_cubic_reduction.md): the Singular classification of the 27 patterns in [twisted_cubic_hyperbolic.py](../evidence/twisted_cubic_hyperbolic.py).

**Proposition 3 is only partly proved.** These cases are kernel-checked:

- two whole patterns;
- the vertical case of all patterns;
- the rank-deficient case of 21 patterns.

For those 21 patterns, a Lean reduction leaves one remaining system, in four variables. That system, and three of the four solution patterns, are still open (see "Remaining input").

Lean 4.33.1 checks everything with standard axioms only: 102 reports of `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. [Kernel output and hashes](../evidence/twisted_cubic_prop3_lean.log)

## Setting

All definitions are in the namespace `OMA.SemiMagicCubes.TwistedCubicProp3`.

- `pts x₁ y₁ x₂ y₂ x₃ y₃` is the configuration `w₀ = i`, `w₁`, `w₂`, `w₃ = v`.
- `Sys w c₀ c₁ c₂` is the script's three row equations, written verbatim: `(w_m - w_a)(w_m - w_b)(w_m - w̄_c) = (w_m - w̄_a)(w_m - w̄_b)(w_m - w_c)`.
- `Adm w` means all four points lie in the open upper half-plane and are pairwise distinct. Over the reals, this is the script's saturation by `y₁y₂y₃ ∏|wᵢ - wⱼ|²`, with the note's normalization `y > 0`.

## Proved

| Claim | Lean |
| --- | --- |
| Each row equation equals `2 Im(w_m) L - 2i Q`. Here `L` is linear in the real parts, and `Q` is quadratic in them with no linear term. For `y_m ≠ 0` the row is `L = Q = 0`. | `rowE_eq`, `rowE_eq_zero_iff`, `Row_iff` |
| **Nearest neighbour.** In each row, `c_m` is the strict hyperbolic nearest neighbour of `w_m`: `|c(w_m, w_{c_m})| < |c(w_m, w_a)|`. | `kap_lt`, `kap_symm` |
| Patterns `120` and `201` have no admissible solution. Their rows form a 3-cycle, which gives a strict circular chain of inequalities. This replaces the script's positivity argument for their 2-dimensional components. | `no_cycle_120`, `no_cycle_201` |
| The reflection `w ↦ -w̄` preserves every pattern and admissibility. | `Sys_refl`, `Adm_refl`, `refl_pts` |
| The configuration of Proposition 4 (`TwistedCubicProp4Grid`, `x = xv`) and its reflection (`x = -xv`) are admissible solutions of pattern `131`. | `sol131`, `sol131_neg`, `P131_adm`, `P131_one` |
| **Vertical case.** For each of the other 25 patterns, no admissible solution has `x₁ = x₂ = x₃ = 0`. | `vert_<pat>`, `vert_facts` |
| Elimination of the real parts. If `Mx = 0` and `x ≠ 0`, then `det M = 0` and `q_m r_n = q_n r_m` for every column of `adj M`. If `Mᵢ × Mⱼ ≠ 0`, then `x = t (Mᵢ × Mⱼ)`. | `elim`, `par_of_cross_ne`, `cross_par` |
| The linear row equations of every pattern are `M_<pat>(y) x = 0`. | `M_<pat>`, `L_<pat>` (25 patterns) |
| `rank M_<pat>(y) ≥ 2` for `y₁, y₂, y₃ > 0`. | `rank2_<pat>` (21 patterns: all except `131`, `223`, `300`, `333`) |
| **Reduction.** `Rest_<pat>` implies that the pattern has no admissible solution. | `noSol_<pat>` (21 patterns) |

`Rest_<pat>` says that no admissible solution has the form `x = t (Mᵢ × Mⱼ)` with `t ≠ 0` and `Mᵢ × Mⱼ ≠ 0`. This is the system in `y₁, y₂, y₃, t` that is left after the vertical case and the rank-deficient case are removed.

## How the certificates work

The vertical and rank theorems are certificate trees.

1. A Python driver in the original environment called Singular 4.4.1 (`std`, `factorize`, `lift`, `minAssGTZ`) through the shared slot, and exact `sympy` checked each lift.
2. Each node states one element of the current ideal, already factored, and proves it with `linear_combination` from explicit cofactors.
3. It then branches on the factors. A branch closes when a factor contradicts a known fact: `yᵢ > 0` (via `positivity`), distinctness (`yᵢ ≠ yⱼ`, `yᵢ ≠ 1`), or a polynomial whose coefficients all share one sign.
4. The kernel checks every step, so nothing is trusted from Singular or Python.

The largest of these certificates has a few hundred characters of cofactors.

## Remaining input

1. **`Rest_<pat>` for the 21 reduced patterns.** This is the system `det M = 0`, `t² q_m(c) + r_m = 0`, together with admissibility, where `c = Mᵢ × Mⱼ`.
   - The same tree method closes pattern `100` with the first column. The cofactors are about 3.3 MB of text, far too large for Lean.
   - For pattern `101` a Singular call already exceeds the 90 s budget per slot call.
   - So this case still needs smaller certificates or a structural argument. It is the only gap for these 21 patterns.
2. **Patterns `131`, `223`, `300` and `333`.** The rank-one locus of `M` contains points with `y > 0`. Both the rank-one case and the generic case are open. For `131`, the classification is open: that `±xv` give the only admissible solutions. Only the converse is proved: those two configurations are solutions.
3. **Steps outside the systems.** These are not formalized:
   - the derivation of the pattern systems from a squarefree real 3-by-2 grid (Lemma 2 and the row condition);
   - the reduction of `223` to `131` (a row swap);
   - the reduction of `300` to `131` (an affine map).

The reduced decompositions agree with the original log. The `x = 0` and rank-one systems were decomposed again with Singular, and they show no solutions that the log does not list.

## Modules

| File | Contents |
| --- | --- |
| [TwistedCubicProp3Rows.lean](../lean/TwistedCubicProp3Rows.lean) | Row reduction, `Sys`, `Adm`, nearest neighbour, `120` and `201`, reflection, the `131` solution |
| [TwistedCubicProp3Elim.lean](../lean/TwistedCubicProp3Elim.lean) | Generic elimination and the kernel parametrization |
| [TwistedCubicProp3Vertical.lean](../lean/TwistedCubicProp3Vertical.lean) | The vertical case, 25 patterns |
| [TwistedCubicProp3Rank.lean](../lean/TwistedCubicProp3Rank.lean) | `M_<pat>`, `L_<pat>`, `rank2_<pat>`, `Rest_<pat>`, `noSol_<pat>` |

The original existence problem remains open.
