import ConicSectionNormal

/-!
# Singular plane conics, and planes, through a positive distinct grid

Coordinates are those of `ConicSectionNormal.lean`: a plane of `P⁸` is `ℝ³` (projectively), the
nine root coordinates restricted to it are linear forms `y i j`, and a plane curve of degree two
is `Q(X) = Xᵀ A X = 0` for a symmetric `A`. Containment of the curve in the cube variety is the
polynomial (scheme) containment

  `Σₖ y_{ik}(X)³ - Σₖ y_{kj}(X)³ = Q(X) · ℓ_{ij}(X)` for all `X ∈ ℝ³` and some linear `ℓ_{ij}`,

which for a conjugate pair of complex lines is not implied by any condition on the single real
point of the curve. This file treats `det A = 0`, which includes double lines, real line pairs,
conjugate complex line pairs, and `A = 0` (the whole plane).

* If `P` is a singular point of the curve (`A P = 0`), `exists_isotropic` gives a complex
  direction `aU + bV` with `Q(aU + bV) = 0`, so the complex line through `P` in that direction
  lies in the curve. `moments_of_H` turns the polynomial containment into the complex moment
  equations of the nine slopes on that line (`singular_point_case`).
* If `P` is a smooth point of a degenerate curve (`A P ≠ 0`), a kernel vector `n` of `A` gives a
  real line through `P` in the curve (`tangent_line_case`).
* `line_core`: on a line through `P` in the cube variety, the moment equations force all nine
  slopes `zᵢⱼ / pᵢⱼ` to agree (`moment_rigid`, a Vandermonde argument valid over any field, with
  positivity and distinctness of the values `pᵢⱼ` at `P`). Then `cramer_ab` shows that the line
  is a point, contradicting the linear embedding of the plane (`hemb`).

`singular_quadric` combines the two cases.
-/

namespace OMA.SemiMagicCubes.ConicSection

/-! ### Moment rigidity -/

/-- Four points `r` with weights `w` whose moments of order `0, …, 3` vanish all coincide, unless
some proper subset of the weights sums to zero. -/
theorem moment_rigid {K : Type*} [Field K] {ra rb rc rd wa wb wc wd : K}
    (h0 : wa + wb + wc + wd = 0)
    (h1 : wa * ra + wb * rb + wc * rc + wd * rd = 0)
    (h2 : wa * ra ^ 2 + wb * rb ^ 2 + wc * rc ^ 2 + wd * rd ^ 2 = 0)
    (h3 : wa * ra ^ 3 + wb * rb ^ 3 + wc * rc ^ 3 + wd * rd ^ 3 = 0)
    (na : wa ≠ 0) (nb : wb ≠ 0) (nc : wc ≠ 0) (nd : wd ≠ 0)
    (nab : wa + wb ≠ 0) (nac : wa + wc ≠ 0) (nad : wa + wd ≠ 0) :
    rb = ra ∧ rc = ra ∧ rd = ra := by
  have nabc : wa + wb + wc ≠ 0 := fun h => nd (by linear_combination h0 - h)
  have nabd : wa + wb + wd ≠ 0 := fun h => nc (by linear_combination h0 - h)
  have nacd : wa + wc + wd ≠ 0 := fun h => nb (by linear_combination h0 - h)
  have e1 : wa * ((ra - rb) * (ra - rc) * (ra - rd)) = 0 := by
    linear_combination h3 - (rb + rc + rd) * h2 + (rb * rc + rb * rd + rc * rd) * h1 -
      rb * rc * rd * h0
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left na) with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hb : rb = ra := (sub_eq_zero.mp h).symm
      rw [hb] at h1 h2 h3 ⊢
      have e2 : (wa + wb) * ((ra - rc) * (ra - rd)) = 0 := by
        linear_combination h2 - (rc + rd) * h1 + rc * rd * h0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left nab) with h' | h'
      · have hc : rc = ra := (sub_eq_zero.mp h').symm
        rw [hc] at h1 h2 h3 ⊢
        have e3 : (wa + wb + wc) * (ra - rd) = 0 := by linear_combination h1 - rd * h0
        exact ⟨rfl, rfl, (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nabc)).symm⟩
      · have hd : rd = ra := (sub_eq_zero.mp h').symm
        rw [hd] at h1 h2 h3 ⊢
        have e3 : (wa + wb + wd) * (ra - rc) = 0 := by linear_combination h1 - rc * h0
        exact ⟨rfl, (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nabd)).symm, rfl⟩
    · have hc : rc = ra := (sub_eq_zero.mp h).symm
      rw [hc] at h1 h2 h3 ⊢
      have e2 : (wa + wc) * ((ra - rb) * (ra - rd)) = 0 := by
        linear_combination h2 - (rb + rd) * h1 + rb * rd * h0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left nac) with h' | h'
      · have hb : rb = ra := (sub_eq_zero.mp h').symm
        rw [hb] at h1 h2 h3 ⊢
        have e3 : (wa + wb + wc) * (ra - rd) = 0 := by linear_combination h1 - rd * h0
        exact ⟨rfl, rfl, (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nabc)).symm⟩
      · have hd : rd = ra := (sub_eq_zero.mp h').symm
        rw [hd] at h1 h2 h3 ⊢
        have e3 : (wa + wc + wd) * (ra - rb) = 0 := by linear_combination h1 - rb * h0
        exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nacd)).symm, rfl, rfl⟩
  · have hd : rd = ra := (sub_eq_zero.mp h).symm
    rw [hd] at h1 h2 h3 ⊢
    have e2 : (wa + wd) * ((ra - rb) * (ra - rc)) = 0 := by
      linear_combination h2 - (rb + rc) * h1 + rb * rc * h0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left nad) with h' | h'
    · have hb : rb = ra := (sub_eq_zero.mp h').symm
      rw [hb] at h1 h2 h3 ⊢
      have e3 : (wa + wb + wd) * (ra - rc) = 0 := by linear_combination h1 - rc * h0
      exact ⟨rfl, (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nabd)).symm, rfl⟩
    · have hc : rc = ra := (sub_eq_zero.mp h').symm
      rw [hc] at h1 h2 h3 ⊢
      have e3 : (wa + wc + wd) * (ra - rb) = 0 := by linear_combination h1 - rb * h0
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left nacd)).symm, rfl, rfl⟩

/-- One intersection on a (possibly complex) line through `P`: the values `p` at `P` are
positive with `pa ≠ pc`, `pa ≠ pd`, and the four binary forms `p σ + z τ` satisfy
`a³ + b³ = c³ + d³` identically. Then all four slopes agree. -/
theorem four_ratio {pa pb pc pd : ℝ} {za zb zc zd : ℂ} (ha : 0 < pa) (hb : 0 < pb)
    (hc : 0 < pc) (hd : 0 < pd) (hac : pa ≠ pc) (had : pa ≠ pd)
    (m0 : pa ^ 3 + pb ^ 3 = pc ^ 3 + pd ^ 3)
    (m1 : (pa : ℂ) ^ 2 * za + (pb : ℂ) ^ 2 * zb = (pc : ℂ) ^ 2 * zc + (pd : ℂ) ^ 2 * zd)
    (m2 : (pa : ℂ) * za ^ 2 + (pb : ℂ) * zb ^ 2 = (pc : ℂ) * zc ^ 2 + (pd : ℂ) * zd ^ 2)
    (m3 : za ^ 3 + zb ^ 3 = zc ^ 3 + zd ^ 3) :
    ∃ κ : ℂ, za = κ * pa ∧ zb = κ * pb ∧ zc = κ * pc ∧ zd = κ * pd := by
  have hpa : (pa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpb : (pb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpc : (pc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpd : (pd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  obtain ⟨ra, rfl⟩ : ∃ r : ℂ, za = r * pa := ⟨za / pa, (div_mul_cancel₀ za hpa).symm⟩
  obtain ⟨rb, rfl⟩ : ∃ r : ℂ, zb = r * pb := ⟨zb / pb, (div_mul_cancel₀ zb hpb).symm⟩
  obtain ⟨rc, rfl⟩ : ∃ r : ℂ, zc = r * pc := ⟨zc / pc, (div_mul_cancel₀ zc hpc).symm⟩
  obtain ⟨rd, rfl⟩ : ∃ r : ℂ, zd = r * pd := ⟨zd / pd, (div_mul_cancel₀ zd hpd).symm⟩
  have w0 : (pa : ℂ) ^ 3 + (pb : ℂ) ^ 3 + -(pc : ℂ) ^ 3 + -(pd : ℂ) ^ 3 = 0 := by
    have : pa ^ 3 + pb ^ 3 + -pc ^ 3 + -pd ^ 3 = 0 := by linarith
    exact_mod_cast this
  have nab : (pa : ℂ) ^ 3 + (pb : ℂ) ^ 3 ≠ 0 := by
    have : pa ^ 3 + pb ^ 3 ≠ 0 := by positivity
    exact_mod_cast this
  have nac : (pa : ℂ) ^ 3 + -(pc : ℂ) ^ 3 ≠ 0 := by
    have : pa ^ 3 + -pc ^ 3 ≠ 0 := fun h => hac (cube_inj (by linarith))
    exact_mod_cast this
  have nad : (pa : ℂ) ^ 3 + -(pd : ℂ) ^ 3 ≠ 0 := by
    have : pa ^ 3 + -pd ^ 3 ≠ 0 := fun h => had (cube_inj (by linarith))
    exact_mod_cast this
  obtain ⟨eb, ec, ed⟩ := moment_rigid (ra := ra) (rb := rb) (rc := rc) (rd := rd) w0
    (by linear_combination m1) (by linear_combination m2) (by linear_combination m3)
    (pow_ne_zero 3 hpa) (pow_ne_zero 3 hpb) (neg_ne_zero.mpr (pow_ne_zero 3 hpc))
    (neg_ne_zero.mpr (pow_ne_zero 3 hpd)) nab nac nad
  exact ⟨ra, rfl, by rw [eb], by rw [ec], by rw [ed]⟩

/-- **A line through `P` in the cube variety is a point.** If the nine binary forms
`p i j σ + z i j τ` (values `p` at `P` positive and distinct) satisfy the row-`0`/column-`j`
cube identities identically, then `z = κ p` for a single `κ`. -/
theorem line_core (p : Fin 3 → Fin 3 → ℝ) (z : Fin 3 → Fin 3 → ℂ) (hpos : ∀ i j, 0 < p i j)
    (hinj : Function.Injective2 p)
    (M0 : ∀ j, ∑ k, p 0 k ^ 3 = ∑ k, p k j ^ 3)
    (M1 : ∀ j, ∑ k, (p 0 k : ℂ) ^ 2 * z 0 k = ∑ k, (p k j : ℂ) ^ 2 * z k j)
    (M2 : ∀ j, ∑ k, (p 0 k : ℂ) * z 0 k ^ 2 = ∑ k, (p k j : ℂ) * z k j ^ 2)
    (M3 : ∀ j, ∑ k, z 0 k ^ 3 = ∑ k, z k j ^ 3) :
    ∃ κ : ℂ, ∀ i j, z i j = κ * p i j := by
  have hne : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) → p i j ≠ p k l :=
    fun i j k l h e => h (Prod.ext_iff.mpr (@hinj i k j l e))
  have A0 := M0 0
  have A1 := M1 0
  have A2 := M2 0
  have A3 := M3 0
  have B0 := M0 1
  have B1 := M1 1
  have B2 := M2 1
  have B3 := M3 1
  have C0 := M0 2
  have C1 := M1 2
  have C2 := M2 2
  have C3 := M3 2
  simp only [Fin.sum_univ_three] at A0 A1 A2 A3 B0 B1 B2 B3 C0 C1 C2 C3
  obtain ⟨κ0, e01, e02, e10, e20⟩ := four_ratio (za := z 0 1) (zb := z 0 2) (zc := z 1 0)
    (zd := z 2 0) (hpos 0 1) (hpos 0 2) (hpos 1 0) (hpos 2 0) (hne 0 1 1 0 (by decide))
    (hne 0 1 2 0 (by decide)) (by linear_combination A0) (by linear_combination A1)
    (by linear_combination A2) (by linear_combination A3)
  obtain ⟨κ1, f00, f02, f11, f21⟩ := four_ratio (za := z 0 0) (zb := z 0 2) (zc := z 1 1)
    (zd := z 2 1) (hpos 0 0) (hpos 0 2) (hpos 1 1) (hpos 2 1) (hne 0 0 1 1 (by decide))
    (hne 0 0 2 1 (by decide)) (by linear_combination B0) (by linear_combination B1)
    (by linear_combination B2) (by linear_combination B3)
  obtain ⟨κ2, g00, g01, g12, g22⟩ := four_ratio (za := z 0 0) (zb := z 0 1) (zc := z 1 2)
    (zd := z 2 2) (hpos 0 0) (hpos 0 1) (hpos 1 2) (hpos 2 2) (hne 0 0 1 2 (by decide))
    (hne 0 0 2 2 (by decide)) (by linear_combination C0) (by linear_combination C1)
    (by linear_combination C2) (by linear_combination C3)
  have h02 : (p 0 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos 0 2).ne'
  have h00 : (p 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos 0 0).ne'
  have hk1 : κ1 = κ0 := mul_right_cancel₀ h02 (f02.symm.trans e02)
  have hk2 : κ2 = κ0 := (mul_right_cancel₀ h00 (g00.symm.trans f00)).trans hk1
  rw [hk1] at f00 f11 f21
  rw [hk2] at g12 g22
  refine ⟨κ0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> assumption

/-- Cramer's rule for `a u + b v = κ q` at three independent rows. -/
theorem cramer_ab {u₁ v₁ q₁ u₂ v₂ q₂ u₃ v₃ q₃ a b κ : ℂ}
    (hΔ : u₁ * (v₂ * q₃ - q₂ * v₃) - v₁ * (u₂ * q₃ - q₂ * u₃) + q₁ * (u₂ * v₃ - v₂ * u₃) ≠ 0)
    (e₁ : a * u₁ + b * v₁ = κ * q₁) (e₂ : a * u₂ + b * v₂ = κ * q₂)
    (e₃ : a * u₃ + b * v₃ = κ * q₃) : a = 0 ∧ b = 0 := by
  constructor
  · have h : (u₁ * (v₂ * q₃ - q₂ * v₃) - v₁ * (u₂ * q₃ - q₂ * u₃) + q₁ * (u₂ * v₃ - v₂ * u₃)) *
        a = 0 := by
      linear_combination (v₂ * q₃ - q₂ * v₃) * e₁ + (v₃ * q₁ - q₃ * v₁) * e₂ +
        (v₁ * q₂ - q₁ * v₂) * e₃
    exact (mul_eq_zero.mp h).resolve_left hΔ
  · have h : (u₁ * (v₂ * q₃ - q₂ * v₃) - v₁ * (u₂ * q₃ - q₂ * u₃) + q₁ * (u₂ * v₃ - v₂ * u₃)) *
        b = 0 := by
      linear_combination (q₂ * u₃ - u₂ * q₃) * e₁ + (q₃ * u₁ - u₃ * q₁) * e₂ +
        (q₁ * u₂ - u₁ * q₂) * e₃
    exact (mul_eq_zero.mp h).resolve_left hΔ

/-- Every real binary quadratic form has a nontrivial complex zero. -/
theorem exists_isotropic (α β γ : ℝ) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ (α : ℂ) * a ^ 2 + 2 * (β : ℂ) * a * b + (γ : ℂ) * b ^ 2 = 0 := by
  by_cases hα : α = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα]⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((β : ℂ) ^ 2 - (α : ℂ) * (γ : ℂ))
    refine ⟨s - β, α, Or.inr (Complex.ofReal_ne_zero.mpr hα), ?_⟩
    linear_combination (-(α : ℂ)) * hs

theorem ofReal_congr {x y : ℝ} (h : x = y) : (x : ℂ) = (y : ℂ) := by rw [h]

/-- From the polynomial containment on the planes through a singular point `P` of the curve to
the complex moment equations on the line in the isotropic direction `(a, b)`. The real identity
`H` is graded in `l` (the coordinate along `P`) and interpolated at `(a, b)`. -/
theorem moments_of_H (pr mr nr pc mc nc : Fin 3 → ℝ) (α β γ LP LU LV : ℝ)
    (H : ∀ l x w : ℝ, ∑ k, (l * pr k + x * mr k + w * nr k) ^ 3 -
      ∑ k, (l * pc k + x * mc k + w * nc k) ^ 3 =
      (x ^ 2 * α + 2 * x * w * β + w ^ 2 * γ) * (l * LP + x * LU + w * LV))
    {a b : ℂ} (hq : (α : ℂ) * a ^ 2 + 2 * (β : ℂ) * a * b + (γ : ℂ) * b ^ 2 = 0) :
    ∑ k, pr k ^ 3 = ∑ k, pc k ^ 3 ∧
    ∑ k, (pr k : ℂ) ^ 2 * (a * mr k + b * nr k) = ∑ k, (pc k : ℂ) ^ 2 * (a * mc k + b * nc k) ∧
    ∑ k, (pr k : ℂ) * (a * mr k + b * nr k) ^ 2 = ∑ k, (pc k : ℂ) * (a * mc k + b * nc k) ^ 2 ∧
    ∑ k, (a * mr k + b * nr k) ^ 3 = ∑ k, (a * mc k + b * nc k) ^ 3 := by
  have r100 := H 1 0 0
  have E100 := ofReal_congr (H 1 0 0)
  have E010 := ofReal_congr (H 0 1 0)
  have E001 := ofReal_congr (H 0 0 1)
  have E011 := ofReal_congr (H 0 1 1)
  have E01m := ofReal_congr (H 0 1 (-1))
  have E110 := ofReal_congr (H 1 1 0)
  have Em10 := ofReal_congr (H (-1) 1 0)
  have E101 := ofReal_congr (H 1 0 1)
  have Em01 := ofReal_congr (H (-1) 0 1)
  have E111 := ofReal_congr (H 1 1 1)
  have Em11 := ofReal_congr (H (-1) 1 1)
  push_cast at E100 E010 E001 E011 E01m E110 Em10 E101 Em01 E111 Em11
  simp only [Fin.sum_univ_three] at r100 E100 E010 E001 E011 E01m E110 Em10 E101 Em01 E111 Em11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_three]
  · linear_combination r100
  · linear_combination (a / 3) * ((E110 + Em10) / 2 - E010) + (b / 3) * ((E101 + Em01) / 2 - E001)
  · linear_combination (a ^ 2 / 3) * ((E110 - Em10) / 2 - E100) +
      (b ^ 2 / 3) * ((E101 - Em01) / 2 - E100) +
      (a * b / 3) * (((E111 - Em11) / 2 - E100) - ((E110 - Em10) / 2 - E100) -
        ((E101 - Em01) / 2 - E100)) + ((LP : ℂ) / 3) * hq
  · linear_combination a ^ 3 * E010 + b ^ 3 * E001 + a ^ 2 * b * ((E011 - E01m) / 2 - E001) +
      a * b ^ 2 * ((E011 + E01m) / 2 - E010) + (a * (LU : ℂ) + b * (LV : ℂ)) * hq

/-- The moment equations of a real line through `P` in the cube variety. -/
theorem moments_of_line (pr nr pc nc : Fin 3 → ℝ)
    (H : ∀ l t : ℝ, ∑ k, (l * pr k + t * nr k) ^ 3 = ∑ k, (l * pc k + t * nc k) ^ 3) :
    ∑ k, pr k ^ 3 = ∑ k, pc k ^ 3 ∧ ∑ k, pr k ^ 2 * nr k = ∑ k, pc k ^ 2 * nc k ∧
      ∑ k, pr k * nr k ^ 2 = ∑ k, pc k * nc k ^ 2 ∧ ∑ k, nr k ^ 3 = ∑ k, nc k ^ 3 := by
  have e10 := H 1 0
  have e01 := H 0 1
  have e11 := H 1 1
  have e1m := H 1 (-1)
  simp only [Fin.sum_univ_three] at e10 e01 e11 e1m ⊢
  exact ⟨by linear_combination e10, by linear_combination (e11 - e1m - 2 * e01) / 6,
    by linear_combination (e11 + e1m - 2 * e10) / 6, by linear_combination e01⟩

/-! ### Elementary facts about the quadratic form -/

variable {A : Fin 3 → V3}

theorem Qq_param2 (hsym : ∀ i j, A i j = A j i) (p q : V3) (α β : ℝ) :
    Qq A (α • p + β • q) = α ^ 2 * Qq A p + β ^ 2 * Qq A q + 2 * α * β * Bq A p q := by
  simp only [Qq, Bq, Mv, lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
    hsym 1 0, hsym 2 0, hsym 2 1]
  ring

theorem Mv_smul (X : V3) (c : ℝ) : Mv A (c • X) = c • Mv A X :=
  v3_ext (by simp only [Mv, vec0, lf_smul, Pi.smul_apply, smul_eq_mul])
    (by simp only [Mv, vec1, lf_smul, Pi.smul_apply, smul_eq_mul])
    (by simp only [Mv, vec2, lf_smul, Pi.smul_apply, smul_eq_mul])

theorem det3_cross_mid (x y : V3) : det3 x (cross x y) y = -lf (cross x y) (cross x y) := by
  simp only [det3, lf, cross, vec0, vec1, vec2]; ring

theorem ne_zero_of_pos {y : Fin 3 → Fin 3 → V3} {P : V3} (hpos : ∀ i j, 0 < lf (y i j) P) :
    P ≠ 0 := fun h => by
  have := hpos 0 0
  rw [h] at this
  simp [lf] at this

/-- The determinant of the frame `(U, V, P)` against three independent root forms. -/
theorem frame_det_ne {U V P y₁ y₂ y₃ : V3} (hUV : det3 U V P ≠ 0) (hy : det3 y₁ y₂ y₃ ≠ 0) :
    (lf y₁ U : ℂ) * ((lf y₂ V : ℂ) * (lf y₃ P : ℂ) - (lf y₂ P : ℂ) * (lf y₃ V : ℂ)) -
      (lf y₁ V : ℂ) * ((lf y₂ U : ℂ) * (lf y₃ P : ℂ) - (lf y₂ P : ℂ) * (lf y₃ U : ℂ)) +
      (lf y₁ P : ℂ) * ((lf y₂ U : ℂ) * (lf y₃ V : ℂ) - (lf y₂ V : ℂ) * (lf y₃ U : ℂ)) ≠ 0 := by
  have h := det3_Tr U V P y₁ y₂ y₃
  have hne : det3 (Tr U V P y₁) (Tr U V P y₂) (Tr U V P y₃) ≠ 0 := by
    rw [h]; exact mul_ne_zero hy hUV
  simp only [det3, Tr, vec0, vec1, vec2] at hne
  exact_mod_cast hne

/-! ### The two degenerate cases -/

/-- **`P` a singular point of the curve** (`A P = 0`; this includes the vertex of a real or
conjugate line pair, any point of a double line, and `A = 0`). The complex line through `P` in
an isotropic direction of `Q` lies in the cube variety, which is impossible. -/
theorem singular_point_case (hsym : ∀ i j, A i j = A j i) {P U V : V3} (hAP : Mv A P = 0)
    (hUV : det3 U V P ≠ 0) (y : Fin 3 → Fin 3 → V3)
    (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0)
    (hdiv : ∀ i j, ∃ ℓ : V3, ∀ X : V3,
      ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = Qq A X * lf ℓ X)
    (hpos : ∀ i j, 0 < lf (y i j) P) (hinj : Function.Injective2 fun i j => lf (y i j) P) :
    False := by
  have hB : ∀ X, Bq A P X = 0 := fun X => by simp only [Bq, hAP, lf, Pi.zero_apply]; ring
  have hQ : ∀ l x w : ℝ, Qq A (l • P + x • U + w • V) =
      x ^ 2 * Qq A U + 2 * x * w * Bq A U V + w ^ 2 * Qq A V := by
    intro l x w
    rw [Qq_param hsym, show Qq A P = 0 from hB P, hB U, hB V]
    ring
  have hlin : ∀ (f : V3) (l x w : ℝ),
      lf f (l • P + x • U + w • V) = l * lf f P + x * lf f U + w * lf f V := by
    intro f l x w
    rw [lf_add, lf_add, lf_smul, lf_smul, lf_smul]
  obtain ⟨a, b, hab, hq⟩ := exists_isotropic (Qq A U) (Bq A U V) (Qq A V)
  have hM : ∀ j : Fin 3, ∑ k, lf (y 0 k) P ^ 3 = ∑ k, lf (y k j) P ^ 3 ∧
      ∑ k, (lf (y 0 k) P : ℂ) ^ 2 * (a * (lf (y 0 k) U : ℂ) + b * (lf (y 0 k) V : ℂ)) =
        ∑ k, (lf (y k j) P : ℂ) ^ 2 * (a * (lf (y k j) U : ℂ) + b * (lf (y k j) V : ℂ)) ∧
      ∑ k, (lf (y 0 k) P : ℂ) * (a * (lf (y 0 k) U : ℂ) + b * (lf (y 0 k) V : ℂ)) ^ 2 =
        ∑ k, (lf (y k j) P : ℂ) * (a * (lf (y k j) U : ℂ) + b * (lf (y k j) V : ℂ)) ^ 2 ∧
      ∑ k, (a * (lf (y 0 k) U : ℂ) + b * (lf (y 0 k) V : ℂ)) ^ 3 =
        ∑ k, (a * (lf (y k j) U : ℂ) + b * (lf (y k j) V : ℂ)) ^ 3 := by
    intro j
    obtain ⟨ℓ, hℓ⟩ := hdiv 0 j
    exact moments_of_H (fun k => lf (y 0 k) P) (fun k => lf (y 0 k) U) (fun k => lf (y 0 k) V)
      (fun k => lf (y k j) P) (fun k => lf (y k j) U) (fun k => lf (y k j) V) (Qq A U)
      (Bq A U V) (Qq A V) (lf ℓ P) (lf ℓ U) (lf ℓ V)
      (fun l x w => by
        have := hℓ (l • P + x • U + w • V)
        simp only [hQ, hlin] at this
        exact this) hq
  obtain ⟨κ, hκ⟩ := line_core (fun i j => lf (y i j) P)
    (fun i j => a * (lf (y i j) U : ℂ) + b * (lf (y i j) V : ℂ)) hpos hinj
    (fun j => (hM j).1) (fun j => (hM j).2.1) (fun j => (hM j).2.2.1) (fun j => (hM j).2.2.2)
  obtain ⟨i, j, k, l, m, o, hdet⟩ := hemb
  have e₁ : a * (lf (y i j) U : ℂ) + b * (lf (y i j) V : ℂ) = κ * (lf (y i j) P : ℂ) := hκ i j
  have e₂ : a * (lf (y k l) U : ℂ) + b * (lf (y k l) V : ℂ) = κ * (lf (y k l) P : ℂ) := hκ k l
  have e₃ : a * (lf (y m o) U : ℂ) + b * (lf (y m o) V : ℂ) = κ * (lf (y m o) P : ℂ) := hκ m o
  obtain ⟨ha, hb⟩ := cramer_ab (frame_det_ne hUV hdet) e₁ e₂ e₃
  rcases hab with h | h
  · exact h ha
  · exact h hb

/-- **`P` a smooth point of a degenerate curve** (`A P ≠ 0`, `det A = 0`): the curve is a real
line pair and the real line through `P` and the vertex lies in the cube variety, which is
impossible. -/
theorem tangent_line_case (hsym : ∀ i j, A i j = A j i) (hdet : det3 (A 0) (A 1) (A 2) = 0)
    {P : V3} (hAP : Mv A P ≠ 0) (hP : Qq A P = 0) (y : Fin 3 → Fin 3 → V3)
    (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0)
    (hdiv : ∀ i j, ∃ ℓ : V3, ∀ X : V3,
      ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = Qq A X * lf ℓ X)
    (hpos : ∀ i j, 0 < lf (y i j) P) (hinj : Function.Injective2 fun i j => lf (y i j) P) :
    False := by
  have hP0 : P ≠ 0 := ne_zero_of_pos hpos
  -- A nonzero kernel vector of `A`: a nonzero cross product of two rows.
  have k0 : Mv A (cross (A 1) (A 2)) = 0 :=
    v3_ext (by simp only [Mv, vec0, lf_cross, Pi.zero_apply]; exact hdet)
      (by simp only [Mv, vec1, lf_cross, det3_self12, Pi.zero_apply])
      (by simp only [Mv, vec2, lf_cross, det3_self13, Pi.zero_apply])
  have k1 : Mv A (cross (A 2) (A 0)) = 0 :=
    v3_ext (by simp only [Mv, vec0, lf_cross, det3_self13, Pi.zero_apply])
      (by simp only [Mv, vec1, lf_cross, Pi.zero_apply]; rw [← det3_cycle]; exact hdet)
      (by simp only [Mv, vec2, lf_cross, det3_self12, Pi.zero_apply])
  have k2 : Mv A (cross (A 0) (A 1)) = 0 :=
    v3_ext (by simp only [Mv, vec0, lf_cross, det3_self12, Pi.zero_apply])
      (by simp only [Mv, vec1, lf_cross, det3_self13, Pi.zero_apply])
      (by simp only [Mv, vec2, lf_cross, Pi.zero_apply]; rw [det3_cycle]; exact hdet)
  obtain ⟨n, hn0, hAn⟩ : ∃ n : V3, n ≠ 0 ∧ Mv A n = 0 := by
    by_cases h0 : cross (A 1) (A 2) = 0
    · by_cases h1 : cross (A 2) (A 0) = 0
      · by_cases h2 : cross (A 0) (A 1) = 0
        · -- rank at most one: then `Q(P) = 0` forces `A P = 0`
          exfalso
          apply hAP
          have c00 := congrFun h0 0
          have c02 := congrFun h0 2
          have c10 := congrFun h1 0
          have c11 := congrFun h1 1
          have c21 := congrFun h2 1
          have c22 := congrFun h2 2
          have hQP := hP
          simp only [cross, vec0, vec1, vec2, Pi.zero_apply, hsym 1 0, hsym 2 0, hsym 2 1]
            at c00 c02 c10 c11 c21 c22
          simp only [Qq, Bq, Mv, lf, vec0, vec1, vec2, hsym 1 0, hsym 2 0, hsym 2 1] at hQP
          have s0 : lf (A 0) P ^ 2 = 0 := by
            simp only [lf]
            linear_combination A 0 0 * hQP - P 1 ^ 2 * c22 - P 2 ^ 2 * c11 +
              2 * P 1 * P 2 * c21
          have s1 : lf (A 1) P ^ 2 = 0 := by
            simp only [lf, hsym 1 0]
            linear_combination A 1 1 * hQP - P 2 ^ 2 * c00 - P 0 ^ 2 * c22 +
              2 * P 2 * P 0 * c02
          have s2 : lf (A 2) P ^ 2 = 0 := by
            simp only [lf, hsym 2 0, hsym 2 1]
            linear_combination A 2 2 * hQP - P 0 ^ 2 * c11 - P 1 ^ 2 * c00 +
              2 * P 0 * P 1 * c10
          exact v3_ext (by simpa [Mv] using pow_eq_zero_iff two_ne_zero |>.mp s0)
            (by simpa [Mv] using pow_eq_zero_iff two_ne_zero |>.mp s1)
            (by simpa [Mv] using pow_eq_zero_iff two_ne_zero |>.mp s2)
        · exact ⟨_, h2, k2⟩
      · exact ⟨_, h1, k1⟩
    · exact ⟨_, h0, k0⟩
  -- `n` is not proportional to `P`
  have hcn : cross n P ≠ 0 := by
    intro h
    have hsm := smul_of_cross hP0 h
    rw [hsm, Mv_smul] at hAn
    rcases smul_eq_zero.mp hAn with h' | h'
    · exact hn0 (by rw [hsm, h', zero_smul])
    · exact hAP h'
  -- the real line through `P` and `n` lies in the curve
  have hnn : Qq A n = 0 := by simp only [Qq, Bq, hAn, lf, Pi.zero_apply]; ring
  have hPn : Bq A P n = 0 := by
    rw [Bq_symm hsym]; simp only [Bq, hAn, lf, Pi.zero_apply]; ring
  have hM : ∀ j : Fin 3, ∑ k, lf (y 0 k) P ^ 3 = ∑ k, lf (y k j) P ^ 3 ∧
      ∑ k, lf (y 0 k) P ^ 2 * lf (y 0 k) n = ∑ k, lf (y k j) P ^ 2 * lf (y k j) n ∧
      ∑ k, lf (y 0 k) P * lf (y 0 k) n ^ 2 = ∑ k, lf (y k j) P * lf (y k j) n ^ 2 ∧
      ∑ k, lf (y 0 k) n ^ 3 = ∑ k, lf (y k j) n ^ 3 := by
    intro j
    obtain ⟨ℓ, hℓ⟩ := hdiv 0 j
    exact moments_of_line (fun k => lf (y 0 k) P) (fun k => lf (y 0 k) n)
      (fun k => lf (y k j) P) (fun k => lf (y k j) n) (fun l t => by
        have := hℓ (l • P + t • n)
        rw [Qq_param2 hsym, hP, hnn, hPn] at this
        simp only [lf_add, lf_smul, mul_zero, add_zero, zero_mul, sub_eq_zero] at this
        exact this)
  obtain ⟨κ, hκ⟩ := line_core (fun i j => lf (y i j) P) (fun i j => (lf (y i j) n : ℂ)) hpos hinj
    (fun j => (hM j).1) (fun j => by exact_mod_cast (hM j).2.1)
    (fun j => by exact_mod_cast (hM j).2.2.1) (fun j => by exact_mod_cast (hM j).2.2.2)
  obtain ⟨i, j, k, l, m, o, hdet⟩ := hemb
  have hframe : det3 n (cross n P) P ≠ 0 := by
    rw [det3_cross_mid]; exact neg_ne_zero.mpr (lf_self_pos hcn).ne'
  have e : ∀ i j, (1 : ℂ) * (lf (y i j) n : ℂ) + 0 * (lf (y i j) (cross n P) : ℂ) =
      κ * (lf (y i j) P : ℂ) := fun i j => by rw [one_mul, zero_mul, add_zero]; exact hκ i j
  exact one_ne_zero (cramer_ab (frame_det_ne hframe hdet) (e i j) (e k l) (e m o)).1

/-- **Degenerate curves of degree two (and the whole plane) through a positive distinct point.**
With `det A = 0`, polynomial containment of `Xᵀ A X = 0` in the cube variety is impossible for a
linearly embedded plane through a real point `P` of the curve with positive distinct
coordinates. -/
theorem singular_quadric (hsym : ∀ i j, A i j = A j i) (hdet : det3 (A 0) (A 1) (A 2) = 0)
    (y : Fin 3 → Fin 3 → V3) (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0)
    (hdiv : ∀ i j, ∃ ℓ : V3, ∀ X : V3,
      ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = Qq A X * lf ℓ X)
    {P : V3} (hP : Qq A P = 0) (hpos : ∀ i j, 0 < lf (y i j) P)
    (hinj : Function.Injective2 fun i j => lf (y i j) P) : False := by
  by_cases hAP : Mv A P = 0
  · have hP0 := ne_zero_of_pos hpos
    have hc : P 0 ≠ 0 ∨ P 1 ≠ 0 ∨ P 2 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hP0 (v3_ext h.1 h.2.1 h.2.2)
    rcases hc with h | h | h
    · refine singular_point_case hsym (U := ![0, 1, 0]) (V := ![0, 0, 1]) hAP ?_ y hemb hdiv
        hpos hinj
      have : det3 ![0, 1, 0] ![0, 0, 1] P = P 0 := by simp only [det3, vec0, vec1, vec2]; ring
      rw [this]; exact h
    · refine singular_point_case hsym (U := ![0, 0, 1]) (V := ![1, 0, 0]) hAP ?_ y hemb hdiv
        hpos hinj
      have : det3 ![0, 0, 1] ![1, 0, 0] P = P 1 := by simp only [det3, vec0, vec1, vec2]; ring
      rw [this]; exact h
    · refine singular_point_case hsym (U := ![1, 0, 0]) (V := ![0, 1, 0]) hAP ?_ y hemb hdiv
        hpos hinj
      have : det3 ![1, 0, 0] ![0, 1, 0] P = P 2 := by simp only [det3, vec0, vec1, vec2]; ring
      rw [this]; exact h
  · exact tangent_line_case hsym hdet hAP hP y hemb hdiv hpos hinj

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.moment_rigid
#print axioms OMA.SemiMagicCubes.ConicSection.four_ratio
#print axioms OMA.SemiMagicCubes.ConicSection.line_core
#print axioms OMA.SemiMagicCubes.ConicSection.cramer_ab
#print axioms OMA.SemiMagicCubes.ConicSection.exists_isotropic
#print axioms OMA.SemiMagicCubes.ConicSection.moments_of_H
#print axioms OMA.SemiMagicCubes.ConicSection.singular_point_case
#print axioms OMA.SemiMagicCubes.ConicSection.tangent_line_case
#print axioms OMA.SemiMagicCubes.ConicSection.singular_quadric
