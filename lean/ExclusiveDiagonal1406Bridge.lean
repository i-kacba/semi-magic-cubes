import ExclusiveDiagonal1406Curve
import ExclusiveDiagonalMW

/-! # The point of a `(37,1,38)` row on `y² = x³ + 16·1406²`

Suppose a primitive scale-133 row has exclusive decomposition `(37,1,38)`. Then
`b − a = h·37A³`, `c − b = h·B³`, `c − a = h·38C³`, so `37A³ + B³ = 38C³`, and

  `R = (−148·AB/C², 10952·A³/C³ − 5624)`

is a rational point of `E₆ : y² = x³ + 31629376`. With `s = A/C` and `r = B/C`:
`x = −4·37·sr`, `y = 4(2·37²s³ − 1406)`, and `Y² − X³ − D = 148³s³(37s³ + r³ − 38)`.

* `R_mem`: at a good prime `ℓ ∤ 2·19·37`, the reduction of `R` lies in
  `ExclusiveDiagonal1406Curve.allowed6 ℓ U` whenever the row ratio
  `[c − a : b − a] = [38C³ : 37A³]` lies in `U`. When `ℓ ∣ C`, the point reduces to `0` and the
  ratio is `0`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Bridge

open WeierstrassCurve ExclusiveDiagonal1406Curve
open ExclusiveDiagonalMW (coords projN proj_eq inv pow_sub_two val_of_cast cast_sub_mod
  den_cast_ne)
open ExclusiveDiagonalReduction (Good redHom Intg intg_nat)

/-- `x = −148·A·B/C²`. -/
def xR (A B C : ℕ) : ℚ := Rat.divInt (-148 * A * B) ((C : ℤ) ^ 2)

/-- `y = 10952·A³/C³ − 5624`. -/
def yR (A C : ℕ) : ℚ := Rat.divInt (10952 * (A : ℤ) ^ 3 - 5624 * (C : ℤ) ^ 3) ((C : ℤ) ^ 3)

theorem xR_eq {A B C : ℕ} (hC : 0 < C) : xR A B C = -148 * ((A : ℚ) / C) * ((B : ℚ) / C) := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [xR, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem yR_eq {A C : ℕ} (hC : 0 < C) : yR A C = 10952 * ((A : ℚ) / C) ^ 3 - 5624 := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [yR, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem R_eq {A B C : ℕ} (hC : 0 < C) (heq : 37 * A ^ 3 + B ^ 3 = 38 * C ^ 3) :
    yR A C ^ 2 = xR A B C ^ 3 + 31629376 := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have hsr : 37 * ((A : ℚ) / C) ^ 3 + ((B : ℚ) / C) ^ 3 = 38 := by
    have hq : 37 * (A : ℚ) ^ 3 + (B : ℚ) ^ 3 = 38 * (C : ℚ) ^ 3 := by exact_mod_cast heq
    rw [div_pow, div_pow]
    field_simp
    linear_combination hq
  rw [xR_eq hC, yR_eq hC]
  linear_combination (3241792 * ((A : ℚ) / C) ^ 3) * hsr

/-- The rational point of `37A³ + B³ = 38C³`. -/
def Rpt {A B C : ℕ} (hC : 0 < C) (heq : 37 * A ^ 3 + B ^ 3 = 38 * C ^ 3) : E6.Point :=
  .some (xR A B C) (yR A C) (E6_nonsing (R_eq hC heq))

/-- The reduction of the row point lies in `allowed6 ℓ U` when the row ratio lies in `U`. -/
theorem R_mem {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h37 : ¬ ℓ ∣ 37) (h38 : ¬ ℓ ∣ 38)
    (h148 : ¬ ℓ ∣ 148) (g : Good ℓ (31629376 : ℚ) (31629376 : ZMod ℓ)) {U : List ℕ}
    {A B C : ℕ} (hC : 0 < C) (heq : 37 * A ^ 3 + B ^ 3 = 38 * C ^ 3) (cA : Nat.Coprime A C)
    (cB : Nat.Coprime B C) (hU : projN ℓ (38 * C ^ 3) (37 * A ^ 3) ∈ U) :
    coords (redHom g (Rpt hC heq)) ∈ allowed6 ℓ U := by
  have hl : ℓ.Prime := Fact.out
  have lpos := hl.pos
  by_cases hd : ℓ ∣ C
  · -- the point reduces to `0`, and the ratio is `0`
    have hA : ¬ ℓ ∣ A := fun h => by
      have := Nat.dvd_gcd h hd
      rw [cA.gcd_eq_one] at this
      exact hl.not_dvd_one this
    have hB : ¬ ℓ ∣ B := fun h => by
      have := Nat.dvd_gcd h hd
      rw [cB.gcd_eq_one] at this
      exact hl.not_dvd_one this
    have hinf : ¬ Intg ℓ (xR A B C) := by
      intro hi
      have e : xR A B C * ((C ^ 2 : ℕ) : ℚ) = -((148 * A * B : ℕ) : ℚ) := by
        have hC' : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
        rw [xR_eq hC]
        push_cast
        field_simp
      have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
      rw [ExclusiveDiagonalReduction.cast_mul hi (intg_nat _), Rat.cast_natCast, Rat.cast_neg,
        Rat.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow hd two_ne_zero), mul_zero,
        zero_eq_neg, ZMod.natCast_eq_zero_iff] at e2
      rcases (Nat.Prime.dvd_mul hl).mp e2 with h | h
      · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · exact h148 h
        · exact hA h
      · exact hB h
    have h0 : projN ℓ (38 * C ^ 3) (37 * A ^ 3) = 0 := by
      have hq : 37 * A ^ 3 % ℓ ≠ 0 := fun h => by
        rcases (Nat.Prime.dvd_mul hl).mp (Nat.dvd_of_mod_eq_zero h) with h | h
        · exact h37 h
        · exact hA (hl.dvd_of_dvd_pow h)
      rw [projN, if_neg hq]
      exact Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) 38) _)
    rw [h0] at hU
    rw [Rpt, red_inf g _ hinf]
    simp only [allowed6, List.contains_iff_mem.mpr hU, if_true]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  · have dx : ((xR A B C).den : ℤ) ∣ (C : ℤ) ^ 2 := Rat.den_dvd _ _
    have dy : ((yR A C).den : ℤ) ∣ (C : ℤ) ^ 3 := Rat.den_dvd _ _
    have hxd : ((xR A B C).den : ZMod ℓ) ≠ 0 :=
      den_cast_ne (m := C ^ 2) (by exact_mod_cast dx) (fun h => hd (hl.dvd_of_dvd_pow h))
    have hyd : ((yR A C).den : ZMod ℓ) ≠ 0 :=
      den_cast_ne (m := C ^ 3) (by exact_mod_cast dy) (fun h => hd (hl.dvd_of_dvd_pow h))
    rw [Rpt, coords_red g _ hxd]
    have pC : (C : ZMod ℓ) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    -- the residues `s = A/C`, `r = B/C`
    obtain ⟨sN, hsN⟩ : ∃ s, s = A * inv ℓ C % ℓ := ⟨_, rfl⟩
    obtain ⟨rN, hrN⟩ : ∃ r, r = B * inv ℓ C % ℓ := ⟨_, rfl⟩
    have cs : (sN : ZMod ℓ) = A / C := by
      rw [hsN, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
        pow_sub_two h2, div_eq_mul_inv]
    have cr : (rN : ZMod ℓ) = B / C := by
      rw [hrN, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
        pow_sub_two h2, div_eq_mul_inv]
    have heqz : 37 * (A : ZMod ℓ) ^ 3 + (B : ZMod ℓ) ^ 3 = 38 * (C : ZMod ℓ) ^ 3 := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod ℓ) heq
    have cx : ((xR A B C : ℚ) : ZMod ℓ) = -148 * sN * rN := by
      have e : xR A B C * ((C ^ 2 : ℕ) : ℚ) = ((-148 * (A : ℤ) * B : ℤ) : ℚ) := by
        rw [xR_eq hC]
        have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
        push_cast
        field_simp
      have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
      rw [Rat.cast_mul_of_ne_zero hxd (by simp), Rat.cast_natCast, Rat.cast_intCast] at e2
      push_cast at e2
      rw [cs, cr]
      field_simp
      linear_combination e2
    have cy : ((yR A C : ℚ) : ZMod ℓ) = 10952 * sN ^ 3 - 5624 := by
      have e : yR A C * ((C ^ 3 : ℕ) : ℚ) =
          ((10952 * (A : ℤ) ^ 3 - 5624 * (C : ℤ) ^ 3 : ℤ) : ℚ) := by
        rw [yR_eq hC]
        have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
        push_cast
        field_simp
      have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
      rw [Rat.cast_mul_of_ne_zero hyd (by simp), Rat.cast_natCast, Rat.cast_intCast] at e2
      push_cast at e2
      rw [cs]
      field_simp
      linear_combination e2
    have vx : ((xR A B C : ℚ) : ZMod ℓ).val = (ℓ - 148 * sN * rN % ℓ) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by rw [ZMod.natCast_mod, cast_sub_mod, cx]; push_cast; ring)
    have vy : ((yR A C : ℚ) : ZMod ℓ).val = (10952 * sN ^ 3 + (ℓ - 5624 % ℓ)) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by
        rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod, cy]; push_cast; ring)
    have hres : (37 * sN ^ 3 + rN ^ 3) % ℓ = 38 % ℓ := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [cs, cr]
      field_simp
      linear_combination heqz
    have hUs : U.contains (projN ℓ 38 (37 * sN ^ 3)) = true := by
      rw [List.contains_iff_mem]
      rw [proj_eq h2 (v' := 38 * C ^ 3) (q' := 37 * A ^ 3) ?_ ?_ ?_]
      · exact hU
      · rintro ⟨x, -⟩; exact h38 (Nat.dvd_of_mod_eq_zero x)
      · rintro ⟨x, -⟩
        rcases (Nat.Prime.dvd_mul hl).mp (Nat.dvd_of_mod_eq_zero x) with h | h
        · exact h38 h
        · exact hd (hl.dvd_of_dvd_pow h)
      · rw [← ZMod.natCast_eq_natCast_iff']
        push_cast
        rw [cs]
        field_simp
    rw [vx, vy, allowed6, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨sN, List.mem_range.mpr (by rw [hsN]; exact Nat.mod_lt _ lpos), ?_⟩
    rw [List.mem_filterMap]
    exact ⟨rN, List.mem_range.mpr (by rw [hrN]; exact Nat.mod_lt _ lpos),
      by rw [if_pos ⟨hres, hUs⟩]⟩

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Bridge

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Bridge.R_eq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Bridge.R_mem
