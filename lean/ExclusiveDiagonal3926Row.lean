import ExclusiveDiagonal3926Sieve
import RowDifferenceLabelHeight

/-! # The class `(1,151,26)` for actual rows, from rank at most two

Suppose a primitive scale-133 row (`H = 152551`, `K = 8727992`) has exclusive decomposition
`(1,151,26)`. Then `b - a = h·A³`, `c - b = h·151B³`, `c - a = h·26C³`, so `A³ + 151B³ = 26C³`,
and

  `R = (-604·AB/C², 1208·A³/C³ - 15704)`

is a rational point of `E₃ : y² = x³ + 246615616`. With `s = A/C` and `r = B/C`, we have
`x = -4·151·sr`, `y = 4(2·151s³ - 3926)` and `151s³(26 - s³) = 151²(sr)³`.

* `R_mem`: at a good prime `ℓ ∤ 2·13·151` the reduction of `R` lies in
  `ExclusiveDiagonal3926Sieve.allowed ℓ U` whenever the row ratio `[c-a : b-a] = [26C³ : A³]` lies
  in `U`. When `ℓ ∣ C` the point reduces to `0` and the ratio is `0`.
* `not_1_151_26`, `row_not_1_151_26`: under `FiniteIndex3926` no such row exists. The row ratios at
  5 and 11 are `ExclusiveDiagonalMW.rowU5` and `ExclusiveDiagonalTorsion.rowU`, and the sieve is
  `ExclusiveDiagonal3926Sieve.sieve_point`.

The only hypothesis is `FiniteIndex3926`. Torsion, saturation at 2 and 3, the reduction maps and the
finite sieve are all proved.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Row

open WeierstrassCurve RowLabelDenominators ExclusiveDiagonal3926Sieve
open ExclusiveDiagonalMW (coords projN proj_eq inv pow_sub_two val_of_cast cast_sub_mod row_u
  den_cast_ne)
open ExclusiveDiagonalReduction (Good redHom Intg intg_nat)

/-- `x = -604·A·B/C²`. -/
def xR (A B C : ℕ) : ℚ := Rat.divInt (-604 * A * B) ((C : ℤ) ^ 2)

/-- `y = 1208·A³/C³ - 15704`. -/
def yR (A C : ℕ) : ℚ := Rat.divInt (1208 * (A : ℤ) ^ 3 - 15704 * (C : ℤ) ^ 3) ((C : ℤ) ^ 3)

theorem xR_eq {A B C : ℕ} (hC : 0 < C) : xR A B C = -604 * ((A : ℚ) / C) * ((B : ℚ) / C) := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [xR, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem yR_eq {A C : ℕ} (hC : 0 < C) : yR A C = 1208 * ((A : ℚ) / C) ^ 3 - 15704 := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [yR, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem R_eq {A B C : ℕ} (hC : 0 < C) (heq : A ^ 3 + 151 * B ^ 3 = 26 * C ^ 3) :
    yR A C ^ 2 = xR A B C ^ 3 + 246615616 := by
  have h2 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have hsr : ((A : ℚ) / C) ^ 3 + 151 * ((B : ℚ) / C) ^ 3 = 26 := by
    have hq : (A : ℚ) ^ 3 + 151 * (B : ℚ) ^ 3 = 26 * (C : ℚ) ^ 3 := by exact_mod_cast heq
    rw [div_pow, div_pow]
    field_simp
    linear_combination hq
  rw [xR_eq hC, yR_eq hC]
  linear_combination (1459264 * ((A : ℚ) / C) ^ 3) * hsr

/-- The rational point of `A³ + 151B³ = 26C³`. -/
def Rpt {A B C : ℕ} (hC : 0 < C) (heq : A ^ 3 + 151 * B ^ 3 = 26 * C ^ 3) : E3.Point :=
  .some (xR A B C) (yR A C) (E3_nonsing (R_eq hC heq))

/-- The reduction of the row point lies in `allowed ℓ U` when the row ratio lies in `U`. -/
theorem R_mem {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h26 : ¬ ℓ ∣ 26) (h604 : ¬ ℓ ∣ 604)
    (g : Good ℓ (246615616 : ℚ) (246615616 : ZMod ℓ)) {U : List ℕ} {A B C : ℕ} (hC : 0 < C)
    (heq : A ^ 3 + 151 * B ^ 3 = 26 * C ^ 3) (cA : Nat.Coprime A C) (cB : Nat.Coprime B C)
    (hU : projN ℓ (26 * C ^ 3) (1 * A ^ 3) ∈ U) :
    coords (redHom g (Rpt hC heq)) ∈ allowed ℓ U := by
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
      have e : xR A B C * ((C ^ 2 : ℕ) : ℚ) = -((604 * A * B : ℕ) : ℚ) := by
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
        · exact h604 h
        · exact hA h
      · exact hB h
    have h0 : projN ℓ (26 * C ^ 3) (1 * A ^ 3) = 0 := by
      have hq : 1 * A ^ 3 % ℓ ≠ 0 := fun h =>
        hA (hl.dvd_of_dvd_pow (by simpa using Nat.dvd_of_mod_eq_zero h))
      rw [projN, if_neg hq]
      exact Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) 26) _)
    rw [h0] at hU
    rw [Rpt, red_inf g _ hinf]
    simp only [allowed, List.contains_iff_mem.mpr hU, if_true]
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
    have heqz : (A : ZMod ℓ) ^ 3 + 151 * (B : ZMod ℓ) ^ 3 = 26 * (C : ZMod ℓ) ^ 3 := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod ℓ) heq
    have cx : ((xR A B C : ℚ) : ZMod ℓ) = -604 * sN * rN := by
      have e : xR A B C * ((C ^ 2 : ℕ) : ℚ) = ((-604 * (A : ℤ) * B : ℤ) : ℚ) := by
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
    have cy : ((yR A C : ℚ) : ZMod ℓ) = 1208 * sN ^ 3 - 15704 := by
      have e : yR A C * ((C ^ 3 : ℕ) : ℚ) =
          ((1208 * (A : ℤ) ^ 3 - 15704 * (C : ℤ) ^ 3 : ℤ) : ℚ) := by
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
    have vx : ((xR A B C : ℚ) : ZMod ℓ).val = (ℓ - 604 * sN * rN % ℓ) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by rw [ZMod.natCast_mod, cast_sub_mod, cx]; push_cast; ring)
    have vy : ((yR A C : ℚ) : ZMod ℓ).val = (1208 * sN ^ 3 + (ℓ - 15704 % ℓ)) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by
        rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod, cy]; push_cast; ring)
    have hres : (sN ^ 3 + 151 * rN ^ 3) % ℓ = 26 % ℓ := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [cs, cr]
      field_simp
      linear_combination heqz
    have hUs : U.contains (projN ℓ 26 (sN ^ 3)) = true := by
      rw [List.contains_iff_mem]
      rw [proj_eq h2 (v' := 26 * C ^ 3) (q' := 1 * A ^ 3) ?_ ?_ ?_]
      · exact hU
      · rintro ⟨x, -⟩; exact h26 (Nat.dvd_of_mod_eq_zero x)
      · rintro ⟨x, -⟩
        rcases (Nat.Prime.dvd_mul hl).mp (Nat.dvd_of_mod_eq_zero x) with h | h
        · exact h26 h
        · exact hd (hl.dvd_of_dvd_pow h)
      · rw [← ZMod.natCast_eq_natCast_iff']
        push_cast
        rw [cs]
        field_simp
    rw [vx, vy, allowed, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨sN, List.mem_range.mpr (by rw [hsN]; exact Nat.mod_lt _ lpos), ?_⟩
    rw [List.mem_filterMap]
    exact ⟨rN, List.mem_range.mpr (by rw [hrN]; exact Nat.mod_lt _ lpos),
      by rw [if_pos ⟨hres, hUs⟩]⟩

/-- **Exclusion of `(1,151,26)` from rank at most two.** Under `FiniteIndex3926`, no primitive
scale-133 row has `b - a = h·A³`, `c - b = h·151B³`, `c - a = h·26C³` with the exclusive parts
coprime. -/
theorem not_1_151_26 (hFI : FiniteIndex3926) {a b c w h A B C : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (hC : 0 < C)
    (e0 : b - a = h * (1 * A ^ 3)) (e1 : c - b = h * (151 * B ^ 3))
    (e2 : c - a = h * (26 * C ^ 3)) (c02 : Nat.Coprime (1 * A ^ 3) (26 * C ^ 3))
    (c12 : Nat.Coprime (151 * B ^ 3) (26 * C ^ 3)) : False := by
  have hsum : h * (1 * A ^ 3) + h * (151 * B ^ 3) = h * (26 * C ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  have heq : A ^ 3 + 151 * B ^ 3 = 26 * C ^ 3 := by
    rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  have cC : ∀ {k : ℕ}, Nat.Coprime k (26 * C ^ 3) → Nat.Coprime k C := fun hk =>
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self C three_ne_zero) 26) hk
  have cA : Nat.Coprime A C := Nat.Coprime.coprime_dvd_left
    (by rw [one_mul]; exact dvd_pow_self A three_ne_zero) (cC c02)
  have cB : Nat.Coprime B C := Nat.Coprime.coprime_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self B three_ne_zero) 151) (cC c12)
  have u5 := row_u (ℓ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ExclusiveDiagonalMW.rowU5 hab hbc cop hb hc hh e0 e2 c02
  have u11 := row_u (ℓ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ExclusiveDiagonalTorsion.rowU.1 hab hbc cop hb hc hh e0 e2 c02
  exact sieve_point hFI _ ⟨R_mem (by norm_num) (by norm_num) (by norm_num) g5 hC heq cA cB u5,
    R_mem (by norm_num) (by norm_num) (by norm_num) g11 hC heq cA cB u11⟩

/-- **No scale-133 row has exclusive decomposition `(1,151,26)`, given `FiniteIndex3926`.** -/
theorem row_not_1_151_26 (hFI : FiniteIndex3926) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (1, 151, 26) := by
  intro htw
  simp only [Prod.mk.injEq] at htw
  obtain ⟨t0, t1, t2⟩ := htw
  set s := r.differences
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have q0 : s.q = s.twist 0 * r.rootDen 0 ^ 3 := s.step_eq_twist 0
  have q1 : s.t = s.twist 1 * r.rootDen 1 ^ 3 := s.step_eq_twist 1
  have q2 : s.v = s.twist 2 * r.rootDen 2 ^ 3 := s.step_eq_twist 2
  rw [t0] at q0
  rw [t1] at q1
  rw [t2] at q2
  have e0 : r.b - r.a = s.h * (1 * r.rootDen 0 ^ 3) := by
    rw [← q0, s.b_eq, Nat.add_sub_cancel_left, mul_comm]
  have e1 : r.c - r.b = s.h * (151 * r.rootDen 1 ^ 3) := by
    rw [← q1, s.c_eq, Nat.add_sub_cancel_left, mul_comm]
  have e2 : r.c - r.a = s.h * (26 * r.rootDen 2 ^ 3) := by
    rw [← q2, s.c_eq_a, Nat.add_sub_cancel_left, mul_comm]
  have c02 : Nat.Coprime (1 * r.rootDen 0 ^ 3) (26 * r.rootDen 2 ^ 3) := by
    rw [← q0, ← q2]; exact Nat.coprime_self_add_right.mpr s.cop
  have c12 : Nat.Coprime (151 * r.rootDen 1 ^ 3) (26 * r.rootDen 2 ^ 3) := by
    rw [← q1, ← q2]; exact Nat.coprime_add_self_right.mpr s.cop.symm
  exact not_1_151_26 hFI r.ab r.bc r.cop hb hc s.hp (r.rootDen_pos 2) e0 e1 e2 c02 c12

/-- The same exclusion from full Mordell–Weil generation `E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT`. -/
theorem row_not_1_151_26_of_gen (hG : Gen3926) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (1, 151, 26) :=
  row_not_1_151_26 (finiteIndex_of_gen hG) r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Row

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Row.R_mem
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Row.not_1_151_26
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Row.row_not_1_151_26
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Row.row_not_1_151_26_of_gen
