import CommonBaseProducts

/-! Primitive integer offsets determine the integer cube values of a normalized base. -/

namespace OMA.SemiMagicCubes.PrimitiveShapeBase

open CommonBaseDenominator

private theorem gcd_of_cubes (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ i ∈ s, ∃ y : ℕ, f i = y^3) : ∃ y : ℕ, s.gcd f = y^3 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a,ha⟩ := h i (by simp)
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨a.gcd b, by rw [Finset.gcd_insert,ha,hb]; exact Nat.pow_gcd_pow⟩

private theorem remove_factor {s : Finset ℕ} {f : ℕ → ℕ} (hg : s.gcd f = 1) {m : ℕ}
    (h : ∀ i ∈ s, ∃ k : ℕ, m*f i = k^3) : ∃ k : ℕ, m = k^3 := by
  obtain ⟨k,hk⟩ := gcd_of_cubes s _ h
  exact ⟨k,by simpa [Finset.gcd_mul_left,hg] using hk⟩

/-- For offsets of gcd one including zero, the reduced numerator plus each
denominator-scaled offset is already an integer cube. -/
theorem primitive_cells {D : List ℕ} {T : ℚ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (h : AtBase D T) :
    ∀ d ∈ D, ∃ k : ℕ, T.num.natAbs + T.den*d = k^3 := by
  let f (d : ℕ) := T.num.natAbs + T.den*d
  let g := D.toFinset.gcd f
  have ga : g ∣ T.num.natAbs := by
    simpa [f] using (Finset.gcd_dvd (f := f) (List.mem_toFinset.mpr h0))
  have gc : g.Coprime T.den := T.reduced.coprime_dvd_left ga
  have hg : g = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hD]
    apply Finset.dvd_gcd
    intro i hi
    have hg' : g ∣ T.num.natAbs+T.den*i := Finset.gcd_dvd hi
    exact gc.dvd_of_dvd_mul_left ((Nat.dvd_add_right ga).mp hg')
  have num : (T.num.natAbs : ℤ) = T.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr h.1).le
  intro d hd
  apply remove_factor hg
  intro e he
  apply remove_factor hg
  intro j hj
  obtain ⟨k,eq⟩ := triple_cube h hd (List.mem_toFinset.mp he) (List.mem_toFinset.mp hj)
  refine ⟨k.natAbs, ?_⟩
  have castf (i : ℕ) : (f i : ℤ) = T.num+(T.den:ℤ)*i := by simp [f,num]
  rw [← castf d, ← castf e, ← castf j] at eq
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs eq

/-- The converse uses the root at offset zero as the common normalizing root. -/
theorem primitive_iff {D : List ℕ} {T : ℚ} (h0 : 0 ∈ D)
    (hD : D.toFinset.gcd id = 1) (hT : 0 < T) :
    AtBase D T ↔ ∀ d ∈ D, ∃ k : ℕ, T.num.natAbs + T.den*d = k^3 := by
  refine ⟨primitive_cells h0 hD, fun h => ⟨hT, ?_⟩⟩
  obtain ⟨a,ha⟩ := h 0 h0
  simp at ha
  have num : (T.num.natAbs : ℚ) = T * T.den := by
    rw [Rat.mul_den_eq_num]
    calc
      (T.num.natAbs : ℚ) = ((T.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = (T.num : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hT).le)
  have ea : T*T.den = (a:ℚ)^3 := by rw [← num]; exact_mod_cast ha
  intro d hd
  obtain ⟨b,hb⟩ := h d hd
  have eb : T*T.den + (T.den:ℚ)*d = (b:ℚ)^3 := by rw [← num]; exact_mod_cast hb
  refine ⟨(b:ℚ)/a, ?_⟩
  rw [div_pow, ← ea, ← eb]
  field_simp

theorem control_cells {T : ℚ} (h : AtBase offsets T) :
    ∀ d ∈ offsets, ∃ k : ℕ, T.num.natAbs + T.den*d = k^3 :=
  primitive_cells (by decide) (by decide +kernel) h

#print axioms primitive_cells
#print axioms primitive_iff
#print axioms control_cells

/-- A common divisor of two primitive roots has its cube dividing their offset difference. -/
theorem shared_divisor {T : ℚ} {d e a b g : ℕ}
    (ea : T.num.natAbs + T.den*d = a^3) (eb : T.num.natAbs + T.den*e = b^3)
    (ha : g ∣ a) (hb : g ∣ b) : g.Coprime T.den ∧ g^3 ∣ e-d := by
  have ca : (a^3).Coprime T.den := by
    rw [← ea, Nat.coprime_add_mul_left_left]
    exact T.reduced
  have cop := ca.coprime_dvd_left (dvd_pow ha (by decide : 3 ≠ 0))
  refine ⟨cop, (cop.pow_left 3).dvd_of_dvd_mul_left ?_⟩
  have sub := Nat.dvd_sub (pow_dvd_pow_of_dvd hb 3) (pow_dvd_pow_of_dvd ha 3)
  rwa [← ea, ← eb, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at sub

/-- All nine canonical roots of the control must be pairwise coprime. -/
theorem control_pairwise {T : ℚ} (h : AtBase offsets T) {d e a b : ℕ}
    (hd : d ∈ offsets) (he : e ∈ offsets) (hlt : d < e)
    (ea : T.num.natAbs + T.den*d = a^3) (eb : T.num.natAbs + T.den*e = b^3) :
    a.Coprime b := by
  by_contra hn
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨cop,gap⟩ := shared_divisor ea eb ha hb
  have unit := hp.coprime_iff_not_dvd.mp cop
  have bound : offsets.all (· ≤ 139) = true := by decide
  have emax := of_decide_eq_true (List.all_eq_true.mp bound _ he)
  have size := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) gap
  have small : p < 6 := by
    by_contra! hge
    have big := Nat.pow_le_pow_left hge 3
    omega
  have check : offsets.all (fun i => offsets.all (fun j => decide (i < j → ¬ 125 ∣ j-i))) = true := by decide
  have no125 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check _ hd) _ he)
  interval_cases p <;> first
    | exact unit ((by decide : 2 ∣ 18).trans (small_divisors h))
    | exact unit ((by decide : 3 ∣ 18).trans (small_divisors h))
    | exact no125 hlt gap
    | norm_num at hp

#print axioms shared_divisor
#print axioms control_pairwise

/-- Pairwise coprimality is compatible with a single positive cube rectangle. -/
theorem coprime_rectangle : (23:ℕ)^3 + 163^3 = 121^3 + 137^3 ∧
    [23,121,137,163].Pairwise Nat.Coprime := by decide +kernel

#print axioms coprime_rectangle

end OMA.SemiMagicCubes.PrimitiveShapeBase
