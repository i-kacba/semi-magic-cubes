import SixGapSharpness

/-! One positive grid realizes the sharp local gap valuations at 2, 3, 7 and 13
and the sharp root determinant valuations at 2 and 3. -/

namespace OMA.SemiMagicCubes.DeterminantControls

open SixGapSharpness

/-- The offsets satisfy the certificates for all four primes simultaneously. -/
def value (i j : Fin 3) : ℤ :=
  31917598721 + (![0, 2103229130184, 4113052249663] : Fin 3 → ℤ) i +
    (![0, 590722416648, 1239802310647] : Fin 3 → ℤ) j

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R

def unitPart (p : ℕ) (k : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) : ℤ :=
  value i j / (p : ℤ) ^ (3 * k i j)

theorem value_grid : IsAdditive value ∧ (∀ i j, 0 < value i j) ∧ value.Injective2 ∧
    (∀ i, StrictMono (value i)) ∧ (∀ j, StrictMono (fun i => value i j)) := by
  unfold IsAdditive Function.Injective2 StrictMono
  decide +kernel

theorem exact_gap_valuations :
    padicValInt 2 (gapProduct value) = 6 ∧ padicValInt 3 (gapProduct value) = 6 ∧
    padicValInt 7 (gapProduct value) = 4 ∧ padicValInt 13 (gapProduct value) = 2 := by
  refine ⟨padicValInt_eq (by decide +kernel) (by decide +kernel),
    padicValInt_eq (by decide +kernel) (by decide +kernel),
    padicValInt_eq (by decide +kernel) (by decide +kernel),
    padicValInt_eq (by decide +kernel) (by decide +kernel)⟩

private theorem scaled_cube {p : ℕ} [Fact p.Prime] (k : Fin 3 → Fin 3 → ℕ)
    (fac : ∀ i j, value i j = (p : ℤ) ^ (3 * k i j) * unitPart p k i j)
    (u : Mat ℤ_[p]) (hu : ∀ i j, u i j ^ 3 = (unitPart p k i j : ℤ_[p])) (i j : Fin 3) :
    ((p : ℤ_[p]) ^ k i j * u i j) ^ 3 = (value i j : ℤ_[p]) := by
  rw [mul_pow, hu, fac i j, ← pow_mul, mul_comm (k i j) 3]
  push_cast
  rfl

private def residuesTwo : Mat (ZMod 8) := !![1,1,6; 1,1,4; 4,2,7]
private def residuesThree : Mat (ZMod 27) := !![17,26,24; 8,17,3; 9,21,1]

theorem determinant_two : ∃ x : Mat ℤ_[2], (∀ i j, x i j ^ 3 = (value i j : ℤ_[2])) ∧
    PadicInt.toZModPow 3 x.det = 4 := by
  have units (i j : Fin 3) : ∃ u : ℤ_[2], u ^ 3 = (unitPart 2 kTwo i j : ℤ_[2]) := by
    apply cube_of_mod_p (a := 1)
    · decide
    · revert i j; decide +kernel
  choose u hu using units
  let x : Mat ℤ_[2] := fun i j => 2 ^ kTwo i j * u i j
  refine ⟨x, scaled_cube kTwo (by decide +kernel) u hu, ?_⟩
  let π : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have table : ∀ (i j : Fin 3) (w : ZMod 8), w ^ 3 = (unitPart 2 kTwo i j : ZMod 8) →
      2 ^ kTwo i j * w = residuesTwo i j := by decide +kernel
  have red : π.mapMatrix x = residuesTwo := by
    ext i j
    change π (2 ^ kTwo i j * u i j) = _
    rw [map_mul, map_pow, map_ofNat]
    apply table
    simpa using congrArg π (hu i j)
  change π x.det = _
  rw [π.map_det, red, Matrix.det_fin_three]
  decide +kernel

theorem determinant_three : ∃ x : Mat ℤ_[3], (∀ i j, x i j ^ 3 = (value i j : ℤ_[3])) ∧
    PadicInt.toZModPow 3 x.det = 18 := by
  have units (i j : Fin 3) : ∃ u : ℤ_[3], u ^ 3 = (unitPart 3 kThree i j : ℤ_[3]) := by
    apply cube_of_mod_27 (a := aThree i j)
    · revert i j; decide +kernel
    · revert i j; decide +kernel
  choose u hu using units
  let x : Mat ℤ_[3] := fun i j => 3 ^ kThree i j * u i j
  refine ⟨x, scaled_cube kThree (by decide +kernel) u hu, ?_⟩
  let π : ℤ_[3] →+* ZMod 27 := PadicInt.toZModPow 3
  have table : ∀ (i j : Fin 3) (w : ZMod 81), w ^ 3 = (unitPart 3 kThree i j : ZMod 81) →
      3 ^ kThree i j * (w.cast : ZMod 27) = residuesThree i j := by decide +kernel
  have red : π.mapMatrix x = residuesThree := by
    ext i j
    change π (3 ^ kThree i j * u i j) = _
    rw [map_mul, map_pow, map_ofNat]
    have h := table i j (PadicInt.toZModPow 4 (u i j)) (by
      simpa using congrArg (PadicInt.toZModPow 4) (hu i j))
    simpa only [PadicInt.cast_toZModPow 3 4 (by decide)] using h
  change π x.det = _
  rw [π.map_det, red, Matrix.det_fin_three]
  decide +kernel

theorem seven_thirteen_roots :
    (∀ i j, ∃ x : ℤ_[7], x ^ 3 = (value i j : ℤ_[7])) ∧
    (∀ i j, ∃ x : ℤ_[13], x ^ 3 = (value i j : ℤ_[13])) := by
  constructor
  · intro i j
    exact cube_of_mod_p (a := aSeven i j) (by revert i j; decide +kernel)
      (by revert i j; decide +kernel)
  · intro i j
    exact cube_of_mod_p (a := aThirteen i j) (by revert i j; decide +kernel)
      (by revert i j; decide +kernel)

private theorem pow_dvd_iff {p : ℕ} [Fact p.Prime] (n : ℕ) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ z ↔ PadicInt.toZModPow n z = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

/-- At the same nine integer values the two local root determinants attain
exactly the exponents 2 and 2 in the universal divisor 36. -/
theorem sharp_local_determinants :
    (∃ x : Mat ℤ_[2], (∀ i j, x i j ^ 3 = (value i j : ℤ_[2])) ∧
      (2 : ℤ_[2]) ^ 2 ∣ x.det ∧ ¬ (2 : ℤ_[2]) ^ 3 ∣ x.det) ∧
    (∃ x : Mat ℤ_[3], (∀ i j, x i j ^ 3 = (value i j : ℤ_[3])) ∧
      (3 : ℤ_[3]) ^ 2 ∣ x.det ∧ ¬ (3 : ℤ_[3]) ^ 3 ∣ x.det) := by
  constructor
  · obtain ⟨x, hx, h⟩ := determinant_two
    refine ⟨x, hx, (pow_dvd_iff 2 _).mpr ?_, fun hd => ?_⟩
    · rw [← PadicInt.cast_toZModPow 2 3 (by decide), h]
      decide +kernel
    · have z := (pow_dvd_iff 3 _).mp hd
      rw [h] at z
      exact (by decide : (4 : ZMod 8) ≠ 0) z
  · obtain ⟨x, hx, h⟩ := determinant_three
    refine ⟨x, hx, (pow_dvd_iff 2 _).mpr ?_, fun hd => ?_⟩
    · rw [← PadicInt.cast_toZModPow 2 3 (by decide), h]
      decide +kernel
    · have z := (pow_dvd_iff 3 _).mp hd
      rw [h] at z
      exact (by decide : (18 : ZMod 27) ≠ 0) z

#print axioms sharp_local_determinants
#print axioms value_grid
#print axioms exact_gap_valuations
#print axioms determinant_two
#print axioms determinant_three
#print axioms seven_thirteen_roots

end OMA.SemiMagicCubes.DeterminantControls
