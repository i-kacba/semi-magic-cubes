import WitnessCornerSurface
import WitnessTwistedCubic

/-! Complete exclusion for reduced positive `r` of height at most 5 and nonzero reduced signed
`x` of height at most 32 on the nonsingular nodal-conic lifts. The ordinate `y` is unrestricted. -/

namespace OMA.WitnessCornerSurface

open WitnessTwistedCubic (certified certified_spec)

def signs : List Bool := [false, true]
def withSign (x : ℚ) (neg : Bool) : ℚ := if neg then -x else x

def eight (r x y : ℚ) (row col : Bool) : List ℚ :=
  [a r x, c x y, first r x (-y) col / scale r x, c x (-y), b r x,
    second r x (-y) col / scale r x, first r x y row / scale r x, second r x y row / scale r x]

def rejected (r x y : ℚ) (row col : Bool) : Bool :=
  let cells := eight r x y row col
  let C := corner r x y row col
  !(cells.all fun t => decide (0 < t)) || decide (¬ cells.Nodup) ||
    certified C.num || certified C.den

theorem rejected_sound {r x y : ℚ} {row col : Bool} (hr : rejected r x y row col = true)
    (hp : ∀ t ∈ eight r x y row col, 0 < t) (hd : (eight r x y row col).Nodup) :
    ¬ ∃ z : ℚ, corner r x y row col = z ^ 3 := by
  rintro ⟨z, hz⟩
  have hP : (eight r x y row col).all (fun t => decide (0 < t)) = true :=
    List.all_eq_true.mpr fun t ht => decide_eq_true (hp t ht)
  have h : certified (corner r x y row col).num = true ∨
      certified (corner r x y row col).den = true := by
    simpa [rejected, hP, hd] using hr
  rcases h with h | h
  · apply certified_spec h
    refine ⟨z.num, ?_⟩
    rw [hz, Rat.num_pow, Int.cast_pow]
  · apply certified_spec h
    refine ⟨z.den, ?_⟩
    rw [hz, Rat.den_pow]
    push_cast
    rfl

def disc (e f u v : ℕ) : ℤ :=
  let d : ℤ := (e : ℤ) ^ 2 - (f : ℤ) ^ 2
  9 * (e : ℤ) ^ 2 * (f : ℤ) ^ 4 * (v : ℤ) ^ 4 +
    9 * d * (e : ℤ) ^ 2 * (f : ℤ) ^ 2 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 3 * d ^ 3 * (u : ℤ) ^ 4

def ordinateScale (f v : ℕ) : ℚ := 3 * (f : ℚ) ^ 3 * (v : ℚ) ^ 2

theorem lift_discriminant (e f u v : ℕ) (s : Bool) (hf : f ≠ 0) (hv : v ≠ 0) :
    (disc e f u v : ℚ) = ordinateScale f v ^ 2 *
      liftValue ((e : ℚ) / f) (withSign ((u : ℚ) / v) s) := by
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  cases s <;>
    simp only [disc, ordinateScale, liftValue, liftA, liftB, k, withSign,
      Bool.false_eq_true, if_true, if_false] <;> push_cast <;> field_simp <;> ring

def squareTest (w : ℤ) : Bool := decide (0 ≤ w) && (w.toNat.sqrt ^ 2 == w.toNat)

theorem square_test_of_rat {w : ℤ} {z : ℚ} (h : (w : ℚ) = z ^ 2) :
    squareTest w = true ∧ (w.toNat.sqrt : ℚ) ^ 2 = (w : ℚ) := by
  have hd : z.den ^ 2 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have hd1 : z.den = 1 := (Nat.pow_eq_one.mp hd).resolve_right (by decide)
  have hz : (z.num : ℚ) = z := Rat.coe_int_num_of_den_eq_one hd1
  have hw : w = z.num ^ 2 := by rw [← hz] at h; exact_mod_cast h
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have habs : (z.num.natAbs : ℤ) ^ 2 = z.num ^ 2 := by
    rw [← Int.natCast_pow, ← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg _)]
  have hwN : w.toNat = z.num.natAbs ^ 2 := by
    apply Int.ofNat.inj
    change (w.toNat : ℤ) = ((z.num.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hw0, Int.natCast_pow, habs, hw]
  have hs : w.toNat.sqrt ^ 2 = w.toNat := by rw [hwN, Nat.sqrt_eq']
  refine ⟨by simp [squareTest, hw0, hs], ?_⟩
  rw [← Nat.cast_pow, hs, ← Int.cast_natCast, Int.toNat_of_nonneg hw0]

def yCandidate (e f u v : ℕ) : ℚ := ((disc e f u v).toNat.sqrt : ℚ) / ordinateScale f v

theorem lift_ordinate {e f u v : ℕ} (hf : f ≠ 0) (hv : v ≠ 0) {s : Bool} {y : ℚ}
    (hy : y ^ 2 = liftValue ((e : ℚ) / f) (withSign ((u : ℚ) / v) s)) :
    squareTest (disc e f u v) = true ∧
      ∃ sy ∈ signs, y = withSign (yCandidate e f u v) sy := by
  have S : ordinateScale f v ≠ 0 := by
    have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf
    have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
    unfold ordinateScale
    positivity
  obtain ⟨ht, hs⟩ := square_test_of_rat
    (show (disc e f u v : ℚ) = (ordinateScale f v * y) ^ 2 by rw [mul_pow, hy]; exact lift_discriminant e f u v s hf hv)
  have he : (yCandidate e f u v) ^ 2 = y ^ 2 := by
    unfold yCandidate
    rw [div_pow, hs, lift_discriminant e f u v s hf hv, ← hy]
    field_simp
  refine ⟨ht, ?_⟩
  have hfac : (y - yCandidate e f u v) * (y + yCandidate e f u v) = 0 := by
    linear_combination -he
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨false, by simp [signs], by simp [withSign, sub_eq_zero.mp h]⟩
  · exact ⟨true, by simp [signs], by simp [withSign, eq_neg_of_add_eq_zero_left h]⟩

def checkLift (e f u v : ℕ) : Bool :=
  if Nat.Coprime u v ∧ squareTest (disc e f u v) = true then
    signs.all fun sx => signs.all fun sy => signs.all fun row => signs.all fun col =>
      rejected ((e : ℚ) / f) (withSign ((u : ℚ) / v) sx) (withSign (yCandidate e f u v) sy) row col
  else true

def checkRatio (e f : ℕ) : Bool :=
  if Nat.Coprime e f ∧ e ≠ f ∧ e ≠ 2 * f then
    (List.range 32).all fun u => (List.range 32).all fun v => checkLift e f (u+1) (v+1)
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkRatios : ∀ e f : Fin 5, checkRatio (e.val+1) (f.val+1) = true := by
  decide +kernel

theorem box_exclusion {e f u v : ℕ} (he : 0 < e) (hf : 0 < f) (hu : 0 < u) (hv : 0 < v)
    (he5 : e ≤ 5) (hf5 : f ≤ 5) (hu32 : u ≤ 32) (hv32 : v ≤ 32)
    (hredR : Nat.Coprime e f) (hredX : Nat.Coprime u v) (hr1 : e ≠ f) (hr2 : e ≠ 2 * f)
    (sx row col : Bool) (y : ℚ)
    (hy : y ^ 2 = liftValue ((e : ℚ) / f) (withSign ((u : ℚ) / v) sx))
    (hpos : ∀ t ∈ eight ((e : ℚ) / f) (withSign ((u : ℚ) / v) sx) y row col, 0 < t)
    (hdis : (eight ((e : ℚ) / f) (withSign ((u : ℚ) / v) sx) y row col).Nodup) :
    ¬ ∃ z : ℚ, corner ((e : ℚ) / f) (withSign ((u : ℚ) / v) sx) y row col = z ^ 3 := by
  have hR : checkRatio e f = true := by
    simpa only [Fin.val_mk, show e - 1 + 1 = e by omega, show f - 1 + 1 = f by omega] using
      checkRatios ⟨e-1, by omega⟩ ⟨f-1, by omega⟩
  rw [checkRatio, if_pos ⟨hredR, hr1, hr2⟩] at hR
  have hU := List.all_eq_true.mp hR (u-1) (List.mem_range.mpr (by omega))
  have hV := List.all_eq_true.mp hU (v-1) (List.mem_range.mpr (by omega))
  simp only [show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega] at hV
  obtain ⟨hS, sy, hsy, rfl⟩ := lift_ordinate hf.ne' hv.ne' hy
  rw [checkLift, if_pos ⟨hredX, hS⟩] at hV
  have hb (s : Bool) : s ∈ signs := by cases s <;> simp [signs]
  have h0 := List.all_eq_true.mp hV sx (hb sx)
  have h1 := List.all_eq_true.mp h0 sy hsy
  have h2 := List.all_eq_true.mp h1 row (hb row)
  exact rejected_sound (List.all_eq_true.mp h2 col (hb col)) hpos hdis

end OMA.WitnessCornerSurface

#print axioms OMA.WitnessCornerSurface.rejected_sound
#print axioms OMA.WitnessCornerSurface.lift_discriminant
#print axioms OMA.WitnessCornerSurface.square_test_of_rat
#print axioms OMA.WitnessCornerSurface.lift_ordinate
#print axioms OMA.WitnessCornerSurface.checkRatios
#print axioms OMA.WitnessCornerSurface.box_exclusion
