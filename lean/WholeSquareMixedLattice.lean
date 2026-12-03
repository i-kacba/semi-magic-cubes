import WholeSquareMixedDivisors

/-! The exact fixed divisor of the normalized mixed minor on the nine-congruence lattice. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedLattice

open BigOperators ResearchClaims WholeSquareMixedMinor WholeSquareMixedDivisors

abbrev Vec := Fin 4 → ℤ
abbrev Table := Fin 3 → Fin 3 → ℤ

def Q (v : Vec) : ℤ := v 0 * v 3 - v 1 * v 2

def polar (u v : Vec) : ℤ := Q (u + v) - Q u - Q v

/-- The row and column pairs are both in order 01, 12, 02. -/
def rectangles (v : Vec) : Table :=
  ![![v 0, v 1, v 0 + v 1], ![v 2, v 3, v 2 + v 3],
    ![v 0 + v 2, v 1 + v 3, v 0 + v 1 + v 2 + v 3]]

def Admissible (n : Table) (v : Vec) : Prop := ∀ i j, n i j ∣ rectangles v i j

def combine (b : Fin 4 → Vec) (t : Vec) : Vec := fun j => ∑ i, t i * b i j

/-- Spanning over the integers and membership suffice for the content formula. -/
def Spans (n : Table) (b : Fin 4 → Vec) : Prop :=
  (∀ i, Admissible n (b i)) ∧ ∀ v, Admissible n v → ∃ t, v = combine b t

def pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun ij => ij.1 < ij.2

def content (b : Fin 4 → Vec) : ℤ :=
  gcd (Finset.univ.gcd fun i => Q (b i)) (pairs.gcd fun ij => polar (b ij.1) (b ij.2))

private theorem polar_expansion (u v : Vec) :
    polar u v = u 0 * v 3 + v 0 * u 3 - (u 1 * v 2 + v 1 * u 2) := by
  simp only [polar, Q, Pi.add_apply]
  ring

private theorem combination_expansion (b : Fin 4 → Vec) (t : Vec) :
    Q (combine b t) =
      t 0 ^ 2 * Q (b 0) + t 1 ^ 2 * Q (b 1) + t 2 ^ 2 * Q (b 2) + t 3 ^ 2 * Q (b 3) +
      t 0 * t 1 * polar (b 0) (b 1) + t 0 * t 2 * polar (b 0) (b 2) +
      t 0 * t 3 * polar (b 0) (b 3) + t 1 * t 2 * polar (b 1) (b 2) +
      t 1 * t 3 * polar (b 1) (b 3) + t 2 * t 3 * polar (b 2) (b 3) := by
  simp [polar_expansion, Q, combine, Fin.sum_univ_succ]
  ring

private theorem rectangles_add (u v : Vec) (i j : Fin 3) :
    rectangles (u + v) i j = rectangles u i j + rectangles v i j := by
  fin_cases i <;> fin_cases j <;> simp [rectangles] <;> ring

theorem dvd_content_iff (b : Fin 4 → Vec) (d : ℤ) :
    d ∣ content b ↔ (∀ i, d ∣ Q (b i)) ∧ ∀ i j, i < j → d ∣ polar (b i) (b j) := by
  rw [content, dvd_gcd_iff, Finset.dvd_gcd_iff, Finset.dvd_gcd_iff]
  simp [pairs, Prod.forall]

/-- A divisor is forced by the lattice exactly when it divides the finite gcd. -/
theorem exact_content {n : Table} {b : Fin 4 → Vec} (hb : Spans n b) (d : ℤ) :
    d ∣ content b ↔ ∀ v, Admissible n v → d ∣ Q v := by
  rw [dvd_content_iff]
  constructor
  · rintro ⟨hQ, hP⟩ v hv
    obtain ⟨t, rfl⟩ := hb.2 v hv
    rw [combination_expansion]
    repeat' apply dvd_add
    all_goals
      apply dvd_mul_of_dvd_right
      first | exact hQ _ | exact hP _ _ (by decide)
  · intro h
    have single (i : Fin 4) := h (b i) (hb.1 i)
    refine ⟨single, fun i j _ => ?_⟩
    have sum : Admissible n (b i + b j) := fun r s => by
      rw [rectangles_add]
      exact dvd_add (hb.1 i r s) (hb.1 j r s)
    exact dvd_sub (dvd_sub (h _ sum) (single i)) (single j)

/-- Cancel a scalar from an integral congruence by its gcd with the modulus. -/
theorem divide_modulus {M c a : ℤ} (hc : c ≠ 0) :
    M / gcd M c ∣ a ↔ M ∣ c * a := by
  have hd : gcd M c ≠ 0 := by
    intro h
    have dv : gcd M c ∣ c := gcd_dvd_right M c
    exact hc (zero_dvd_iff.mp (h ▸ dv))
  calc
    _ ↔ (M / gcd M c) * gcd M c ∣ a * gcd M c := (mul_dvd_mul_iff_right hd).symm
    _ ↔ _ := by
      rw [Int.ediv_mul_cancel (gcd_dvd_left M c), mul_comm a]
      exact dvd_gcd_mul_iff_dvd_mul

def normalized (M : Table) : Table := fun i j => M i j / gcd (M i j) 6

theorem normalized_iff (M : Table) (v : Vec) :
    Admissible (normalized M) v ↔ ∀ i j, M i j ∣ 6 * rectangles v i j := by
  simp only [Admissible, normalized, divide_modulus (by decide : (6 : ℤ) ≠ 0)]

/-- Every 2-by-2 minor of the rectangle-sum table has determinant `Q` up to sign. -/
theorem subdet_eq (v : Vec) (i j : Fin 3) :
    subdet (rectangles v) i j = Q v ∨ subdet (rectangles v) i j = -Q v := by
  have eq : subdet (rectangles v) i j =
      (if i = 2 then -1 else 1) * (if j = 2 then -1 else 1) * Q v := by
    fin_cases i <;> fin_cases j <;> simp [subdet, indexPair, rectangles, Q] <;> ring
  rw [eq]
  by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [hi, hj]

private theorem combined_dvd_Q {n : Table} {v : Vec} (hv : Admissible n v) :
    combined n ∣ Q v := by
  apply Finset.lcm_dvd
  intro i _
  apply Finset.lcm_dvd
  intro j _
  have dv : minorDivisor n i j ∣ subdet (rectangles v) i j := by
    unfold minorDivisor subdet
    exact dvd_sub ((Int.gcd_dvd_left _ _).trans (mul_dvd_mul (hv _ _) (hv _ _)))
      ((Int.gcd_dvd_right _ _).trans (mul_dvd_mul (hv _ _) (hv _ _)))
  rcases subdet_eq v i j with eq | eq
  · rwa [eq] at dv
  · simpa [eq] using dv

theorem original_dvd_content {n : Table} {b : Fin 4 → Vec} (hb : Spans n b) :
    combined n ∣ content b :=
  (exact_content hb _).mpr fun _ hv => combined_dvd_Q hv

/-- Translate the local-divisor table's order from 01, 02, 12 to 01, 12, 02. -/
def reorder (i : Fin 3) : Fin 3 := ![0, 2, 1] i

def gridModuli (g : Grid ℤ) : Table := fun i j => localDivisor g (reorder i) (reorder j)

def adjacent (g : Grid ℤ) : Vec := ![m g 0 0, m g 0 1, m g 1 0, m g 1 1]

private theorem adjacent_rectangles (g : Grid ℤ) (i j : Fin 3) :
    rectangles (adjacent g) i j = (rect g (reorder i) (reorder j)).mixed := by
  fin_cases i <;> fin_cases j <;>
    simp [rectangles, adjacent, rect, reorder, indexPair,
      WholeSquareLocalGapContent.box, WholeSquareLocalGapContent.Corners.mixed, m] <;> ring

private theorem scale_rectangles (v : Vec) (i j : Fin 3) :
    rectangles (fun k => 6 * v k) i j = 6 * rectangles v i j := by
  fin_cases i <;> fin_cases j <;> simp [rectangles] <;> ring

theorem original_raw_dvd_content {M : Table} {b : Fin 4 → Vec} (hb : Spans (normalized M) b) :
    combined M ∣ 36 * content b := by
  apply (divide_modulus (by decide : (36 : ℤ) ≠ 0)).mp
  apply (exact_content hb _).mpr
  intro v hv
  let w : Vec := fun k => 6 * v k
  have hw : Admissible M w := fun i j => by
    change M i j ∣ rectangles (fun k => 6 * v k) i j
    rw [scale_rectangles]
    exact (normalized_iff M v).mp hv i j
  have eq : Q w = 36 * Q v := by simp [Q, w]; ring
  apply (divide_modulus (by decide : (36 : ℤ) ≠ 0)).mpr
  rw [← eq]
  exact combined_dvd_Q hw

/-- The full-grid minor is 36 times a value on the normalized congruence lattice. -/
theorem grid_value {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ v, Admissible (normalized (gridModuli g)) v ∧ minor g = 36 * Q v := by
  have six (i j : Fin 2) : (6 : ℤ) ∣ m g i j :=
    six_dvd_mixed_difference _ _ _ _ (by
      linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  have hv (k : Fin 4) : (6 : ℤ) ∣ adjacent g k := by
    fin_cases k
    exacts [six 0 0, six 0 1, six 1 0, six 1 1]
  let v : Vec := fun k => adjacent g k / 6
  have eq : adjacent g = fun k => 6 * v k := by
    funext k
    exact (Int.mul_ediv_cancel' (hv k)).symm
  refine ⟨v, (normalized_iff _ _).mpr fun i j => ?_, ?_⟩
  · rw [← scale_rectangles, ← eq, adjacent_rectangles]
    exact local_dvd hg _ _
  · have q : minor g = Q (adjacent g) := rfl
    rw [q, eq, Q, Q]
    ring

theorem grid_content_bound {g : Grid ℤ} (hg : SortedRootGrid g) {b : Fin 4 → Vec}
    (hb : Spans (normalized (gridModuli g)) b) :
    (36 * content b) ∣ minor g ∧
    243 * (g 0 0)^16 * (36 * content b) < 5 * SixGaps.gapProduct g := by
  obtain ⟨v, hv, hq⟩ := grid_value hg
  have dv : (36 * content b) ∣ minor g := hq ▸
    mul_dvd_mul_left 36 ((exact_content hb _).mp dvd_rfl v hv)
  exact ⟨dv, (mul_le_mul_of_nonneg_left (Int.le_of_dvd (minor_pos_int hg) dv)
    (by positivity)).trans_lt (magnitude_int hg).1⟩

def control : Table := ![![4, 1, 1], ![4, 2, 1], ![1, 1, 4]]

def controlBasis : Fin 4 → Vec :=
  ![![4, 0, 0, 0], ![0, 4, 0, 0], ![0, 0, 4, 0], ![0, -2, 0, 2]]

theorem control_spans : Spans control controlBasis := by
  constructor
  · intro i r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> decide +kernel
  · intro v hv
    obtain ⟨a, ha⟩ : (4 : ℤ) ∣ v 0 := hv 0 0
    obtain ⟨c, hc⟩ : (4 : ℤ) ∣ v 2 := hv 1 0
    obtain ⟨d, hd⟩ : (2 : ℤ) ∣ v 3 := hv 1 1
    obtain ⟨s, hs⟩ : (4 : ℤ) ∣ v 0 + v 1 + v 2 + v 3 := hv 2 2
    refine ⟨![a, s - a - c, c, d], ?_⟩
    funext j
    fin_cases j <;> simp [combine, Fin.sum_univ_succ, controlBasis] <;> omega

theorem control_exact : combined control = 4 ∧ content controlBasis = 8 ∧
    (∀ v, Admissible control v → (8 : ℤ) ∣ Q v) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  apply (exact_content control_spans _).mp
  decide +kernel

theorem control_positive : Admissible control (![8, 2, 4, 2] : Vec) ∧
    (∀ i : Fin 4, 0 < (![8, 2, 4, 2] : Vec) i) ∧ Q ![8, 2, 4, 2] = 8 := by
  refine ⟨?_, by decide +kernel⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms exact_content
#print axioms normalized_iff
#print axioms original_dvd_content
#print axioms original_raw_dvd_content
#print axioms grid_value
#print axioms grid_content_bound
#print axioms control_spans
#print axioms control_exact
#print axioms control_positive

end OMA.SemiMagicCubes.WholeSquareMixedLattice
