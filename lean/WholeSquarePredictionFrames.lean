import WholeSquareNarrowRectangleJets
import WholeSquareFaceNormChartMinimum

/-! The nine determinant predictions use one mixed minor and nine complementary coefficients. -/
namespace OMA.SemiMagicCubes.WholeSquarePredictionFrames

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedDivisors
  WholeSquareLocalGapContent WholeSquareNarrowRectangleJets
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

/-- The two retained indices come first and the omitted index comes last. -/
def axis (i : Fin 3) : Fin 3 → Fin 3 :=
  ![(indexPair i).1, (indexPair i).2, (![2,1,0] : Fin 3 → Fin 3) i]

def frame (g : Grid ℤ) (i j : Fin 3) : Grid ℤ := fun k l => g (axis i k) (axis j l)

def coeff (g : Grid ℤ) (i j : Fin 3) : ℤ := (rect g i j).mixed

def cross (f : Grid ℤ) : ℤ := corner f 2 1 * corner f 1 2

def numerator (f : Grid ℤ) : ℤ :=
  corner f 1 1 * (f 2 0 + f 0 2 - f 0 0) - cross f

def den (g : Grid ℤ) (i j : Fin 3) : ℕ :=
  (coeff g i j).natAbs / Int.gcd (coeff g i j) (minor g)

private def sign (i : Fin 3) : ℤ := ![1,-1,1] i

theorem frame_coeff (g : Grid ℤ) (i j : Fin 3) : corner (frame g i j) 1 1 = coeff g i j := by
  simp [corner, frame, axis, coeff, rect, box, Corners.mixed, add_comm]

theorem frame_minor (g : Grid ℤ) (i j : Fin 3) :
    coeff g i j * corner (frame g i j) 2 2 - cross (frame g i j) = sign i * sign j * minor g := by
  fin_cases i <;> fin_cases j <;>
    simp [corner, frame, axis, coeff, rect, box, Corners.mixed, indexPair, cross, sign, minor, m] <;> ring

private theorem sign_unit (i : Fin 3) : sign i * sign i = 1 := by
  fin_cases i <;> decide

theorem frame_gcd (g : Grid ℤ) (i j : Fin 3) :
    Int.gcd (coeff g i j) (cross (frame g i j)) = Int.gcd (coeff g i j) (minor g) := by
  let T := coeff g i j
  let N := cross (frame g i j)
  let d := corner (frame g i j) 2 2
  let s := sign i * sign j
  have e : T*d-N=s*minor g := frame_minor g i j
  have ss : s*s=1 := by dsimp [s]; rw [mul_mul_mul_comm, sign_unit, sign_unit, one_mul]
  have mk : minor g=s*(T*d-N) := by rw [e, ← mul_assoc, ss, one_mul]
  have mn : N=T*d-s*minor g := by linarith only [e]
  change Int.gcd T N=Int.gcd T (minor g)
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd (Int.gcd_dvd_left T N)
    rw [mk]
    exact (dvd_sub ((Int.gcd_dvd_left T N).mul_right d) (Int.gcd_dvd_right T N)).mul_left s
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd (Int.gcd_dvd_left T (minor g))
    nth_rw 1 [mn]
    exact dvd_sub ((Int.gcd_dvd_left T (minor g)).mul_right d)
      ((Int.gcd_dvd_right T (minor g)).mul_left s)

theorem frame_den (g : Grid ℤ) (i j : Fin 3) (hn : coeff g i j ≠ 0) :
    (((-cross (frame g i j) : ℤ) : ℚ) / coeff g i j).den = den g i j := by
  rw [← Rat.divInt_eq_div, Rat.den_divInt]
  simp only [hn, if_false, den]
  rw [show Int.gcd (coeff g i j) (-cross (frame g i j)) =
      Int.gcd (coeff g i j) (cross (frame g i j)) by simp [Int.gcd], frame_gcd]

private theorem coeff_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < coeff g i j := by
  have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
  exact lt_of_lt_of_le (by decide) (SpreadHeight.rectangle_mixed_at_least_six hg (ord i) (ord j))

/-- This is the square of the first determinantal divisor of the mixed table. -/
theorem content_sq_dvd (g : Grid ℤ) :
    let c := Finset.univ.gcd (fun p : Cell => (coeff g p.1 p.2).natAbs)
    c^2 ∣ (minor g).natAbs := by
  let c := Finset.univ.gcd (fun p : Cell => (coeff g p.1 p.2).natAbs)
  have cd (i j : Fin 3) : (c : ℤ) ∣ coeff g i j :=
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (b := (i,j)) (Finset.mem_univ _))
  have e := all_minors_eq g 1 1
  change coeff g 0 0*coeff g 2 2-coeff g 0 2*coeff g 2 0=minor g at e
  apply Int.ofNat_dvd_left.mp
  rw [Int.natCast_pow, pow_two, ←e]
  exact dvd_sub (mul_dvd_mul (cd 0 0) (cd 2 2)) (mul_dvd_mul (cd 0 2) (cd 2 0))

theorem denominator_gcd (g : Grid ℤ) (pos : ∀ i j, 0 < coeff g i j) :
    Finset.univ.gcd (fun p : Cell => den g p.1 p.2) = 1 := by
  let a := fun p : Cell => (coeff g p.1 p.2).natAbs
  let c := Finset.univ.gcd a
  have cp : 0 < c := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := a) (Finset.mem_univ (0,0)))
    (Int.natAbs_pos.mpr (pos 0 0).ne')
  change Finset.univ.gcd (fun p => WholeSquareFaceNormChartMinimum.reduce (a p) (minor g).natAbs)=1
  rw [WholeSquareFaceNormChartMinimum.gcd_reduce a (fun p => Int.natAbs_pos.mpr (pos p.1 p.2).ne')]
  have h : c ∣ (minor g).natAbs := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (content_sq_dvd g)
  change c / c.gcd (minor g).natAbs=1
  rw [Nat.gcd_eq_left h, Nat.div_self cp]

theorem full_denominator_gcd {g : Grid ℤ} (hg : SortedRootGrid g) :
    Finset.univ.gcd (fun p : Cell => den g p.1 p.2) = 1 :=
  denominator_gcd g (coeff_pos hg)

def insert (f : Grid ℤ) (z : ℤ) : Grid ℤ :=
  ![![f 0 0,f 0 1,f 0 2],![f 1 0,f 1 1,f 1 2],![f 2 0,f 2 1,z]]

def target (f : Grid ℤ) : ℤ := f 2 0^3 + f 0 2^3 - f 0 0^3

/-- The weighted determinant changes by an exact multiple of the complementary
coefficient when the missing root moves. The other eight roots determine the intercept. -/
theorem determinant_insert (f : Grid ℤ) (z : ℤ) :
    minor (insert f z) = numerator f - corner f 1 1 * z := by
  simp [minor, m, insert, numerator, corner, cross]
  ring

/-- Three anchored cubic equations use the eight retained entries. -/
def retained (f : Grid ℤ) : Prop :=
  f 1 1^3 + f 0 0^3 = f 1 0^3 + f 0 1^3 ∧
  f 1 2^3 + f 0 0^3 = f 1 0^3 + f 0 2^3 ∧
  f 2 1^3 + f 0 0^3 = f 2 0^3 + f 0 1^3

theorem one_equation {f : Grid ℤ} (h : retained f) (z : ℤ) :
    SixGaps.AdditiveCubes (insert f z) ↔ z^3=target f := by
  rcases h with ⟨h₁,h₂,h₃⟩
  constructor
  · intro h
    have e := h 2 2
    simp [insert] at e
    unfold target
    linarith only [e]
  · intro e i j
    unfold target at e
    fin_cases i <;> fin_cases j <;> norm_num [insert] <;> linarith only [h₁,h₂,h₃,e]

/-- The determinant of the cubed mixed table already vanishes with only
the three retained equations. Its vanishing does not test the missing cube. -/
theorem cubed_minor_loses_hole {f : Grid ℤ} (h : retained f) (z : ℤ) :
    minor (fun i j => (insert f z i j)^3) = 0 := by
  let u : Grid ℤ := fun i j => (insert f z i j)^3
  have e₁ : corner u 1 1=0 := by
    change f 1 0^3 + f 0 1^3 - f 0 0^3 - f 1 1^3 = 0
    linarith only [h.1]
  have e₂ : corner u 1 2=0 := by
    change f 1 0^3 + f 0 2^3 - f 0 0^3 - f 1 2^3 = 0
    linarith only [h.2.1]
  have e₃ : corner u 2 1=0 := by
    change f 2 0^3 + f 0 1^3 - f 0 0^3 - f 2 1^3 = 0
    linarith only [h.2.2]
  change minor u=0
  rw [← corner_minor,e₁,e₂,e₃]
  ring

/-- The cubic and the residue in weighted determinant units are together
equivalent to integral completion of the eight marks. -/
theorem weighted_completion {f : Grid ℤ} (h : retained f) (hn : corner f 1 1 ≠ 0) :
    (∃ z, SixGaps.AdditiveCubes (insert f z)) ↔
      ∃ k : ℤ, corner f 1 1 ∣ numerator f-k ∧
        (numerator f-k)^3=(corner f 1 1)^3*target f := by
  let T := corner f 1 1
  let P := numerator f
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨P-T*z, ⟨z,by ring⟩,?_⟩
    rw [show P-(P-T*z)=T*z by ring, mul_pow, (one_equation h z).mp hz]
  · rintro ⟨k, ⟨z,hz⟩, eq⟩
    refine ⟨z,(one_equation h z).mpr ?_⟩
    rw [hz,mul_pow] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ hn) eq

#print axioms frame_coeff
#print axioms frame_minor
#print axioms frame_gcd
#print axioms frame_den
#print axioms content_sq_dvd
#print axioms denominator_gcd
#print axioms full_denominator_gcd
#print axioms determinant_insert
#print axioms one_equation
#print axioms cubed_minor_loses_hole
#print axioms weighted_completion

end OMA.SemiMagicCubes.WholeSquarePredictionFrames
