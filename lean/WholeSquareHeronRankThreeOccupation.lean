import WholeSquareHeronRankThreeDegree

/-! Exact specialization arithmetic for occupied low-genus root quotients. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankThreeOccupation

/-- Polarization transfers three uniform height errors to an error
of at most three halves times the original bound. -/
theorem gram_entry_error {s t st u v uv h e : ℚ}
    (hs : |s-h*u|≤e) (ht : |t-h*v|≤e) (hst : |st-h*uv|≤e) :
    |(st-s-t)/2 - h*(uv-u-v)/2|≤3*e/2 := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  obtain ⟨hst₁, hst₂⟩ := abs_le.mp hst
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At a mixed inversion contact a finite abscissa cubes to -16.
The fixed cube part of the Heron value gives this residue-field root. -/
theorem inversion_residue_cube {F : Type*} [Field F] [CharZero F]
    {a u p x : F} (a₀ : a≠0) (p₀ : p≠0)
    (normalized : x^3*(a*u^3)=64*p^3) (two_torsion : x^3= -16) :
    (u/p)^3= -4/a := by
  rw [two_torsion] at normalized
  have eq : a*u^3= -4*p^3 := by linear_combination (-1/16:F)*normalized
  rw [div_pow]
  exact (div_eq_div_iff (pow_ne_zero _ p₀) a₀).2 (by simpa [mul_comm] using eq)

/-- At a mixed order-three contact a finite flex ordinate squares to
16. The fixed square part of the Heron value is square in the residue. -/
theorem flex_residue_square {F : Type*} [Field F] [CharZero F] {a u t y : F}
    (u₀ : u≠0) (normalized : y^2*(a*u^2)=16*t^2) (flex : y^2=16) :
    (t/u)^2=a := by
  rw [flex] at normalized
  have eq : t^2=a*u^2 := by linear_combination (-1/16:F)*normalized
  rw [div_pow]
  exact (div_eq_iff (pow_ne_zero _ u₀)).mpr eq

/-- Adjacent representatives in one residue class modulo p cannot
both equal the same Hensel lift modulo p squared. -/
theorem adjacent_lifts_distinct {p a lift : ℤ} (hp : 1<p) :
    ¬ (p^2 ∣ a-lift) ∨ ¬ (p^2 ∣ a+p-lift) := by
  by_contra! both
  have hd := dvd_sub both.2 both.1
  rw [show a+p-lift-(a-lift)=p by ring] at hd
  have le : p^2≤p := Int.le_of_dvd (by omega) hd
  nlinarith [mul_pos (sub_pos.mpr hp) (show 0<p by omega)]

/-- Scaling a projective root representative changes the Heron
valuation by a multiple of twelve, which preserves the twist digit. -/
theorem primitive_twist_digit (k scaling : ℤ) : (k+12*scaling)%6=k%6 := by omega

/-- The order menus and absolute root degree give one uniform
specialization exponent for all three geometric stabilizer orders. -/
theorem uniform_prime_digit_window {h degree digit : ℕ}
    (order : h=2 ∨ h=3 ∨ h=6) (digitPos : 0<digit)
    (two : h=2 → degree≤8466 ∧ 3≤digit)
    (three : h=3 → degree≤13852 ∧ 2≤digit)
    (six : h=6 → degree≤10004) : degree≤10004*digit ∧ degree+1≤10005*digit := by
  rcases order with hh | hh | hh
  · have t := two hh
    omega
  · have t := three hh
    omega
  · have t := six hh
    omega

/-- After absorbing the constant in the projective height estimate
into a sufficiently large prime, the fixed exponent is valid in
integer form. -/
theorem specialize_prime_power {p c z degree digit key cutoff : ℕ} (hp : 0<p)
    (constant : c≤p) (height : z≤c*p^degree)
    (window : degree+1≤cutoff*digit) (twist : p^digit≤key) : z≤key^cutoff := by
  calc
    z ≤ c*p^degree := height
    _ ≤ p*p^degree := Nat.mul_le_mul_right _ constant
    _ = p^(degree+1) := by rw [pow_succ']
    _ ≤ p^(cutoff*digit) := Nat.pow_le_pow_right hp window
    _ = (p^digit)^cutoff := by rw [Nat.mul_comm cutoff digit, pow_mul]
    _ ≤ key^cutoff := Nat.pow_le_pow_left twist _

#print axioms gram_entry_error
#print axioms inversion_residue_cube
#print axioms flex_residue_square
#print axioms adjacent_lifts_distinct
#print axioms primitive_twist_digit
#print axioms uniform_prime_digit_window
#print axioms specialize_prime_power
end OMA.SemiMagicCubes.WholeSquareHeronRankThreeOccupation
