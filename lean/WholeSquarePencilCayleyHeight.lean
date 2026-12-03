import WholeSquareHeronPencilCoupling

/-! Local depth and height arithmetic for the six physical Cayley coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquarePencilCayleyHeight

theorem clear_cayley {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (w : ι → K) (c : K) (i : ι) (nz : w i - c ≠ 0) :
    (w i + c) * (∏ j ∈ Finset.univ.erase i, (w j - c)) =
      ((w i + c) / (w i - c)) * ∏ j, (w j - c) := by
  have hp : (w i - c) * (∏ j ∈ Finset.univ.erase i, (w j - c)) =
      ∏ j, (w j - c) :=
    Finset.mul_prod_erase Finset.univ (fun j => w j - c) (Finset.mem_univ i)
  rw [← hp, ← mul_assoc, div_mul_cancel₀ _ nz]

theorem residual_depth (a b k s d ell : ℤ)
    (total : a + b = s + 3 * ell)
    (bound : min a b ≤ k) (branch : a ≠ b → min a b = k) (disc : d = 2 * k) :
    max (a - b) (b - a) = max (s + 3 * ell - d) 0 := by
  by_cases same : a = b
  · omega
  · have hb := branch same
    omega

theorem common_double_root {K : Type*} [Field K]
    (p q : Polynomial K) (t S E₂ E₃ : K)
    (factor : q * (Polynomial.X - Polynomial.C t)^2 -
        p * (Polynomial.X - Polynomial.C t)^2 =
      Polynomial.C S * Polynomial.X^2 - Polynomial.C E₂ * Polynomial.X + Polynomial.C E₃) :
    E₂^2-4*S*E₃ = 0 := by
  have hv := congrArg (Polynomial.eval t) factor
  have hd := congrArg (fun f : Polynomial K => f.derivative.eval t) factor
  simp [Polynomial.derivative_sub, Polynomial.derivative_mul, pow_two] at hv hd
  linear_combination -(2*S*t-E₂)*hd + 4*S*hv

theorem centered_split (pos neg high low mean : ℚ)
    (hmin : low = -3*neg) (hmax : high = 3*pos) (hmean : mean = pos-neg) :
    mean-low = pos+2*neg ∧ (high-low)/2 = 3*(pos+neg)/2 := by
  constructor <;> rw [hmin]
  · rw [hmean]
    ring
  · rw [hmax]
    ring

theorem bad_reduction_discriminant (m : ℤ) :
    (3*m^2+21*m)^2-4*(5*m+9)*(18*m^2) = m^2*(9*m^2-234*m-207) := by
  ring

theorem bad_reduction_unit (m : ℤ) (hm : m % 5 = 0) :
    (9*m^2-234*m-207) % 5 = 3 ∧ (5*m+9) % 5 = 4 := by
  constructor <;> simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hm]

theorem cutoff_content (W G₀ G₁ Z : ℝ)
    (factor : W = G₀ * G₁) (mass : Z < W) (unit : 0 < G₀) :
    Z / G₀ < G₁ := by
  rw [div_lt_iff₀ unit, mul_comm, ← factor]
  exact mass

#print axioms clear_cayley
#print axioms residual_depth
#print axioms common_double_root
#print axioms centered_split
#print axioms bad_reduction_discriminant
#print axioms bad_reduction_unit
#print axioms cutoff_content

end OMA.SemiMagicCubes.WholeSquarePencilCayleyHeight
