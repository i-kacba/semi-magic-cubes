import WholeSquarePrimitiveFiniteness
import WholeSquareFarArmSteps

/-! The quantitative rational-field instance of Bérczes–Evertse–Győry,
Theorem 2.2, applied to three equal cube differences. -/
namespace OMA.SemiMagicCubes.WholeSquareParallelExplicit

open Polynomial ResearchClaims WholeSquareFarArmSteps WholeSquarePrimitiveFiniteness

/-- Equation (2.6) for degree three over the rationals with only the real
place in S. M bounds the joint coefficient height before taking logarithms. -/
def BEGCubic : Prop :=
  ∀ (f : ℤ[X]) (b x y : ℤ) (M : ℕ),
    0 < x → 1 ≤ M → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    b ≠ 0 → |b| ≤ (M : ℤ) → (∀ n, |f.coeff n| ≤ (M : ℤ)) →
    f.eval x = b*y^2 →
    Real.log (x : ℝ) ≤ (12 : ℝ)^17172*(M : ℝ)^4050

theorem rational_field_parameters : Module.finrank ℚ ℚ = 1 ∧ NumberField.discr ℚ = 1 :=
  ⟨Module.finrank_self _, Rat.numberField_discr⟩

noncomputable def stepPolynomial (a b c : ℤ) : ℤ[X] :=
  (X-C (a^3))*(X-C (b^3))*(X-C (c^3))

theorem stepPolynomial_degree (a b c : ℤ) : (stepPolynomial a b c).natDegree = 3 := by
  unfold stepPolynomial
  rw [((monic_X_sub_C _).mul (monic_X_sub_C _)).natDegree_mul (monic_X_sub_C _),
    (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
  rw [natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]

theorem stepPolynomial_separable {a b c : ℤ} (ab : a < b) (bc : b < c) :
    ((stepPolynomial a b c).map (Int.castRingHom ℚ)).Separable := by
  have coprime {u v : ℤ} (uv : u < v) :
      IsCoprime (X-C ((u^3 : ℤ) : ℚ)) (X-C ((v^3 : ℤ) : ℚ)) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    have lt := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) uv
    exact (sub_ne_zero.mpr (by exact_mod_cast lt.ne)).isUnit
  simp only [stepPolynomial, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom]
  exact (separable_X_sub_C.mul separable_X_sub_C (coprime ab)).mul separable_X_sub_C
    ((coprime (ab.trans bc)).mul_left (coprime bc))

private theorem expanded (a b c : ℤ) :
    stepPolynomial a b c = X^3+C (-(a^3+b^3+c^3))*X^2+
      C (a^3*b^3+a^3*c^3+b^3*c^3)*X^1+C (-(a^3*b^3*c^3))*X^0 := by
  simp only [stepPolynomial, map_neg, map_add, map_mul, pow_zero, pow_one]
  ring

/-- All four coefficients and the multiplier of the square are at most T^9. -/
theorem stepPolynomial_height {a b c t : ℤ} (ap : 0 < a) (ab : a < b) (bc : b < c)
    (ct : c ≤ t) :
    (∀ n, |(stepPolynomial a b c).coeff n| ≤ t^9) ∧
      0 < 27*a*b*c ∧ |27*a*b*c| ≤ t^9 := by
  have bp := ap.trans ab
  have cp := bp.trans bc
  have t3 : 3 ≤ t := by omega
  have t1 : 1 ≤ t := by omega
  have cube3 : 3 ≤ t^3 := by
    exact t3.trans (by simpa using pow_le_pow_right₀ t1 (show 1 ≤ 3 by decide))
  have p36 : t^3 ≤ t^6 := pow_le_pow_right₀ t1 (by decide)
  have size6 : 3*t^6 ≤ t^9 := calc
    _ ≤ t^3*t^6 := mul_le_mul_of_nonneg_right cube3 (by positivity)
    _ = _ := by ring
  have ac := pow_le_pow_left₀ ap.le (ab.le.trans (bc.le.trans ct)) 3
  have bc' := pow_le_pow_left₀ bp.le (bc.le.trans ct) 3
  have cc := pow_le_pow_left₀ cp.le ct 3
  have sum : a^3+b^3+c^3 ≤ 3*t^3 := by linarith
  have mul_bound {u v : ℤ} (up : 0 ≤ u) (vp : 0 ≤ v) (hu : u ≤ t^3) (hv : v ≤ t^3) :
      u*v ≤ t^6 := calc
    _ ≤ t^3*t^3 := mul_le_mul hu hv vp (by positivity)
    _ = _ := by ring
  have pairs : a^3*b^3+a^3*c^3+b^3*c^3 ≤ 3*t^6 := by
    linarith only [mul_bound (by positivity) (by positivity) ac bc',
      mul_bound (by positivity) (by positivity) ac cc, mul_bound (by positivity) (by positivity) bc' cc]
  have prod : a^3*b^3*c^3 ≤ t^9 := calc
    _ ≤ t^6*t^3 := mul_le_mul (mul_bound (by positivity) (by positivity) ac bc') cc
      (by positivity) (by positivity)
    _ = _ := by ring
  have mulpos : 0 < 27*a*b*c := by positivity
  have mulcap : |27*a*b*c| ≤ t^9 := by
    rw [abs_of_pos mulpos]
    have k : 27 ≤ t^6 := (show (27 : ℤ) ≤ 3^6 by decide).trans
      (pow_le_pow_left₀ (by decide) t3 6)
    calc
      _ ≤ 27*t*t*t := by gcongr <;> omega
      _ = 27*t^3 := by ring
      _ ≤ t^6*t^3 := mul_le_mul_of_nonneg_right k (by positivity)
      _ = _ := by ring
  refine ⟨?_,mulpos,mulcap⟩
  intro n
  by_cases hn : n ≤ 3
  · interval_cases n <;>
      norm_num only [expanded, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, ite_true, ite_false, zero_add, add_zero]
    · simpa only [abs_neg, abs_of_nonneg (show 0 ≤ a^3*b^3*c^3 by positivity)] using prod
    · simpa only [abs_of_nonneg (show 0 ≤ a^3*b^3+a^3*c^3+b^3*c^3 by positivity)]
        using pairs.trans size6
    · have h := sum.trans ((mul_le_mul_of_nonneg_left p36 (by decide : (0 : ℤ) ≤ 3)).trans size6)
      simpa only [abs_neg, abs_of_nonneg (show 0 ≤ a^3+b^3+c^3 by positivity)] using h
    · simpa only [abs_one] using (one_le_pow₀ t1 : 1 ≤ t^9)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [stepPolynomial_degree]; omega), abs_zero]
    positivity

theorem stepPolynomial_point {a b c x y z H : ℤ}
    (ea : (x+a)^3-x^3 = H) (eb : (y+b)^3-y^3 = H) (ec : (z+c)^3-z^3 = H) :
    (stepPolynomial a b c).eval (4*H) = (27*a*b*c)*((2*x+a)*(2*y+b)*(2*z+c))^2 := by
  have ea' : 4*H-a^3=3*a*(2*x+a)^2 := by linear_combination -4*ea
  have eb' : 4*H-b^3=3*b*(2*y+b)^2 := by linear_combination -4*eb
  have ec' : 4*H-c^3=3*c*(2*z+c)^2 := by linear_combination -4*ec
  simp only [stepPolynomial, eval_mul, eval_sub, eval_X, eval_C, ea', eb', ec']
  ring

def parallelExponent (T : ℕ) : ℕ := 12^17172*T^36450

def parallelBound (T : ℕ) : ℕ := 3^(parallelExponent T)

/-- Three fixed bounded positive differences give a computable integral
height bound, uniform over the chosen pair of columns and the grid. -/
theorem height_of_parallel_steps (beg : BEGCubic) {g : Grid ℤ} (hg : SortedRootGrid g)
    {j l : Fin 3} (jl : j < l) {T : ℕ} (steps : ∀ i, g i l-g i j ≤ (T : ℤ)) :
    height g ≤ (parallelBound T : ℤ) := by
  let s (i : Fin 3) := g i l-g i j
  let H := g 0 l^3-g 0 j^3
  let a := s 2
  let b := s 1
  let c := s 0
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 jl)
  have strict {i k : Fin 3} (ik : i < k) : s k < s i := by
    have m := mixed_difference_pos (g i j) (g i l) (g k j) (g k l)
      (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
      ((AxialSearch.rectangle hg i k j l).trans (add_comm _ _))
    unfold s
    omega
  have ab : a < b := strict (by decide)
  have bc : b < c := strict (by decide)
  have ct : c ≤ (T : ℤ) := steps 0
  have t1 : 1 ≤ T := by omega
  have G (i : Fin 3) : (g i j+s i)^3-g i j^3=H := by
    rw [show g i j+s i=g i l by dsimp [s]; ring]
    unfold H
    linarith only [AxialSearch.rectangle hg 0 i j l]
  have axis : Axial g H := ⟨j,l,jl,Or.inl rfl⟩
  have hz : height g < H := below_gap hg axis 2 2
  have xp : 0 < 4*H := by have hp : 0 < height g := hg.2.1 2 2; omega
  obtain ⟨coeff, bp, bcap⟩ := stepPolynomial_height ap ab bc ct
  have hx := beg (stepPolynomial a b c) (27*a*b*c) (4*H)
    ((2*g 2 j+a)*(2*g 1 j+b)*(2*g 0 j+c)) (T^9) xp (one_le_pow₀ t1)
    (stepPolynomial_degree a b c) (stepPolynomial_separable ab bc) bp.ne'
    (by exact_mod_cast bcap) (fun n => by exact_mod_cast coeff n)
    (stepPolynomial_point (G 2) (G 1) (G 0))
  let N := parallelExponent T
  have exponents : (12 : ℝ)^17172*((T^9 : ℕ) : ℝ)^4050 = (N : ℝ) := by
    dsimp only [N, parallelExponent]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [exponents] at hx
  have expUpper : ((4*H : ℤ) : ℝ) ≤ Real.exp (N : ℝ) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast xp)).mp hx
  have upper : Real.exp (N : ℝ) ≤ (3 : ℝ)^N := calc
    _ = Real.exp 1 ^ N := by simpa only [mul_one] using Real.exp_nat_mul 1 N
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  have final : 4*H ≤ (parallelBound T : ℤ) := by
    unfold parallelBound
    exact_mod_cast expUpper.trans upper
  exact hz.le.trans ((show H ≤ 4*H by omega).trans final)

#print axioms rational_field_parameters
#print axioms stepPolynomial_degree
#print axioms stepPolynomial_separable
#print axioms stepPolynomial_height
#print axioms stepPolynomial_point
#print axioms height_of_parallel_steps

end OMA.SemiMagicCubes.WholeSquareParallelExplicit
