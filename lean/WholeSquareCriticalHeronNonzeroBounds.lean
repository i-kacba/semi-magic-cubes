import WholeSquareSharpAxialGap

/-! Polynomial estimates for the first-pair Heron discriminant. -/
namespace OMA.SemiMagicCubes.WholeSquareCriticalHeronNonzero

open ResearchClaims

def heron {R : Type*} [CommRing R] (x y z : R) : R := (z-x-y)^2-4*x*y

def steps (g : Grid ℤ) (i : Fin 3) : ℤ := g i 1-g i 0

def weights (g : Grid ℤ) : Fin 3 → ℤ :=
  ![g 2 2-g 1 2, -(g 2 2-g 0 2), g 1 2-g 0 2]

def discriminant (g : Grid ℤ) : ℚ :=
  let L (i : Fin 3) := (weights g i : ℚ)^2 / (steps g i : ℚ)^3
  heron (L 0) (L 1) (L 2)

theorem heron_scale {R : Type*} [CommRing R] (c x y z : R) :
    heron (c*x) (c*y) (c*z)=c^2*heron x y z := by
  unfold heron
  ring

theorem cube_gap_estimates {a x H S b : ℤ} (a1 : 1 ≤ a) (aS : a ≤ S)
    (x0 : 0 ≤ x) (xb : x ≤ b) (b1 : 1 ≤ b) (gap : H=(x+a)^3-x^3) :
    3*a*x^2 ≤ H ∧ H ≤ 7*S^3*b^2 ∧ H-3*a*x^2 ≤ 4*S^3*b := by
  have s1 := a1.trans aS
  have spow : S ≤ S^3 := by
    simpa using pow_le_pow_right₀ s1 (show 1 ≤ 3 by decide)
  have powA : a ≤ S^3 := aS.trans spow
  have powAA : a^2 ≤ S^3 := (pow_le_pow_left₀ (by omega) aS 2).trans
    (pow_le_pow_right₀ s1 (show 2 ≤ 3 by decide))
  have powAAA := pow_le_pow_left₀ (by omega : 0 ≤ a) aS 3
  have bv : b ≤ b^2 := by simpa using pow_le_pow_right₀ b1 (show 1 ≤ 2 by decide)
  have f : a*x^2 ≤ S^3*b^2 := by gcongr
  have m : a^2*x ≤ S^3*b := by gcongr
  have t : S^3*b ≤ S^3*b^2 := mul_le_mul_of_nonneg_left bv (by positivity)
  have e : S^3 ≤ S^3*b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left b1 (show 0 ≤ S^3 by positivity)
  refine ⟨?_,?_,?_⟩
  · nlinarith only [gap, mul_nonneg (sq_nonneg a) x0, pow_nonneg (show 0 ≤ a by omega) 3]
  · nlinarith only [gap,f,m,t,e,powAAA]
  · nlinarith only [gap,m,e,powAAA]

theorem cube_gap_error {a x H S b : ℤ} (a1 : 1 ≤ a) (aS : a ≤ S)
    (x0 : 0 ≤ x) (xb : x ≤ b) (b1 : 1 ≤ b) (gap : H=(x+a)^3-x^3) :
    0 ≤ H^3-27*a^3*x^6 ∧ H^3-27*a^3*x^6 ≤ 588*S^9*b^5 := by
  obtain ⟨low, high, err⟩ := cube_gap_estimates a1 aS x0 xb b1 gap
  let A := 3*a*x^2
  change A ≤ H at low
  have a0 : 0 ≤ A := by dsimp [A]; positivity
  have h0 := a0.trans low
  have s0 : 0 ≤ S := by omega
  have B : H^2 ≤ (7*S^3*b^2)^2 := pow_le_pow_left₀ h0 high 2
  have f : H^2+H*A+A^2 ≤ 3*(7*S^3*b^2)^2 := by
    have q : H*A ≤ H^2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left low h0
    have r : A^2 ≤ H^2 := pow_le_pow_left₀ a0 low 2
    linarith only [B,q,r]
  have z : H^3-27*a^3*x^6=(H-A)*(H^2+H*A+A^2) := by dsimp [A]; ring
  rw [z]
  have dif := sub_nonneg.mpr low
  have aux : 0 ≤ H^2+H*A+A^2 := by positivity
  refine ⟨mul_nonneg dif aux, ?_⟩
  calc
    _ ≤ (4*S^3*b)*(3*(7*S^3*b^2)^2) := by gcongr
    _ = _ := by ring

/-- Heron's quadratic changes by at most 18 times the coordinate cap
times the one-sided error cap. -/
theorem heron_error {B C : Fin 3 → ℤ} {M E : ℤ}
    (bounds : ∀ i, 0 ≤ C i ∧ C i ≤ B i ∧ B i ≤ M ∧ B i-C i ≤ E) :
    |heron (B 0) (B 1) (B 2)-heron (C 0) (C 1) (C 2)| ≤ 18*M*E := by
  have ep : 0 ≤ E := (sub_nonneg.mpr (bounds 0).2.1).trans (bounds 0).2.2.2
  have prod (i j : Fin 3) : 0 ≤ B i*B j-C i*C j ∧
      B i*B j-C i*C j ≤ 2*M*E := by
    obtain ⟨ci,hi,bi,ei⟩ := bounds i
    obtain ⟨cj,hj,bj,ej⟩ := bounds j
    rw [show B i*B j-C i*C j=(B i-C i)*B j+C i*(B j-C j) by ring]
    have first : (B i-C i)*B j ≤ E*M := by
      exact mul_le_mul ei bj (cj.trans hj) ep
    have second : C i*(B j-C j) ≤ M*E := by
      exact mul_le_mul (hi.trans bi) ej (sub_nonneg.mpr hj) (ci.trans (hi.trans bi))
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (cj.trans hj))
      (mul_nonneg ci (sub_nonneg.mpr hj)),by nlinarith only [first,second]⟩
  apply abs_le.mpr
  unfold heron
  constructor <;> nlinarith only [(prod 0 0).1,(prod 0 0).2,(prod 1 1).1,(prod 1 1).2,
    (prod 2 2).1,(prod 2 2).2,(prod 0 1).1,(prod 0 1).2,(prod 0 2).1,(prod 0 2).2,
    (prod 1 2).1,(prod 1 2).2]

theorem heron_small_sum {x y z M E : ℤ}
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) (sum : |x+y+z| ≤ E) :
    |heron (x^2) (y^2) (z^2)| ≤ E*(3*M)^3 := by
  have fac : heron (x^2) (y^2) (z^2)=(x+y+z)*(x+y-z)*(x-y+z)*(x-y-z) := by
    unfold heron
    ring
  rw [fac,abs_mul,abs_mul,abs_mul]
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  have a : |x+y-z| ≤ 3*M := abs_le.mpr ⟨by omega,by omega⟩
  have b : |x-y+z| ≤ 3*M := abs_le.mpr ⟨by omega,by omega⟩
  have c : |x-y-z| ≤ 3*M := abs_le.mpr ⟨by omega,by omega⟩
  have p : 0 ≤ M := (abs_nonneg x).trans hx
  have ep : 0 ≤ E := (abs_nonneg _).trans sum
  calc
    _ ≤ E*(3*M)*(3*M)*(3*M) := by gcongr
    _ = _ := by ring

#print axioms heron_scale
#print axioms cube_gap_estimates
#print axioms cube_gap_error
#print axioms heron_error
#print axioms heron_small_sum

end OMA.SemiMagicCubes.WholeSquareCriticalHeronNonzero
