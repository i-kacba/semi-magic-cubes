import PrimitiveRowFibers
import OneGapDenominator

/-! The common denominator class of the two known rows with offsets 0,1147,65624. -/

namespace OMA.SemiMagicCubes.ThirdRowDenominator

open CommonBaseDenominator FourRectangles ThreeRationalTranslates

/-- Admissible bases in the same denominator class as 13824/133. -/
def Compatible (T : ℚ) : Prop := AtBase [0,1147,65624] T ∧ Cube (133/T.den)

private theorem cop : Nat.Coprime 1147 65624 := by decide +kernel

private theorem free133 : CubeFree 133 := by
  intro d hd dvd
  have le := Nat.le_of_dvd (by decide : 0 < 133) dvd
  have lt : d < 6 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  interval_cases d <;> omega

/-- At scale 133 every cell root has denominator w and the base has denominator 133w³. -/
theorem root_den {T y : ℚ} (h : Compatible T) {d : ℕ} (hy : y^3 = 133*(T+d)) :
    T.den = 133*y.den^3 := by
  have g : ([0,1147,65624] : List ℕ).toFinset.gcd id = 1 := by decide +kernel
  have hs : (0:ℚ) < (133 : ℕ) := by norm_num
  have cells := (PrimitiveShapeScale.rational_scale_iff (by decide : 0 ∈ [0,1147,65624])
    g h.1.1 hs).mpr h
  exact PrimitiveShapeScale.cubefree_root_den (by decide : 0 ∈ [0,1147,65624])
    g h.1.1 (by decide : 0 < 133) free133 cells hy

/-- Exact primitive equations for the numerator and denominator of a compatible base. -/
theorem compatible_iff {T : ℚ} : Compatible T ↔
    0 < T ∧ ∃ a b c w : ℕ, 0 < w ∧ T.num.natAbs = a^3 ∧ T.den = 133*w^3 ∧
      b^3 = a^3 + 152551*w^3 ∧ c^3 = a^3 + 8727992*w^3 := by
  constructor
  · intro h
    have ht := h.1.1
    obtain ⟨_,⟨y,hy⟩,_,_⟩ := (PrimitiveRowFibers.scaled_row cop (by norm_num : (0:ℚ) < 133)).mpr h
    have hb := root_den h (d := 0) (by simpa using hy)
    have rows := (PrimitiveRowFibers.row_test cop ht).mp h.1
    obtain ⟨a,ha⟩ := rows 0 (by decide)
    obtain ⟨b,hb'⟩ := rows 1147 (by decide)
    obtain ⟨c,hc⟩ := rows 65624 (by decide)
    simp only [Nat.mul_zero,add_zero] at ha
    refine ⟨ht,a,b,c,y.den,y.pos,ha,hb,?_,?_⟩
    · rw [←hb',ha,hb]; ring
    · rw [←hc,ha,hb]; ring
  · rintro ⟨ht,a,b,c,w,hw,ha,hd,hb,hc⟩
    constructor
    · apply (PrimitiveRowFibers.row_test cop ht).mpr
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨a,by simpa using ha⟩
      · exact ⟨b,by rw [ha,hd,hb]; ring⟩
      · exact ⟨c,by rw [ha,hd,hc]; ring⟩
    · refine ⟨(w:ℚ)⁻¹,?_⟩
      rw [hd]; push_cast; field_simp

/-- Any third base in this class has a split prime in the root denominator w. -/
theorem split_prime_of_third {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) :
    ∃ (w p : ℕ), T.den = 133*w^3 ∧ p.Prime ∧ p ∣ w ∧ p % 3 = 1 := by
  obtain ⟨ht,⟨x,hx⟩,_,⟨z,hz⟩⟩ :=
    (PrimitiveRowFibers.scaled_row cop (by norm_num : (0:ℚ) < 133)).mpr h
  have hd := root_den h (d := 0) (by simpa using hx)
  by_contra! no
  have inert : ∀ p : ℕ, p.Prime → p ∣ (3*x).den → p % 3 ≠ 1 := by
    intro p hp hpd
    have dvd : (3*x).den ∣ x.den := by simpa using Rat.mul_den_dvd (3:ℚ) x
    exact no x.den p hd hp (hpd.trans dvd)
  have xpos : 0 < x := by
    have : 0 < x^3 := hx ▸ ht
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using this)
  have xz : x < z := by
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [hx,hz]; norm_num
  have gap : (3*z)^3-(3*x)^3 = 235655784 := by
    rw [mul_pow,mul_pow,hx,hz]; norm_num; ring
  have xs := OneGapDenominator.h235655784 (by linarith : 0 < 3*x)
    (by linarith : 3*x < 3*z) gap inert
  rcases xs with e | e
  · have eq : x = 24 := by linarith
    exact h₁ (by rw [eq] at hx; linarith)
  · have eq : x = 115/3 := by linarith
    exact h₂ (by rw [eq] at hx; linarith)

#print axioms root_den
#print axioms compatible_iff
#print axioms split_prime_of_third

end OMA.SemiMagicCubes.ThirdRowDenominator
