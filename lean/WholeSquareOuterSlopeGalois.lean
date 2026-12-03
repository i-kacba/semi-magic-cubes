import WholeSquareOuterSlopeFibers

/-! Algebraic identities for the outer-slope cover with the centre appended. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeGalois

open WholeSquareOuterSlopeFibers

def centreValue {F : Type*} [CommRing F] (s t A B C : F) : F :=
  (blend s A B)^3+(blend t A C)^3-A^3

def liftedGrid {F : Type*} [CommRing F]
    (s₀ s₂ t₀ t₂ A B C D E : F) : Fin 3 → Fin 3 → F :=
  ![![A,blend s₀ A B,B], ![blend t₀ A C,E,blend t₂ B D], ![C,blend s₂ C D,D]]

/-- The full centre equation and the three boundary cubics are exactly
the four additive equations, over any commutative ring. -/
theorem lift_iff_additive {F : Type*} [CommRing F] (s₀ s₂ t₀ t₂ A B C D E : F) :
    (∀ i j, (liftedGrid s₀ s₂ t₀ t₂ A B C D E i j)^3+A^3 =
      (liftedGrid s₀ s₂ t₀ t₂ A B C D E i 0)^3+
        (liftedGrid s₀ s₂ t₀ t₂ A B C D E 0 j)^3) ↔
    outerCubic A B C D = 0 ∧ horizontalCubic s₀ s₂ A B C D = 0 ∧
    verticalCubic t₀ t₂ A B C D = 0 ∧ E^3 = centreValue s₀ t₀ A B C := by
  constructor
  · intro h
    have e₀ := h 2 2
    have eₕ := h 2 1
    have eᵥ := h 1 2
    have ec := h 1 1
    simp [liftedGrid] at e₀ eₕ eᵥ ec
    unfold outerCubic horizontalCubic verticalCubic centreValue
    exact ⟨by linear_combination -e₀, by linear_combination -eₕ,
      by linear_combination -eᵥ, by linear_combination ec⟩
  · rintro ⟨e₀,eₕ,eᵥ,ec⟩ i j
    unfold outerCubic at e₀
    unfold horizontalCubic at eₕ
    unfold verticalCubic at eᵥ
    unfold centreValue at ec
    fin_cases i <;> fin_cases j <;> simp [liftedGrid, add_comm]
    · linear_combination ec
    · linear_combination -eᵥ
    · linear_combination -eₕ
    · linear_combination -e₀

/-- Discriminant matrix in the basis (1, E, E²) of E³=m. -/
theorem cubic_trace_determinant {F : Type*} [CommRing F] (m : F) :
    (!![3,0,0; 0,0,3*m; 0,3*m,0] : Matrix (Fin 3) (Fin 3) F).det = -27*m^2 := by
  simp [Matrix.det_fin_three]
  ring

/-- The trace-discriminant tower formula for an even number of cubic
blocks has the same square class as the corner discriminant. -/
theorem disc_squareclass {F : Type*} [Field F] [CharZero F] (k : ℕ) {d N Δ : F}
    (N0 : N ≠ 0) (form : Δ = d^3*(-27)^(2*k)*N^2) : IsSquare Δ ↔ IsSquare d := by
  let u := d*(-27)^k*N
  have e : Δ = d*(u*u) := by
    unfold u
    rw [form, Nat.two_mul, pow_add]
    ring
  by_cases d0 : d = 0
  · rw [e,d0,zero_mul]
  have u0 : u ≠ 0 := mul_ne_zero (mul_ne_zero d0 (pow_ne_zero _ (by norm_num))) N0
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/u, ?_⟩
    have h : d*(u*u)=x*x := e.symm.trans hx
    field_simp [u0]
    linear_combination h
  · rintro ⟨x,hx⟩
    refine ⟨x*u,?_⟩
    rw [e,hx]
    ring

/-- One fixed corner sheet in the F₂₃ certificate has a full centre lift. -/
theorem lift_at_23 :
    outerCubic (1 : ZMod 23) 10 2 4 = 0 ∧
    horizontalCubic (12 : ZMod 23) 14 1 10 2 4 = 0 ∧
    verticalCubic (21 : ZMod 23) 16 1 10 2 4 = 0 ∧
    (13 : ZMod 23)^3 = centreValue 12 21 1 10 2 := by
  decide +kernel

/-- The two fixed corners of the F₆₁ certificate have different centre
splitting, and the certified norm residue 10 is a noncube. -/
theorem fixed_corners_at_61 :
    outerCubic (1 : ZMod 61) 6 59 8 = 0 ∧
    horizontalCubic (43 : ZMod 61) 26 1 6 59 8 = 0 ∧
    verticalCubic (37 : ZMod 61) 50 1 6 59 8 = 0 ∧
    (3 : ZMod 61)^3 = centreValue 43 37 1 6 59 ∧
    outerCubic (1 : ZMod 61) 53 17 2 = 0 ∧
    horizontalCubic (43 : ZMod 61) 26 1 53 17 2 = 0 ∧
    verticalCubic (37 : ZMod 61) 50 1 53 17 2 = 0 ∧
    centreValue (43 : ZMod 61) 37 1 53 17 = 18 ∧
    (∀ x : ZMod 61, x^3 ≠ 18) ∧ (∀ x : ZMod 61, x^3 ≠ 10) := by
  decide +kernel

def cellMask (ij : Fin 3 × Fin 3) (k : Fin 4) : Bool :=
  (k == 0 && ij.2 == 1) || (k == 1 && ij.2 == 2) ||
    (k == 2 && ij.1 == 1) || (k == 3 && ij.1 == 2)

/-- The nine additive cell forms have different coefficient supports. -/
theorem distinct_cell_forms : Function.Injective cellMask := by
  decide +kernel

private theorem swap_difference {ι F : Type*} [DecidableEq ι] [CommRing F]
    (v : ι → F) {i j : ι} (h : i ≠ j) :
    v - (fun k => v (Equiv.swap i j k)) =
      (v i-v j) • (Pi.single i (1:F)-Pi.single j (1:F)) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [h]
  by_cases hj : k = j
  · subst k
    simp [Ne.symm h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

/-- A permutation-stable rotation space containing a nonconstant vector
and a vector of nonzero sum is the full coordinate space. -/
theorem full_rotation_space {ι F : Type*} [DecidableEq ι] [Fintype ι] [Field F]
    (W : Submodule F (ι → F))
    (stable : ∀ i j (x : ι → F), x ∈ W → (fun k => x (Equiv.swap i j k)) ∈ W)
    {v w : ι → F} (hv : v ∈ W) (hw : w ∈ W) {a b : ι}
    (different : v a ≠ v b) (sumw : ∑ i, w i ≠ 0) : W = ⊤ := by
  have along (i j : ι) (h : v i ≠ v j) : Pi.single i (1:F) - Pi.single j (1:F) ∈ W := by
    have ij : i ≠ j := fun e => h (congrArg v e)
    have hm := W.sub_mem hv (stable i j v hv)
    rw [swap_difference v ij] at hm
    have inv := W.smul_mem ((v i-v j)⁻¹) hm
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul] at inv
  have allPairs (i j : ι) : Pi.single i (1:F) - Pi.single j (1:F) ∈ W := by
    by_cases h : v i = v j
    · have cross : ∃ k, v i ≠ v k := by
        by_cases e : v i = v a
        · exact ⟨b, fun z => different (e.symm.trans z)⟩
        · exact ⟨a,e⟩
      obtain ⟨k,hk⟩ := cross
      have hm := W.sub_mem (along i k hk) (along j k (by rwa [← h]))
      convert hm using 1
      abel
    · exact along i j h
  have zeroSum (x : ι → F) (hx : ∑ i, x i = 0) : x ∈ W := by
    have eq : x = ∑ i, x i • (Pi.single i (1:F)-Pi.single a (1:F)) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
      simp [Pi.single_apply]
    rw [eq]
    exact W.sum_mem fun i _ => W.smul_mem (x i) (allPairs i a)
  apply top_unique
  intro x _
  let c := (∑ i, x i)/(∑ i, w i)
  have zero : ∑ i, (x-c • w) i = 0 := by
    simp [c, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_cancel₀ _ sumw]
  simpa only [sub_add_cancel] using W.add_mem (zeroSum _ zero) (W.smul_mem c hw)

#print axioms lift_iff_additive
#print axioms cubic_trace_determinant
#print axioms disc_squareclass
#print axioms lift_at_23
#print axioms fixed_corners_at_61
#print axioms distinct_cell_forms
#print axioms swap_difference
#print axioms full_rotation_space
end OMA.SemiMagicCubes.WholeSquareOuterSlopeGalois
