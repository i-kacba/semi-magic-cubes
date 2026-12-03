import WholeSquareOuterSlopeFibers

/-! Algebraic checks for the real nonuniqueness of the outer-slope fibre. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeReview

open WholeSquareOuterSlopeFibers

private def normPair (x y : ℝ) : ℝ := x^2+x*y+y^2

/-- The two middle corners of an increasing additive cube rectangle
have larger product than the two opposite extreme corners. -/
theorem middle_product_gt {A B C D : ℝ} (ab : A < B) (ac : A < C)
    (hc : A^3+D^3=B^3+C^3) : A*D < B*C := by
  have sm := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have e : (B*C)^3-(A*D)^3=(B^3-A^3)*(C^3-A^3) := by
    linear_combination -A^3*hc
  have pos := mul_pos (sub_pos.mpr (sm ab)) (sub_pos.mpr (sm ac))
  rw [← e, sub_pos] at pos
  exact sm.lt_iff_lt.mp pos

private theorem norm_gap {A B C D : ℝ} (b : B ≠ 0) (c : C ≠ 0) :
    normPair A C*normPair C D/C^2 - normPair A B*normPair B D/B^2 =
      (C-B)*(1-A*D/(B*C))*((B+C)*(1+A*D/(B*C))+(A+D)) := by
  unfold normPair
  field_simp [b,c]
  ring

/-- The normalized horizontal and vertical translation maps have the
same strict comparison of their derivatives at both parameter endpoints. -/
theorem endpoint_weight_lt {A B C D : ℝ} (a : 0 < A) (ab : A < B) (bc : B < C)
    (cd : C < D) (hc : A^3+D^3=B^3+C^3) :
    (C-A)*(D-C)*C^2 < (B-A)*(D-B)*B^2 := by
  have bp := a.trans ab
  have cp := bp.trans bc
  have dp := cp.trans cd
  have bcpos := mul_pos bp cp
  have gap := middle_product_gt ab (ab.trans bc) hc
  have frac : 0 < A*D/(B*C) := div_pos (mul_pos a dp) bcpos
  have fraclt : A*D/(B*C) < 1 := (div_lt_one bcpos).mpr gap
  have right : 0 < (B+C)*(1+A*D/(B*C))+(A+D) := by positivity
  have grow := mul_pos (mul_pos (sub_pos.mpr bc) (sub_pos.mpr fraclt)) right
  rw [← norm_gap bp.ne' cp.ne', sub_pos] at grow
  have compare : 0 < B^2*(normPair A C*normPair C D)-C^2*(normPair A B*normPair B D) := by
    apply sub_pos.mpr
    have e := (div_lt_div_iff₀ (sq_pos_of_pos bp) (sq_pos_of_pos cp)).mp grow
    simpa only [mul_comm] using e
  have f : (C-A)*(D-C)*C^2*(normPair A C*normPair C D) =
      C^2*((B^3-A^3)*(C^3-A^3)) := by
    unfold normPair
    linear_combination C^2*(C^3-A^3)*hc
  have g : (B-A)*(D-B)*B^2*(normPair A B*normPair B D) =
      B^2*((B^3-A^3)*(C^3-A^3)) := by
    unfold normPair
    linear_combination B^2*(B^3-A^3)*hc
  have e : ((B-A)*(D-B)*B^2-(C-A)*(D-C)*C^2)*
      (normPair A B*normPair B D*(normPair A C*normPair C D)) =
      ((B^3-A^3)*(C^3-A^3))*
        (B^2*(normPair A C*normPair C D)-C^2*(normPair A B*normPair B D)) := by
    linear_combination (normPair A C*normPair C D)*g-(normPair A B*normPair B D)*f
  have sm := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have inc := mul_pos (sub_pos.mpr (sm ab)) (sub_pos.mpr (sm (ab.trans bc)))
  have np : 0 ≤ normPair A B * normPair B D * (normPair A C * normPair C D) := by
    unfold normPair
    positivity
  exact sub_pos.mp (pos_of_mul_pos_left (e.symm ▸ mul_pos inc compare) np)

/-- Transposition exchanges the two ordered pairs of exterior slopes. -/
theorem transpose_cubics {F : Type*} [CommRing F] (A B C D s₀ s₂ t₀ t₂ : F) :
    outerCubic A C B D = outerCubic A B C D ∧
    horizontalCubic t₀ t₂ A C B D = verticalCubic t₀ t₂ A B C D ∧
    verticalCubic s₀ s₂ A C B D = horizontalCubic s₀ s₂ A B C D := by
  refine ⟨?_,rfl,rfl⟩
  unfold outerCubic
  ring

private theorem trace_norm_no_square {p x y : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x)
    (ht : p ∣ 2*x+y) : ¬ p^2 ∣ x^2+x*y+y^2 := by
  intro hn
  let t := 2*x+y
  change p ∣ t at ht
  have eq : (x^2+x*y+y^2)+3*x*t = 3*x^2+t^2 := by
    unfold t
    ring
  have d₁ : p ∣ x^2+x*y+y^2 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hn
  have d₂ : p ∣ 3*x*t := dvd_mul_of_dvd_right ht _
  have dtp : p ∣ t^2 := dvd_pow ht (by decide : 2 ≠ 0)
  have dx : p ∣ 3*x^2 := (Nat.dvd_add_iff_left dtp).mpr (eq ▸ dvd_add d₁ d₂)
  have p3 : p ∣ 3 := (hp.dvd_mul.mp dx).resolve_right (fun h => hx (hp.dvd_of_dvd_pow h))
  have pEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3
  subst p
  have dt : 3^2 ∣ 3*x*t := by
    obtain ⟨j,hj⟩ := ht
    refine ⟨x*j,?_⟩
    rw [hj]
    ring
  have v : 3^2 ∣ 3*x^2+t^2 := eq ▸ dvd_add hn dt
  have z : 3^2 ∣ 3*x^2 := (Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd ht 2)).mpr v
  have threeX : 3 ∣ x^2 := (mul_dvd_mul_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    (by simpa only [pow_two] using z)
  exact hx (Nat.prime_three.dvd_of_dvd_pow threeX)

/-- Integral content of the polynomial of x/N − ζ*y/N divides N, under
the minimal common denominator condition. -/
theorem boundary_quadratic_content {N x y d : ℕ} (N0 : N ≠ 0)
    (primitive : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p ∣ x ∧ p ∣ y))
    (lead : d ∣ N^2) (trace : d ∣ N*(2*x+y)) (norm : d ∣ x^2+x*y+y^2) : d ∣ N := by
  have d0 : d ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 N0) (zero_dvd_iff.mp lead)
  apply (Nat.factorization_le_iff_dvd d0 N0).mp
  intro p
  by_contra! h
  have hp : p.Prime := by
    by_contra hp
    rw [Nat.factorization_eq_zero_of_not_prime d hp] at h
    omega
  have pd : p ∣ d := (hp.dvd_iff_one_le_factorization d0).mpr (by omega)
  have pN : p ∣ N := hp.dvd_of_dvd_pow (pd.trans lead)
  have ppos := (hp.dvd_iff_one_le_factorization N0).mp pN
  have t0 : 2*x+y ≠ 0 := by
    intro z
    have x0 : x = 0 := by omega
    have y0 : y = 0 := by omega
    exact primitive p hp pN ⟨by simp [x0], by simp [y0]⟩
  have vf := (Nat.factorization_le_iff_dvd d0 (mul_ne_zero N0 t0)).mpr trace p
  rw [Nat.factorization_mul N0 t0, Finsupp.add_apply] at vf
  have pt := (hp.dvd_iff_one_le_factorization t0).mpr (by omega)
  have hx : ¬ p ∣ x := by
    intro dx
    exact primitive p hp pN ⟨dx, (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dx 2)).mpr pt⟩
  exact trace_norm_no_square hp hx pt (((hp.pow_dvd_iff_le_factorization d0).mpr (by omega)).trans norm)

/-- Both boundary quadratic factors pay the common scale of the reconstructed grid. -/
theorem height_after_boundary_factors {Z M N Nh Nv K Q : ℕ}
    (a : Z ≤ N*M) (b : N ≤ Nh*Nv) (c : M*Nh*Nv ≤ K*Q^27) : Z ≤ K*Q^27 := by
  calc
    Z ≤ N*M := a
    _ ≤ (Nh*Nv)*M := Nat.mul_le_mul_right M b
    _ = M*Nh*Nv := by ring
    _ ≤ K*Q^27 := c

#print axioms middle_product_gt
#print axioms endpoint_weight_lt
#print axioms transpose_cubics
#print axioms boundary_quadratic_content
#print axioms height_after_boundary_factors

end OMA.SemiMagicCubes.WholeSquareOuterSlopeReview
