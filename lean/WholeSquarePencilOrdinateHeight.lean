import WholeSquareThirdStarts

/-! Scale, denominator and pole arithmetic for the six pencil ordinates. -/
namespace OMA.SemiMagicCubes.WholeSquarePencilOrdinateHeight

open ResearchClaims PrimitiveRoots

private def epair {R : Type*} [CommRing R] (a b c : R) := a*b+a*c+b*c

theorem pencil_heron (p₀ p₁ p₂ q₀ q₁ q₂ : ℤ) :
    let S := p₀+p₁+p₂-q₀-q₁-q₂
    let a := p₀-q₀
    let b := p₁-q₂
    let c := p₁-q₁
    let d := p₂-q₀
    (epair p₀ p₁ p₂ - epair q₀ q₁ q₂)^2 - 4*S*(p₀*p₁*p₂-q₀*q₁*q₂) =
      (S*(a+b+c+d)-S^2-a*d-b*c)^2-4*a*b*c*d := by
  dsimp [epair]
  ring

/-- Translating all six ordinates at once accounts for the shared
fractional part that is invisible in all nine differences. -/
theorem translated_coefficients {R : Type*} [CommRing R]
    (z B a₀ a₁ a₂ b₀ b₁ b₂ : R)
    (pair : epair (z+a₀) (z+a₁) (z+a₂) = epair (z+b₀) (z+b₁) (z+b₂))
    (prod : (z+a₀)*(z+a₁)*(z+a₂)+B*(3*z+a₀+a₁+a₂) =
      (z+b₀)*(z+b₁)*(z+b₂)+B*(3*z+b₀+b₁+b₂)) :
    z^2*(a₀+a₁+a₂-b₀-b₁-b₂) =
      B*(a₀+a₁+a₂-b₀-b₁-b₂)+a₀*a₁*a₂-b₀*b₁*b₂ := by
  unfold epair at pair
  linear_combination z*pair - prod

theorem denominator_square_dvd {z : ℚ} {L K : ℤ}
    (h : z^2*(L:ℚ) = (K:ℚ)) : (z.den:ℤ)^2 ∣ L := by
  by_cases zero : L=0
  · simp [zero]
  have nz : (L:ℚ) ≠ 0 := by exact_mod_cast zero
  have eq : z^2=(K:ℚ)/(L:ℚ) := (eq_div_iff nz).mpr h
  have dvd := Rat.den_dvd K L
  rw [Rat.divInt_eq_div, ← eq, Rat.den_pow] at dvd
  exact_mod_cast dvd

theorem ordinal_denominator_budget (z : ℚ) (B a₀ a₁ a₂ b₀ b₁ b₂ : ℤ)
    (pair : epair (z+a₀) (z+a₁) (z+a₂) = epair (z+b₀) (z+b₁) (z+b₂))
    (prod : (z+a₀)*(z+a₁)*(z+a₂)+B*(3*z+a₀+a₁+a₂) =
      (z+b₀)*(z+b₁)*(z+b₂)+B*(3*z+b₀+b₁+b₂)) :
    (z.den:ℤ)^2 ∣ a₀+a₁+a₂-b₀-b₁-b₂ := by
  apply denominator_square_dvd (K := B*(a₀+a₁+a₂-b₀-b₁-b₂)+a₀*a₁*a₂-b₀*b₁*b₂)
  push_cast
  exact translated_coefficients z B a₀ a₁ a₂ b₀ b₁ b₂ pair prod

/-- The projective nine-difference profile recovers the primitive roots. -/
theorem equal_difference_profile {g h : Grid ℤ} (sg : SortedRootGrid g)
    (sh : SortedRootGrid h) (pg : Primitive g) (ph : Primitive h)
    {C D : ℚ} (cp : 0 < C)
    (eq : ∀ i j, C*(g i j : ℚ)^3 = D*(h i j : ℚ)^3) : g=h := by
  have products : ∀ i j, (h 0 0) * g i j = (g 0 0) * h i j := by
    intro i j
    have e₁ := eq i j
    have e₂ := eq 0 0
    have cubes : C*((h 0 0:ℚ)^3*(g i j:ℚ)^3) =
        C*((g 0 0:ℚ)^3*(h i j:ℚ)^3) := by
      linear_combination (h 0 0:ℚ)^3*e₁ - (h i j:ℚ)^3*e₂
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective
    simp only [mul_pow]
    exact_mod_cast mul_left_cancel₀ cp.ne' cubes
  exact (WholeSquareThirdStarts.primitive_scale_unique sg sh pg ph
    (sh.2.1 0 0) (sg.2.1 0 0) products).2

theorem one_side_one_sign {p₀ p₁ p₂ q₀ q₁ q₂ : ℝ} (p01 : p₀ < p₁) (p12 : p₁ < p₂)
    (q01 : q₀ < q₁) (q12 : q₁ < q₂) (sep : q₂ < p₀)
    (ps : p₀^2 < p₁^2) (qs : q₂^2 < q₁^2) :
    (0 < p₀ ∧ 0 < p₁ ∧ 0 < p₂) ∨ (q₀ < 0 ∧ q₁ < 0 ∧ q₂ < 0) := by
  have middleP : 0 < p₁ := by
    by_contra bad
    have x : p₁ ≤ 0 := le_of_not_gt bad
    nlinarith only [ps, mul_pos (sub_pos.mpr p01) (show 0 < -(p₀+p₁) by linarith)]
  have middleQ : q₁ < 0 := by
    by_contra bad
    have x : 0 ≤ q₁ := le_of_not_gt bad
    nlinarith only [qs, mul_pos (sub_pos.mpr q12) (show 0 < q₂+q₁ by linarith)]
  by_cases hp : 0 < p₀
  · exact Or.inl ⟨hp,middleP,middleP.trans p12⟩
  · have q : q₂ < 0 := sep.trans_le (le_of_not_gt hp)
    exact Or.inr ⟨q01.trans middleQ,middleQ,q⟩

/-- Arithmetic of the constant pair coefficient in two independent
one-direction triples, evaluated at each unilateral pole. -/
theorem unilateral_pair_values {B C n₀ n₁ n₂ : ℝ} (nz : n₀ ≠ 0)
    (h₀ : (C-3*B)*n₀^3 = -4*B*(n₀^3+n₁^3+n₂^3))
    (h₁ : (C-3*B)*n₁^3 = -4*B*(n₀^3+n₁^3+n₂^3))
    (h₂ : (C-3*B)*n₂^3 = -4*B*(n₀^3+n₁^3+n₂^3)) :
    C = 3*B ∨ C = -9*B := by
  have eq : (C+9*B)*(n₀^3+n₁^3+n₂^3)=0 := by
    linear_combination h₀+h₁+h₂
  rcases mul_eq_zero.mp eq with hy|hs
  · right; linarith
  · left
    rw [hs,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ nz))

/-- Arithmetic left by the two real circle intersection counts. -/
theorem opposite_count_cap {n m shared G : ℤ}
    (hn : shared ≤ |n|) (hm : shared ≤ |m|)
    (count : |n|+|m| ≤ G+shared) : |n| ≤ G ∧ |m| ≤ G := by
  omega

theorem same_sign_residue_unique {a b G : ℤ} (ha : |a| ≤ G) (hb : |b| ≤ G)
    (sign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) (residue : G ∣ a-b) : a=b := by
  by_contra unequal
  have small : |a-b| < G := by
    rw [abs_lt]
    obtain ⟨al,au⟩ := abs_le.mp ha
    obtain ⟨bl,bu⟩ := abs_le.mp hb
    rcases sign with ⟨ap,bp⟩|⟨ap,bp⟩ <;> omega
  have pos : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr unequal)
  have dvd : G ∣ |a-b| := by
    obtain ⟨k,hk⟩ := residue
    rcases le_total 0 (a-b) with h₀|h₀
    · exact ⟨k,by rw [abs_of_nonneg h₀,hk]⟩
    · exact ⟨-k,by rw [abs_of_nonpos h₀,hk,mul_neg]⟩
  exact (not_le_of_gt small) (Int.le_of_dvd pos dvd)

#print axioms pencil_heron
#print axioms translated_coefficients
#print axioms denominator_square_dvd
#print axioms ordinal_denominator_budget
#print axioms equal_difference_profile
#print axioms one_side_one_sign
#print axioms unilateral_pair_values
#print axioms opposite_count_cap
#print axioms same_sign_residue_unique

end OMA.SemiMagicCubes.WholeSquarePencilOrdinateHeight
