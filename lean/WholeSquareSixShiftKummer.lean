import WholeSquareSixShiftArithmetic
import ExclusiveDiagonal3926Descent

/-! The two rational flex characters on the curve with constant 9. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftKummer
open WeierstrassCurve WholeSquareSixShiftArithmetic
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₃ curve_a₄)
open ExclusiveDiagonal3926Descent (val3 rat_cube)

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y^2=x^3+9 := ExclusiveDiagonalReduction.eqn_c h.1
theorem negY_E (x y : ℚ) : E.negY x y = -y := ExclusiveDiagonalReduction.negY_c ..

theorem delta_val {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 9) (hx : x ≠ 0) {p : ℕ}
    [Fact p.Prime] (hv : (3 : ℤ) ∣ padicValRat p 6) :
    (3 : ℤ) ∣ padicValRat p (y - 3) := by
  have hAB : (y - 3) * (y + 3) = x ^ 3 := by linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 3 ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 3 ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have hBA : (y + 3) + -(y - 3) = 6 := by ring
  have hBA0 : (y + 3) + -(y - 3) ≠ 0 := by rw [hBA]; norm_num
  have e1 : padicValRat p (y - 3) + padicValRat p (y + 3) = 3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have e3 : padicValRat p (y - 3) ≠ padicValRat p (y + 3) →
      padicValRat p 6 = min (padicValRat p (y + 3)) (padicValRat p (y - 3)) :=
    fun hne => by
      rw [← hBA, padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA)
        (by rw [padicValRat.neg]; exact hne.symm), padicValRat.neg]
  have m1 := min_le_left (padicValRat p (y + 3)) (padicValRat p (y - 3))
  have m2 := min_le_right (padicValRat p (y + 3)) (padicValRat p (y - 3))
  have m3 := min_choice (padicValRat p (y + 3)) (padicValRat p (y - 3))
  generalize min (padicValRat p (y + 3)) (padicValRat p (y - 3)) = m at e3 m1 m2 m3
  omega

def kapY (p : ℕ) (y : ℚ) : ZMod 3 :=
  if y = 3 then -((padicValRat p 6 : ℤ) : ZMod 3)
  else ((padicValRat p (y - 3) : ℤ) : ZMod 3)

/-- The Kummer map at `p`. -/
def kap (p : ℕ) : E.Point → ZMod 3
  | .zero => 0
  | .some _ y _ => kapY p y

@[simp] lemma kap_zero (p : ℕ) : kap p 0 = 0 := rfl
@[simp] lemma kap_some (p : ℕ) {x y : ℚ} (h : E.Nonsingular x y) : kap p (.some x y h) = kapY p y :=
  rfl

section Prime

variable (p : ℕ) [Fact p.Prime]

lemma kapY_alt {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 9) (hne : y ≠ -3) :
    kapY p y = -((padicValRat p (y + 3) : ℤ) : ZMod 3) := by
  unfold kapY
  split_ifs with hc
  · subst hc
    rw [show (3 : ℚ) + 3 = 6 by norm_num]
  · have hx : x ≠ 0 := by
      rintro rfl
      have h0 : (y - 3) * (y + 3) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc (by linarith)
      · exact hne (by linarith)
    have hA : y - 3 ≠ 0 := sub_ne_zero.mpr hc
    have hB : y + 3 ≠ 0 := fun h => hne (by linarith)
    have e1 : padicValRat p (y - 3) + padicValRat p (y + 3) = 3 * padicValRat p x := by
      rw [← padicValRat.mul hA hB,
        show (y - 3) * (y + 3) = x ^ 3 by linear_combination heq, padicValRat.pow]
      push_cast; ring
    have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e1
    push_cast at e2
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at e2
    linear_combination e2

lemma kapY_neg {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 9) : kapY p (-y) = -kapY p y := by
  by_cases h1 : y = 3
  · subst h1
    unfold kapY
    rw [if_neg (by norm_num), if_pos rfl, show (-3 : ℚ) - 3 = -6 by norm_num,
      padicValRat.neg, neg_neg]
  by_cases h2 : y = -3
  · subst h2
    unfold kapY
    rw [if_pos (by norm_num), if_neg (by norm_num), show (-3 : ℚ) - 3 = -6 by norm_num,
      padicValRat.neg]
  rw [kapY_alt p heq h2]
  unfold kapY
  rw [if_neg (fun h => h2 (by linarith)), show -y - 3 = -(y + 3) by ring,
    padicValRat.neg, neg_neg]

/-- **The cube identity.** For the line `y = l (X − x₁) + y₁` through two points of `E`, with
third abscissa `x₃ = l² − x₁ − x₂`, the product of `y − c` over the three points is a cube. -/
theorem cube_id {x1 y1 x2 l c : ℚ} (hc : c ^ 2 = 9)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 9 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    (y1 - c) * (l * (x2 - x1) + y1 - c) * (l * ((l ^ 2 - x1 - x2) - x1) + y1 - c) =
      (y1 - l * x1 - c) ^ 3 := by
  linear_combination (-l ^ 3) * hB - l ^ 2 * (c - (y1 - l * x1)) * hA + l ^ 3 * hc

/-- **Three collinear points have total class `0`.** -/
theorem line_kap {x1 y1 x2 y2 l : ℚ} (h1 : y1 ^ 2 = x1 ^ 3 + 9)
    (h2 : y2 ^ 2 = x2 ^ 3 + 9) (hl : y2 = l * (x2 - x1) + y1)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 9 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    kapY p y1 + kapY p y2 + kapY p (l * ((l ^ 2 - x1 - x2) - x1) + y1) = 0 := by
  have h3 : (l * ((l ^ 2 - x1 - x2) - x1) + y1) ^ 2 = (l ^ 2 - x1 - x2) ^ 3 + 9 := by
    linear_combination (l ^ 2 - x1 - x2) * hA + hB
  -- a point of the line with `y = ±c` has `x = 0`, hence `y = y₁ − l x₁`
  have onl : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 9 → y = l * (x - x1) + y1 →
      (y = 3 ∨ y = -3) → y = y1 - l * x1 := by
    intro x y hxy hline h
    have hx3 : x ^ 3 = 0 := by rcases h with rfl | rfl <;> linear_combination -hxy
    have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx3
    rw [hline, hx0]; ring
  have l1 := onl x1 y1 h1 (by ring)
  have l2 := onl x2 y2 h2 hl
  have l3 := onl _ _ h3 rfl
  set Y := l * ((l ^ 2 - x1 - x2) - x1) + y1 with hY
  by_cases H : y1 = 3 ∨ y2 = 3 ∨ Y = 3
  · have hν : y1 - l * x1 = 3 := by
      rcases H with h | h | h
      · rw [← l1 (Or.inl h), h]
      · rw [← l2 (Or.inl h), h]
      · rw [← l3 (Or.inl h), h]
    have n1 : y1 ≠ -3 := fun h => by have := l1 (Or.inr h); linarith
    have n2 : y2 ≠ -3 := fun h => by have := l2 (Or.inr h); linarith
    have n3 : Y ≠ -3 := fun h => by have := l3 (Or.inr h); linarith
    have cube := cube_id (c := -3) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have cube' : (y1 + 3) * (y2 + 3) * (Y + 3) = (y1 - l * x1 + 3) ^ 3 := by
      linear_combination cube
    have s := val3 p cube' (fun h => n1 (by linarith)) (fun h => n2 (by linarith))
      (fun h => n3 (by linarith))
    rw [kapY_alt p h1 n1, kapY_alt p h2 n2, kapY_alt p h3 n3]
    linear_combination -s
  · push Not at H
    obtain ⟨n1, n2, n3⟩ := H
    have cube := cube_id (c := 3) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have s := val3 p cube (sub_ne_zero.mpr n1) (sub_ne_zero.mpr n2) (sub_ne_zero.mpr n3)
    unfold kapY
    rw [if_neg n1, if_neg n2, if_neg n3]
    exact s

/-- The two remaining Vieta coefficients of the chord or tangent. -/
theorem chord_coefficients {x₁ y₁ x₂ y₂ l : ℚ} (h₁ : E.Nonsingular x₁ y₁)
    (h₂ : E.Nonsingular x₂ y₂) (hc : ¬(x₁=x₂ ∧ y₁=E.negY x₂ y₂))
    (hl : E.slope x₁ x₂ y₁ y₂=l) :
    y₂ = l * (x₂ - x₁) + y₁ ∧
      2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) + x₂ * (l ^ 2 - x₁ - x₂)) = 0 ∧
      (y₁ - l * x₁) ^ 2 - 9 - x₁ * x₂ * (l ^ 2 - x₁ - x₂) = 0 := by
  have e1 := eqn h₁
  have e2 := eqn h₂
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ = y₂ := by
      have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact absurd ⟨rfl, by rw [negY_E]; linarith⟩ hc
    subst hy
    have hy0 : y₁ ≠ 0 := fun h => hc ⟨rfl, by rw [negY_E, h, neg_zero]⟩
    have hs : l * (2 * y₁) = 3 * x₁ ^ 2 := by
      rw [← hl, Affine.slope_of_Y_ne rfl (fun h => hc ⟨rfl, h⟩), negY_E]
      simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
      rw [show y₁ - -y₁ = 2 * y₁ by ring, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)]
    refine ⟨by ring, by linear_combination hs, ?_⟩
    linear_combination e1 - x₁ * hs
  · have hs : l * (x₁ - x₂) = y₁ - y₂ := by
      rw [← hl, Affine.slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
    have hline : y₂ = l * (x₂ - x₁) + y₁ := by linear_combination hs
    have i1 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
        x₂ * (l ^ 2 - x₁ - x₂))) * x₁ +
        ((y₁ - l * x₁) ^ 2 - 9 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
      linear_combination e1
    have i2 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
        x₂ * (l ^ 2 - x₁ - x₂))) * x₂ +
        ((y₁ - l * x₁) ^ 2 - 9 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
      linear_combination e2 - (y₂ + l * (x₂ - x₁) + y₁) * hline
    have hA : 2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
        x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
      have h0 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by linear_combination i1 - i2
      exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
    exact ⟨hline, hA, by linear_combination i1 - x₁ * hA⟩

/-- **`kap p` is additive.** -/
theorem kap_add (P Q : E.Point) : kap p (P + Q) = kap p P + kap p Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show kap p (0 + 0) = kap p 0 + kap p 0
    rw [zero_add, kap_zero, zero_add]
  · show kap p (0 + _) = kap p 0 + _
    rw [zero_add, kap_zero, zero_add]
  · show kap p (_ + 0) = _ + kap p 0
    rw [add_zero, kap_zero, add_zero]
  have e1 := eqn h₁
  have e2 := eqn h₂
  by_cases hc : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hc.1 hc.2, kap_zero, kap_some, kap_some, hc.2, negY_E,
      kapY_neg p e2]
    ring
  rw [Affine.Point.add_some hc, kap_some, kap_some, kap_some]
  have hY : ∀ l : ℚ, E.addY x₁ x₂ y₁ l = -(l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) := fun l => by
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve_a₁, curve_a₂,
      curve_a₃]
    ring
  rw [hY]
  generalize hl : E.slope x₁ x₂ y₁ y₂ = l
  have key := chord_coefficients h₁ h₂ hc hl
  obtain ⟨hline, hA, hB⟩ := key
  have h3 : (l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) ^ 2 = (l ^ 2 - x₁ - x₂) ^ 3 + 9 := by
    linear_combination (l ^ 2 - x₁ - x₂) * hA + hB
  have s := line_kap p e1 e2 hline hA hB
  rw [kapY_neg p h3]
  linear_combination -s

/-- The Kummer homomorphism `E(ℚ) → ℤ/3` at `p`. -/
def kappa : E.Point →+ ZMod 3 := AddMonoidHom.mk' (kap p) (kap_add p)

lemma kappa_apply (P : E.Point) : kappa p P = kap p P := rfl

end Prime

theorem kap_eq_zero {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3)
    (P : E.Point) : kap p P = 0 := by
  have hv : padicValRat p 6 = 0 := by
    have n : ¬p∣6 := by
      rw [show 6=2*3 by decide]
      rintro hd
      rcases (Fact.out : p.Prime).dvd_mul.mp hd with d|d
      · exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp d)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp d)
    simpa using (padicValRat.of_nat (p:=p) (n:=6)).trans (by simp [padicValNat.eq_zero_of_not_dvd n])
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  show kapY p y = 0
  unfold kapY
  split_ifs with hy
  · rw [hv]; simp
  · by_cases hx : x = 0
    · have hy' : y = -3 := by
        have e := eqn h
        rw [hx] at e
        have h0 : (y - 3) * (y + 3) = 0 := by linear_combination e
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (by linarith) hy
        · linarith
      rw [hy', show (-3 : ℚ) - 3 = -6 by norm_num, padicValRat.neg, hv]; simp
    · obtain ⟨k, hk⟩ := delta_val (eqn h) hx (by rw [hv]; exact dvd_zero 3)
      rw [hk]; push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]


def digits (P : E.Point) : ZMod 3 × ZMod 3 := (kappa 2 P,kappa 3 P)

theorem kernel_cover {P Q : E.Point} (eq : digits P=digits Q) :
    P-Q=0 ∨ ∃ u v : ℚ, v^3-u^3=6 ∧ X (P-Q)=u*v ∧ P-Q≠0 := by
  have zero (p : ℕ) [Fact p.Prime] : kappa p (P-Q)=0 := by
    by_cases two : p=2
    · subst p; rw [map_sub,sub_eq_zero]; exact congrArg Prod.fst eq
    by_cases three : p=3
    · subst p; rw [map_sub,sub_eq_zero]; exact congrArg Prod.snd eq
    exact kap_eq_zero two three _
  by_cases z : P-Q=0
  · exact Or.inl z
  obtain ⟨x,y,e,h⟩ := affine_of_nonzero z
  have hy : y≠3 := by
    rintro rfl
    have d := zero 2
    rw [h] at d
    change kapY 2 3=0 at d
    have n : padicValRat 2 6=1 := by decide +kernel
    simp [kapY,n] at d
  have cube : ∃ u : ℚ, y-3=u^3 := by
    apply rat_cube (sub_ne_zero.mpr hy)
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    have d := zero p
    rw [h] at d
    change kapY p y=0 at d
    rw [kapY,if_neg hy] at d
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp d
  obtain ⟨u,hu⟩ := cube
  have un : u≠0 := by rintro rfl; exact hy (by linarith [hu])
  have pair : (y-3)*(y+3)=x^3 := by linear_combination e
  have hv : (x/u)^3=y+3 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 un),←hu,mul_comm,pair]
  exact Or.inr ⟨u,x/u,by linarith [hu,hv],by rw [h]; change x=u*(x/u); field_simp,z⟩

theorem ten_points (f : Fin 10 → E.Point) : ∃ i j, i≠j ∧ digits (f i)=digits (f j) := by
  classical
  by_contra! h
  have inj : Function.Injective (fun i => digits (f i)) := fun i j eq => by
    by_contra neq; exact h i j neq eq
  have c := Fintype.card_le_of_injective _ inj
  norm_num [ZMod.card] at c

#print axioms eqn
#print axioms negY_E
#print axioms delta_val
#print axioms kap_zero
#print axioms kap_some
#print axioms kapY_alt
#print axioms kapY_neg
#print axioms cube_id
#print axioms line_kap
#print axioms chord_coefficients
#print axioms kap_add
#print axioms kappa_apply
#print axioms kap_eq_zero
#print axioms kernel_cover
#print axioms ten_points
end OMA.SemiMagicCubes.WholeSquareSixShiftKummer
