import Mathlib

/-! Algebraic checks and group-theoretic consequences of the translation cover.
The geometric input is stated as hypotheses. The kernel does not construct
a Jacobian or prove the underlying Riemann–Roch and descent theorems. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslationDescentObstruction

/-- Fermat for exponent three detects every gap between two positive cubes. -/
theorem positive_cube_gap_not_cube {a b : ℚ} (ha : 0 < a) (hab : a < b) :
    ¬ ∃ x : ℚ, x^3 = b^3 - a^3 := by
  rintro ⟨x, hx⟩
  have bpos := ha.trans hab
  have hgap : 0 < b^3 - a^3 :=
    sub_pos.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) hab)
  have xnz : x ≠ 0 := by
    rintro rfl
    norm_num at hx
    linarith
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a x b ha.ne' xnz bpos.ne'
    (by linear_combination hx)

/-- On the affine chart the hyperelliptic involution fixes X and replaces t
by X cubed minus H minus t. These are its normalized rational functions. -/
theorem conjugate_values {X H K t : ℚ} (den : t + K ≠ 0)
    (curve : X^3 * (t + K) = t * (t + H)) :
    let t' := X^3 - H - t
    t' = -K * (t + H) / (t + K) ∧
      t' + H = (H - K) * t / (t + K) ∧
      t' + K = K * (K - H) / (t + K) := by
  dsimp only
  constructor
  · apply (eq_div_iff den).2
    linear_combination curve
  constructor
  · apply (eq_div_iff den).2
    linear_combination curve
  · apply (eq_div_iff den).2
    linear_combination curve

/-- The two points over the fixed X cannot both lift for distinct positive
extreme roots. The proof uses the first conjugate coordinate and Fermat. -/
theorem conjugate_first_not_cube {a c X H t v w : ℚ} (ha : 0 < a) (hac : a < c)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (mid : t + H = v^3) (far : t + (c^3-a^3) = w^3)
    (curve : X^3 * (t + (c^3-a^3)) = t*(t+H)) :
    ¬ ∃ u : ℚ, u^3 = X^3 - H - t := by
  have den : t + (c^3-a^3) ≠ 0 := by rw [far]; exact pow_ne_zero 3 hw
  rintro ⟨u, hu⟩
  have e := (conjugate_values den curve).1
  rw [← hu, mid, far] at e
  apply positive_cube_gap_not_cube ha hac
  refine ⟨-u*w/v, ?_⟩
  have m := (eq_div_iff (pow_ne_zero 3 hw)).mp e
  field_simp [hv]
  nlinarith only [m]

/-- Endomorphism sign with the norm operator relation for an order-three action. -/
theorem anti_invariant_square {R : Type*} [Ring R] (s : R)
    (norm : 1 + s + s^2 = 0) (order : s^3 = 1) :
    (s - s^2)^2 = -3 := by
  have fourth : s^4 = s := by rw [pow_succ, order, one_mul]
  calc
    _ = s^2 - 2*s^3 + s^4 := by noncomm_ring
    _ = _ := by
      rw [order, fourth, mul_one]
      calc
        s^2 - 2 + s = (1+s+s^2)-3 := by
          rw [show (2 : R) = 3 - 1 by norm_num]
          abel
        _ = -3 := by rw [norm, zero_sub]

/-- The two homogeneous decompositions for the dual-isogeny evaluation.
The shared binary quadratic X times Z includes the support at infinity. -/
theorem descent_decompositions {R : Type*} [CommRing R] (X Z H K : R) :
    let F := X^6 + (4*K-2*H)*X^3*Z^3 + H^2*Z^6
    F - (H*Z^3-X^3)^2 = 4*K*(X*Z)^3 ∧
      F - (-H*Z^3-X^3)^2 = 4*(K-H)*(X*Z)^3 := by
  dsimp only
  constructor <;> ring

/-- All positive translations use the upper branch of the hyperelliptic chart. -/
theorem positive_chart_y {H K t X : ℚ} (h : 0 < H) (k : 0 < K) (ht : 0 < t)
    (curve : X^3 * (t + K) = t*(t+H)) : 0 < 2*t+H-X^3 := by
  have two : X^3*(t+K) < (t+H)*(t+K) := calc
    _ = t*(t+H) := curve
    _ = (t+H)*t := mul_comm _ _
    _ < _ := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ k) (add_pos ht h)
  have small := lt_of_mul_lt_mul_right two (add_pos ht k).le
  linarith only [ht, small]

abbrev TorsionLabels := ZMod 3 × ZMod 3

def branchLabel (n : Fin 4) : TorsionLabels :=
  if n.val = 0 then (0,0) else
  if n.val = 1 then (1,0) else
  if n.val = 2 then (0,1) else (1,1)

/-- The four branch classes are the corners of a parallelogram. Every
nonzero class of the canonical rational 3-torsion is a branch difference. -/
theorem branch_differences_cover :
    ∀ t : TorsionLabels, t ≠ 0 →
      ∃ i j : Fin 4, i ≠ j ∧ branchLabel i - branchLabel j = t := by
  decide +kernel

/-- The Riemann–Roch input for one ordinary point and one branch point.
An equality of the two degree-two divisor classes forces both labels equal. -/
def MixedPairUnique {J : Type*} [AddCommGroup J] (T : TorsionLabels →+ J) (P : Fin 3 → J) : Prop :=
  ∀ (i j : Fin 3) (r s : Fin 4),
    P i + T (branchLabel r) = P j + T (branchLabel s) → i = j ∧ r = s

theorem difference_outside_torsion {J : Type*} [AddCommGroup J]
    {T : TorsionLabels →+ J} {P : Fin 3 → J} (unique : MixedPairUnique T P)
    {i j : Fin 3} (hne : i ≠ j) : ¬ ∃ t, T t = P i - P j := by
  rintro ⟨t, ht⟩
  by_cases z : t = 0
  · rw [z, map_zero] at ht
    have e := sub_eq_zero.mp ht.symm
    exact hne (unique i j 0 0 (congrArg (fun x => x + T (branchLabel 0)) e)).1
  · obtain ⟨r,s,_,hs⟩ := branch_differences_cover t z
    have e : T (branchLabel r) - T (branchLabel s) = P i - P j := by
      rw [← map_sub, hs, ht]
    have sum : P i + T (branchLabel s) = P j + T (branchLabel r) := by
      calc
        _ = P j + (P i - P j) + T (branchLabel s) := by abel
        _ = P j + (T (branchLabel r) - T (branchLabel s)) + T (branchLabel s) := by rw [e]
        _ = _ := by abel
    exact hne (unique i j s r sum).1

theorem three_multiple_injective {J : Type*} [AddCommGroup J]
    {T : TorsionLabels →+ J} {P : Fin 3 → J} (unique : MixedPairUnique T P)
    (allThree : ∀ x : J, (3 : ℕ) • x = 0 → ∃ t, T t = x) :
    Function.Injective (fun i => (3 : ℕ) • P i) := by
  intro i j eq
  change (3 : ℕ) • P i = (3 : ℕ) • P j at eq
  by_contra h
  apply difference_outside_torsion unique h
  apply allThree
  rw [nsmul_sub, eq, sub_self]

/-- The projected isogeny images contain three distinct points in the
image of multiplication by three on the twist. -/
theorem dual_image_three_points {J Jtw : Type*} [AddCommGroup J] [AddCommGroup Jtw]
    {T : TorsionLabels →+ J} {P : Fin 3 → J} (unique : MixedPairUnique T P)
    (π : J →+ Jtw) (φ : Jtw →+ J)
    (kernel : ∀ x, π x = 0 → ∃ t, T t = x)
    (dual : ∀ x, π (φ x) = (3 : ℕ) • x)
    (lift : ∀ i, ∃ x, φ x = P i) :
    Function.Injective (fun i => π (P i)) ∧ ∀ i, ∃ x : Jtw, (3 : ℕ) • x = π (P i) := by
  refine ⟨?_, ?_⟩
  · intro i j eq
    change π (P i) = π (P j) at eq
    by_contra h
    apply difference_outside_torsion unique h
    apply kernel
    rw [map_sub, eq, sub_self]
  · intro i
    obtain ⟨x, hx⟩ := lift i
    exact ⟨x, by rw [← hx, dual]⟩

/-- For a finite rational group, the three translated torsion subgroups are
disjoint and each has nine elements. -/
theorem card_at_least_twenty_seven {J : Type*} [AddCommGroup J] [Fintype J]
    {T : TorsionLabels →+ J} {P : Fin 3 → J} (unique : MixedPairUnique T P)
    (inj : Function.Injective T) : 27 ≤ Fintype.card J := by
  have embed : Function.Injective (fun it : Fin 3 × TorsionLabels => P it.1 + T it.2) := by
    rintro ⟨i,t⟩ ⟨j,s⟩ e
    change P i + T t = P j + T s at e
    have ij : i = j := by
      by_contra h
      apply difference_outside_torsion unique h
      refine ⟨s-t, ?_⟩
      rw [map_sub]
      calc
        _ = (P j + T s) - (P j + T t) := by abel
        _ = _ := by rw [← e]; abel
    subst j
    exact Prod.ext rfl (inj (add_left_cancel e))
  have card : Fintype.card (Fin 3 × TorsionLabels) = 27 := by decide +kernel
  exact card ▸ Fintype.card_le_of_injective _ embed

def PairSumsUnique {I J : Type*} [AddCommGroup J] (P : I → J) : Prop :=
  ∀ i j k l, P i + P j = P k + P l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

abbrev OrderedPair (I : Type*) := {ij : I × I // ij.1 ≠ ij.2}

def differenceLabels {I J : Type*} [AddCommGroup J] (P : I → J) : Option (OrderedPair I) → J
  | none => 0
  | some ij => P ij.val.1 - P ij.val.2

theorem differences_injective {I J : Type*} [AddCommGroup J] {P : I → J}
    (unique : PairSumsUnique P) : Function.Injective (differenceLabels P) := by
  have pinj : Function.Injective P := by
    intro i j h
    have s : P i + P i = P j + P j := by rw [h]
    exact (unique i i j j s).elim And.left And.left
  intro a b eq
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some v =>
          change 0 = P v.val.1 - P v.val.2 at eq
          exact (v.property (pinj (sub_eq_zero.mp eq.symm))).elim
  | some u =>
      cases b with
      | none =>
          change P u.val.1 - P u.val.2 = 0 at eq
          exact (u.property (pinj (sub_eq_zero.mp eq))).elim
      | some v =>
          change P u.val.1 - P u.val.2 = P v.val.1 - P v.val.2 at eq
          have s : P u.val.1 + P v.val.2 = P v.val.1 + P u.val.2 := by
            calc
              _ = (P u.val.1 - P u.val.2) + (P v.val.2 + P u.val.2) := by abel
              _ = _ := by rw [eq]; abel
          rcases unique _ _ _ _ s with ⟨h0,h1⟩ | ⟨h0,_⟩
          · exact congrArg some (Subtype.ext (Prod.ext h0 h1.symm))
          · exact (u.property h0).elim

theorem differences_in_kernel {I J M : Type*} [AddCommGroup J] [AddCommGroup M]
    {P : I → J} (δ : J →+ M) (zero : ∀ i, δ (P i) = 0) :
    ∀ z, δ (differenceLabels P z) = 0 := by
  intro z
  cases z <;> simp [differenceLabels, zero]

/-- When the connecting map detects all nine torsion classes, the seven
differences generate seven distinct torsion cosets. -/
theorem card_at_least_sixty_three {J M : Type*} [AddCommGroup J] [AddCommGroup M] [Fintype J]
    {T : TorsionLabels →+ J} {P : Fin 3 → J}
    (unique : PairSumsUnique P) (δ : J →+ M) (zero : ∀ i, δ (P i) = 0)
    (detect : Function.Injective (δ.comp T)) : 63 ≤ Fintype.card J := by
  have embed : Function.Injective
      (fun z : Option (OrderedPair (Fin 3)) × TorsionLabels => differenceLabels P z.1 + T z.2) := by
    rintro ⟨i,t⟩ ⟨j,s⟩ eq
    change differenceLabels P i + T t = differenceLabels P j + T s at eq
    have res := congrArg δ eq
    simp only [map_add, differences_in_kernel δ zero, zero_add] at res
    have ts : t = s := detect res
    subst s
    exact Prod.ext (differences_injective unique (add_right_cancel eq)) rfl
  have card : Fintype.card (Option (OrderedPair (Fin 3)) × TorsionLabels) = 63 := by decide +kernel
  exact card ▸ Fintype.card_le_of_injective _ embed

/-- Translating all the distinct differences by elements with distinct
connecting classes gives a product of the two finite sets of labels. -/
private theorem translated_differences_injective
    {I L J M : Type*} [AddCommGroup J] [AddCommGroup M] {P : I → J}
    (unique : PairSumsUnique P) (δ : J →+ M) (zero : ∀ i, δ (P i) = 0)
    (f : L → J) (detect : Function.Injective (δ ∘ f)) :
    Function.Injective
      (fun z : Option (OrderedPair I) × L => differenceLabels P z.1 + f z.2) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ eq
  change differenceLabels P i + f t = differenceLabels P j + f s at eq
  have res := congrArg δ eq
  simp only [map_add, differences_in_kernel δ zero, zero_add] at res
  have ts : t = s := detect res
  subst s
  exact Prod.ext (differences_injective unique (add_right_cancel eq)) rfl

private theorem first_line_detected {M : Type*} [AddCommGroup M]
    (F : TorsionLabels →+ M) (nonzero : F (1,0) ≠ 0) :
    Function.Injective (fun k : ZMod 3 => F (k,0)) := by
  intro k l he
  change F (k,0) = F (l,0) at he
  have ze : F (k-l,0) = 0 := by
    change F ((k,0)-(l,0)) = 0
    rw [map_sub, he, sub_self]
  have caseThree : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = -1 := by decide
  rcases caseThree (k-l) with h | h | h
  · exact sub_eq_zero.mp h
  · rw [h] at ze
    exact (nonzero ze).elim
  · rw [h] at ze
    change F (-(1,0)) = 0 at ze
    exact (nonzero (by simpa only [map_neg, neg_eq_zero] using ze)).elim

/-- Four points in the connecting kernel yield thirteen differences.
The detected line gives thirty-nine rational points. Lagrange raises the
finite-group bound to forty-five since all nine torsion classes are rational. -/
theorem card_at_least_forty_five {J M : Type*} [AddCommGroup J] [AddCommGroup M] [Fintype J]
    {T : TorsionLabels →+ J} {P : Fin 4 → J}
    (unique : PairSumsUnique P) (δ : J →+ M) (zero : ∀ i, δ (P i) = 0)
    (inj : Function.Injective T) (detect : δ (T (1,0)) ≠ 0) : 45 ≤ Fintype.card J := by
  have line := first_line_detected (δ.comp T) detect
  have emb := translated_differences_injective unique δ zero (fun k : ZMod 3 => T (k,0)) line
  have size : Fintype.card (Option (OrderedPair (Fin 4)) × ZMod 3) = 39 := by decide +kernel
  have high : 39 ≤ Fintype.card J := size ▸ Fintype.card_le_of_injective _ emb
  have nine : Fintype.card TorsionLabels = 9 := by decide +kernel
  have div : 9 ∣ Fintype.card J := by
    simpa [Nat.card_eq_fintype_card, nine] using AddSubgroup.card_dvd_of_injective T inj
  omega

/-- If the entire torsion subgroup is detected, the thirteen differences
give thirteen disjoint translates of the nine rational torsion classes. -/
theorem card_at_least_one_hundred_seventeen {J M : Type*}
    [AddCommGroup J] [AddCommGroup M] [Fintype J]
    {T : TorsionLabels →+ J} {P : Fin 4 → J}
    (unique : PairSumsUnique P) (δ : J →+ M) (zero : ∀ i, δ (P i) = 0)
    (detect : Function.Injective (δ.comp T)) : 117 ≤ Fintype.card J := by
  have emb := translated_differences_injective unique δ zero T detect
  have size : Fintype.card (Option (OrderedPair (Fin 4)) × TorsionLabels) = 117 := by decide +kernel
  exact size ▸ Fintype.card_le_of_injective _ emb

#print axioms positive_cube_gap_not_cube
#print axioms conjugate_values
#print axioms conjugate_first_not_cube
#print axioms anti_invariant_square
#print axioms descent_decompositions
#print axioms positive_chart_y
#print axioms branch_differences_cover
#print axioms difference_outside_torsion
#print axioms three_multiple_injective
#print axioms dual_image_three_points
#print axioms card_at_least_twenty_seven
#print axioms differences_injective
#print axioms card_at_least_sixty_three
#print axioms card_at_least_forty_five
#print axioms card_at_least_one_hundred_seventeen

end OMA.SemiMagicCubes.WholeSquareTranslationDescentObstruction
