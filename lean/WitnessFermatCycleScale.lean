import WitnessFermatCycleInert

/-! Least common denominator formulation for the anchored square. -/

namespace OMA.WitnessFermatCycle

def anchorScale : ℕ := 9979560

theorem anchor_denominator : (4381019 / (anchorScale : ℚ)).den = anchorScale := by decide +kernel

def normalized (k x : ℕ) : ℚ := (x : ℚ) / ((k * anchorScale : ℕ) : ℚ)

/-- The first five roots have common denominator `anchorScale`.
The four remaining roots determine the least common denominator with that baseline. -/
def leastScale (k e f h i : ℕ) : ℕ :=
  anchorScale.lcm ((normalized k e).den.lcm
    ((normalized k f).den.lcm ((normalized k h).den.lcm (normalized k i).den)))

private theorem den_of_cancel {p l x : ℕ} (hp : 0 < p) (hl : 0 < l) (hx : p ∣ x) :
    (normalized (p*l) x).den ∣ l * anchorScale := by
  obtain ⟨v,rfl⟩ := hx
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlQ : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  have hL : (anchorScale : ℚ) ≠ 0 := by norm_num [anchorScale]
  have hEq : normalized (p*l) (p*v) = (v : ℚ) / (l * anchorScale : ℕ) := by
    unfold normalized
    push_cast
    field_simp
  rw [hEq]
  have hD := Rat.den_dvd (v : ℤ) ((l * anchorScale : ℕ) : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hD
  exact_mod_cast hD

/-- A prime dividing the extra multiplier cannot divide all four unmarked roots.
Otherwise the least common denominator would be smaller. -/
theorem leastScale_primitive {k e f h i : ℕ} (hk : 0 < k)
    (hmin : leastScale k e f h i = k*anchorScale) :
    ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p ∣ e ∧ p ∣ f ∧ p ∣ h ∧ p ∣ i) := by
  intro p hp hpk hall
  obtain ⟨l,rfl⟩ := hpk
  have hl : 0 < l := by
    by_contra! h
    have : l=0 := by omega
    simp [this] at hk
  have hd : leastScale (p*l) e f h i ∣ l*anchorScale := by
    unfold leastScale
    exact Nat.lcm_dvd (dvd_mul_left _ _) (Nat.lcm_dvd (den_of_cancel hp.pos hl hall.1)
      (Nat.lcm_dvd (den_of_cancel hp.pos hl hall.2.1)
        (Nat.lcm_dvd (den_of_cancel hp.pos hl hall.2.2.1) (den_of_cancel hp.pos hl hall.2.2.2))))
  rw [hmin] at hd
  have hL : 0 < l * anchorScale := by unfold anchorScale; positivity
  have hlt : l*anchorScale < (p*l)*anchorScale := by
    rw [Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hL
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hL hd)

/-- The anchored square is impossible whenever its least common denominator differs from
`anchorScale` by a multiplier supported only on primes congruent to `2 mod 3`. -/
theorem anchored_inert_least {k e f h i : ℕ} (hk : 0 < k) (hinert : InertSupport k)
    (hmin : leastScale k e f h i = k*anchorScale) : ¬ Anchored k e f h i :=
  anchored_inert_exclusion hk hinert (leastScale_primitive hk hmin)

/-- Four elements of a field in one cube fiber necessarily contain an equal pair. -/
theorem four_same_cube {K : Type*} [Field K] (a b c d : K)
    (hb : b^3=a^3) (hc : c^3=a^3) (hd : d^3=a^3) :
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by
  by_contra! h
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have aux (x : K) (hX : x^3 = a^3) (hNe : a ≠ x) : a^2+a*x+x^2=0 := by
    have he : (a-x)*(a^2+a*x+x^2)=0 := by linear_combination -hX
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hNe)
  have h1 : (b-c)*(a+b+c)=0 := by linear_combination aux b hb hab - aux c hc hac
  have h2 : (b-d)*(a+b+d)=0 := by linear_combination aux b hb hab - aux d hd had
  have h3 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hbc)
  have h4 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hbd)
  exact hcd (by linear_combination h3-h4)

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.anchor_denominator
#print axioms OMA.WitnessFermatCycle.leastScale_primitive
#print axioms OMA.WitnessFermatCycle.anchored_inert_least
#print axioms OMA.WitnessFermatCycle.four_same_cube
