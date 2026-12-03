import Mathlib

/-! Prime support in the six spectral cards and the Kummer equations at
fixed directions of the two gap triples. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralSupport

def pairSum {R : Type*} [CommRing R] (x y z : R) : R := x*y+x*z+y*z

def gapNorm {R : Type*} [CommRing R] (a b : R) : R := a^2+a*b+b^2

theorem centered_pairSum {R : Type*} [CommRing R] (x y z : R) :
    3 * pairSum x y z = (x+y+z)^2 - gapNorm (y-x) (z-y) := by
  unfold pairSum gapNorm
  ring

theorem scaled_gap_relation {R : Type*} [CommRing R]
    {x y z X Y Z a b c d G H : R} (sum : x+y+z = X+Y+Z)
    (ab : y-x = G*a) (bc : z-y = G*b) (cd : Y-X = H*c) (de : Z-Y = H*d) :
    3 * (pairSum x y z - pairSum X Y Z) = H^2 * gapNorm c d - G^2 * gapNorm a b := by
  calc
    _ = gapNorm (Y-X) (Z-Y) - gapNorm (y-x) (z-y) := by
      linear_combination centered_pairSum x y z - centered_pairSum X Y Z +
        (x+y+z+X+Y+Z)*sum
    _ = _ := by rw [ab, bc, cd, de]; unfold gapNorm; ring

def TwoOf (A B C : Prop) : Prop := (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)

theorem two_gap_units {R : Type*} [AddGroup R] {a b : R} (primitive : a ≠ 0 ∨ b ≠ 0) :
    TwoOf (a ≠ 0) (b ≠ 0) (a+b ≠ 0) := by
  by_cases ha : a = 0
  · have hb := primitive.resolve_left (not_not_intro ha)
    exact Or.inr (Or.inr ⟨hb, by simpa [ha] using hb⟩)
  · by_cases hb : b = 0
    · exact Or.inr (Or.inl ⟨ha, by simpa [hb] using ha⟩)
    · exact Or.inl ⟨ha, hb⟩

theorem gapNorm_unit {F : Type*} [Field F] {a b : F} (primitive : a ≠ 0 ∨ b ≠ 0)
    (collision : a = 0 ∨ b = 0 ∨ a+b = 0) : gapNorm a b ≠ 0 := by
  rcases collision with ha | hb | hab
  · have hb := primitive.resolve_left (not_not_intro ha)
    simpa [gapNorm, ha] using pow_ne_zero 2 hb
  · have ha := primitive.resolve_right (not_not_intro hb)
    simpa [gapNorm, hb] using pow_ne_zero 2 ha
  · have hb : b = -a := by linear_combination hab
    have ha : a ≠ 0 := by
      intro ha
      rcases primitive with h | h
      · exact h ha
      · exact h (by simp [hb, ha])
    rw [hb, show gapNorm a (-a) = a^2 by unfold gapNorm; ring]
    exact pow_ne_zero 2 ha

private theorem cancel_prime_power {p : ℤ} {k : ℕ} {u : ℤ} (hp : p ≠ 0)
    (h : p^(k+1) ∣ p^k*u) : p ∣ u := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero k hp) ?_⟩
  simpa only [pow_succ, mul_assoc] using hz

/-- A prime in a primitive gap on the first side bounds the minimum depth
on the second side once the first side has excess invariant depth. -/
theorem opposite_minimum {p : ℤ} {g h : ℕ} {j u v : ℤ}
    (hp : p ≠ 0) (hu : ¬ p ∣ u) (hj : p^(2*g+1) ∣ j)
    (relation : 3*j = p^(2*h)*v - p^(2*g)*u) : h ≤ g := by
  by_contra! less
  have hl : 2*g+1 ≤ 2*h := by omega
  have hdiv : p^(2*g+1) ∣ p^(2*h)*v :=
    dvd_mul_of_dvd_left (pow_dvd_pow p hl) v
  have hthree : p^(2*g+1) ∣ 3*j := dvd_mul_of_dvd_right hj 3
  have eq : p^(2*h)*v - 3*j = p^(2*g)*u := by linear_combination -relation
  exact hu (cancel_prime_power hp (eq ▸ dvd_sub hdiv hthree))

def spectral (j d : ℤ) : ℚ := (4*(j : ℚ)) / (d : ℚ)^2

def NumeratorAt (p : ℕ) (j d : ℤ) : Prop :=
  d ≠ 0 ∧ (p : ℤ) ∣ (spectral j d).num

theorem spectral_sign (j d : ℤ) : spectral (-j) d = -(spectral j d) := by
  simp [spectral, mul_neg, neg_div]

theorem numeratorAt_sign (p : ℕ) (j d : ℤ) : NumeratorAt p (-j) d ↔ NumeratorAt p j d := by
  simp [NumeratorAt, spectral_sign]

private theorem integer_depth {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) : padicValRat p (a : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).2 ha)]
  rfl

private theorem scaled_depth {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (g : ℕ) (ha : a ≠ 0) :
    padicValRat p (((p : ℤ)^g*a : ℤ) : ℚ) = g + padicValRat p (a : ℚ) := by
  push_cast
  rw [padicValRat.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    (by exact_mod_cast ha), padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]

private theorem spectral_depth {p : ℕ} [Fact p.Prime] {j d : ℤ} (hj : j ≠ 0) (hd : d ≠ 0)
    (h4 : (4 : ZMod p) ≠ 0) :
    padicValRat p (spectral j d) = padicValRat p (j : ℚ) - 2*padicValRat p (d : ℚ) := by
  have h4v : padicValRat p (4 : ℚ) = 0 := by
    simpa using integer_depth (a := 4) (by exact_mod_cast h4)
  have jnz : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have dnz : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [spectral, padicValRat.div (mul_ne_zero (by norm_num) jnz) (pow_ne_zero _ dnz),
    padicValRat.mul (by norm_num) jnz, h4v, zero_add, padicValRat.pow]
  norm_num

private theorem num_dvd_of_depth {p : ℕ} [Fact p.Prime] {q : ℚ}
    (h : 0 < padicValRat p q) : (p : ℤ) ∣ q.num := by
  by_contra hd
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hd] at h
  omega

private theorem depth_nonneg_of_den {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ p ∣ q.den) :
    0 ≤ padicValRat p q := by
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd h]
  omega

private theorem two_numerators {p : ℕ} [hp : Fact p.Prime] {j a b : ℤ} {g : ℕ}
    (hj : j ≠ 0) (h4 : (4 : ZMod p) ≠ 0) (higher : 2*(g : ℤ) < padicValRat p (j : ℚ))
    (primitive : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0) :
    TwoOf (NumeratorAt p j ((p : ℤ)^g*a))
      (NumeratorAt p j ((p : ℤ)^g*b)) (NumeratorAt p j ((p : ℤ)^g*(a+b))) := by
  have one (x : ℤ) (hx : (x : ZMod p) ≠ 0) :
      NumeratorAt p j ((p : ℤ)^g*x) := by
    have xnz : x ≠ 0 := by intro h; simp [h] at hx
    have dnz := mul_ne_zero (pow_ne_zero g (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)) xnz
    refine ⟨dnz, ?_⟩
    apply num_dvd_of_depth
    rw [spectral_depth hj dnz h4, scaled_depth g xnz, integer_depth hx, add_zero]
    omega
  have disj := two_gap_units primitive
  simp only [← Int.cast_add] at disj
  rcases disj with ⟨ha, hb⟩ | ⟨ha, hab⟩ | ⟨hb, hab⟩
  · exact Or.inl ⟨one a ha, one b hb⟩
  · exact Or.inr (Or.inl ⟨one a ha, one (a+b) hab⟩)
  · exact Or.inr (Or.inr ⟨one b hb, one (a+b) hab⟩)

/-- At an odd prime dividing a nonzero primitive gap, a unit denominator
on that card forces the prime to divide two reduced numerators on each side.
The gap scales are the largest common powers of the prime on each side. -/
theorem common_numerator_support {p : ℕ} [hp : Fact p.Prime]
    {j a b c d x : ℤ} {g h : ℕ} (hj : j ≠ 0) (h4 : (4 : ZMod p) ≠ 0)
    (ab : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0)
    (cd : (c : ZMod p) ≠ 0 ∨ (d : ZMod p) ≠ 0)
    (relation : 3*j = (p : ℤ)^(2*h)*gapNorm c d - (p : ℤ)^(2*g)*gapNorm a b)
    (card : x = a ∨ x = b ∨ x = a+b) (hx : x ≠ 0)
    (divides : (p : ℤ) ∣ x) (den : ¬ p ∣ (spectral j ((p : ℤ)^g*x)).den) :
    TwoOf (NumeratorAt p j ((p : ℤ)^g*a))
      (NumeratorAt p j ((p : ℤ)^g*b)) (NumeratorAt p j ((p : ℤ)^g*(a+b))) ∧
    TwoOf (NumeratorAt p (-j) ((p : ℤ)^h*c))
      (NumeratorAt p (-j) ((p : ℤ)^h*d)) (NumeratorAt p (-j) ((p : ℤ)^h*(c+d))) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have vx : 1 ≤ padicValInt p x := by
    rcases (padicValInt_dvd_iff (p := p) 1 x).mp (by simpa using divides) with z | z
    · exact (hx z).elim
    · exact z
  have v := depth_nonneg_of_den den
  rw [spectral_depth hj (mul_ne_zero (pow_ne_zero _ hp0) hx) h4, scaled_depth g hx,
    padicValRat.of_int (z := x)] at v
  have higher : 2*(g : ℤ) < padicValRat p (j : ℚ) := by omega
  have ji : (p : ℤ)^(2*g+1) ∣ j := by
    apply (padicValInt_dvd_iff (p := p) _ _).mpr
    rw [padicValRat.of_int] at higher
    right
    omega
  have hxmod := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).2 divides
  have collision : (a : ZMod p) = 0 ∨ (b : ZMod p) = 0 ∨ (a : ZMod p)+(b : ZMod p) = 0 := by
    rcases card with rfl | rfl | rfl
    · exact Or.inl hxmod
    · exact Or.inr (Or.inl hxmod)
    · exact Or.inr (Or.inr (by simpa using hxmod))
  have unorm := gapNorm_unit ab collision
  have hnorm : ¬ (p : ℤ) ∣ gapNorm a b := by
    intro hd
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (gapNorm a b) p).2 hd
    exact unorm (by unfold gapNorm at hc ⊢; push_cast at hc; exact hc)
  have le := opposite_minimum hp0 hnorm ji relation
  exact ⟨two_numerators hj h4 higher ab,
    by simpa only [numeratorAt_sign] using (two_numerators hj h4 (by omega : 2*(h : ℤ) <
      padicValRat p (j : ℚ)) cd)⟩

/-- Evaluation at level one in two cards with unit gaps compares their
squares. The alternative corresponding to the third gap is excluded. -/
theorem other_linear_gap {F : Type*} [Field F] {a b n : F}
    (a0 : a ≠ 0) (b0 : b ≠ 0) (ab0 : a+b ≠ 0) :
    (a^2 = n ∧ b^2 = n → a=b) ∧
    (a^2 = n ∧ (a+b)^2 = n → 2*a+b=0) ∧
    (b^2 = n ∧ (a+b)^2 = n → a+2*b=0) := by
  constructor
  · rintro ⟨ha,hb⟩
    have z : (a-b)*(a+b)=0 := by linear_combination ha-hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right ab0)
  constructor
  · rintro ⟨ha,hb⟩
    have z : b*(2*a+b)=0 := by linear_combination hb-ha
    exact (mul_eq_zero.mp z).resolve_left b0
  · rintro ⟨ha,hb⟩
    have z : a*(a+2*b)=0 := by linear_combination hb-ha
    exact (mul_eq_zero.mp z).resolve_left a0

theorem three_shifted_numerators {F : Type*} [Field F] {a b n : F}
    (a0 : a ≠ 0) (b0 : b ≠ 0) (ab0 : a+b ≠ 0)
    (ha : a^2 = n) (hb : b^2 = n) (hab : (a+b)^2 = n) : (3 : F) = 0 := by
  have lin := other_linear_gap (n := n) a0 b0 ab0
  apply (mul_eq_zero.mp (show (3 : F)*a=0 by
    linear_combination (lin.2.1 ⟨ha,hab⟩) + (lin.1 ⟨ha,hb⟩))).resolve_right a0

theorem two_card_common_depth {u a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (primitive : a=0 ∨ b=0) :
    min (u+2*b) (u+2*a) = u := by
  rcases primitive with h | h <;> omega

theorem three_card_common_depth {w a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (primitive : a=0 ∨ b=0) :
    min (w+2*(b+c)) (w+2*(a+c)) = w+2*c := by
  rcases primitive with h | h <;> omega

theorem integral_of_three_cards {w a b c : ℤ} (primitive : TwoOf (a=0) (b=0) (c=0))
    (ha : 0 ≤ w+2*(b+c)) (hb : 0 ≤ w+2*(a+c)) (hc : 0 ≤ w+2*(a+b)) : 0 ≤ w := by
  rcases primitive with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

theorem centered_product {R : Type*} [CommRing R] {a b c x y z m t : R}
    (ha : a+b+c=0) (hx : x+y+z=0)
    (hp : (m+a)*(m+b)*(m+c)=(m+x*t)*(m+y*t)*(m+z*t)) :
    (pairSum a b c-pairSum x y z*t^2)*m = x*y*z*t^3-a*b*c := by
  unfold pairSum
  linear_combination hp - m^2*ha + (m^2*t)*hx

theorem centered_recovery {F : Type*} [Field F] {a b c x y z m t : F}
    (ha : a+b+c=0) (hx : x+y+z=0)
    (hp : (m+a)*(m+b)*(m+c)=(m+x*t)*(m+y*t)*(m+z*t))
    (hD : pairSum a b c-pairSum x y z*t^2 ≠ 0) :
    m = (x*y*z*t^3-a*b*c)/(pairSum a b c-pairSum x y z*t^2) := by
  apply (eq_div_iff hD).mpr
  rw [mul_comm]
  exact centered_product ha hx hp

theorem scaled_invariant {R : Type*} [CommRing R] {a b c x y z M scale t : R}
    (ha : a+b+c=0) (hx : x+y+z=0) :
    pairSum (M+scale*a) (M+scale*b) (M+scale*c) -
        pairSum (M+scale*(x*t)) (M+scale*(y*t)) (M+scale*(z*t)) =
      scale^2*(pairSum a b c-pairSum x y z*t^2) := by
  unfold pairSum
  linear_combination (2*M*scale)*ha - (2*M*scale*t)*hx

/-- Both row and column factors are evaluations of the centred cubics. -/
theorem centered_evaluations {R : Type*} [CommRing R] {a b c x y z m t : R}
    (ha : a+b+c=0) (hx : x+y+z=0)
    (hp : (m+a)*(m+b)*(m+c)=(m+x*t)*(m+y*t)*(m+z*t)) :
    (pairSum a b c-pairSum x y z*t^2)*(m+a) = (x*t-a)*(y*t-a)*(z*t-a) ∧
    (pairSum a b c-pairSum x y z*t^2)*(m+x*t) = (x*t-a)*(x*t-b)*(x*t-c) := by
  have h := centered_product ha hx hp
  unfold pairSum at h ⊢
  constructor
  · linear_combination h + a^2*ha - a^2*t*hx
  · linear_combination h + (x*t)^2*ha - x^2*t^3*hx

theorem row_ratio_cube {F : Type*} [Field F] {a b c x y z m t u v scale : F}
    (ha : a+b+c=0) (hx : x+y+z=0)
    (hp : (m+a)*(m+b)*(m+c)=(m+x*t)*(m+y*t)*(m+z*t))
    (hu : u^3=scale*(m+a)) (hv : v^3=scale*(m+b))
    (hD : pairSum a b c-pairSum x y z*t^2 ≠ 0) (vnz : v ≠ 0) :
    (u/v)^3 = ((x*t-a)*(y*t-a)*(z*t-a))/((x*t-b)*(y*t-b)*(z*t-b)) := by
  have ha' := (centered_evaluations ha hx hp).1
  have hp' : (m+b)*(m+a)*(m+c)=(m+x*t)*(m+y*t)*(m+z*t) := by
    rw [mul_comm (m+b) (m+a)]
    exact hp
  have hb' := (centered_evaluations (a := b) (b := a) (c := c) (by linear_combination ha)
    hx hp').1
  have hb'' : pairSum b a c = pairSum a b c := by unfold pairSum; ring
  rw [hb''] at hb'
  have hmb : m+b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact pow_ne_zero 3 vnz hv
  rw [div_pow, ← ha', ← hb']
  apply (div_eq_div_iff (pow_ne_zero 3 vnz) (mul_ne_zero hD hmb)).mpr
  rw [hu, hv]
  ring

/-- A positive row ratio less than one can only use the ordered positive
pair among three coefficients with signs +,+,−. -/
theorem unique_ordered_match {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u v x y z s t : F} (hu : 0 < u) (huv : u < v)
    (hx : 0 < x) (hxy : x < y) (hz : z < 0)
    (hs : s=x ∨ s=y ∨ s=z) (ht : t=x ∨ t=y ∨ t=z)
    (match_eq : u*t=v*s) : s=x ∧ t=y := by
  have hv := hu.trans huv
  have hy := hx.trans hxy
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
  · nlinarith [mul_lt_mul_of_pos_right huv hx]
  · exact ⟨rfl,rfl⟩
  · linarith [mul_neg_of_pos_of_neg hu hz, mul_pos hv hx]
  · nlinarith [mul_lt_mul_of_pos_left hxy hu, mul_lt_mul_of_pos_right huv hy]
  · nlinarith [mul_lt_mul_of_pos_right huv hy]
  · linarith [mul_neg_of_pos_of_neg hu hz, mul_pos hv hy]
  · linarith [mul_pos hu hx, mul_neg_of_pos_of_neg hv hz]
  · linarith [mul_pos hu hy, mul_neg_of_pos_of_neg hv hz]
  · nlinarith [mul_lt_mul_of_neg_right huv hz]

#print axioms centered_pairSum
#print axioms scaled_gap_relation
#print axioms two_gap_units
#print axioms gapNorm_unit
#print axioms opposite_minimum
#print axioms spectral_sign
#print axioms numeratorAt_sign
#print axioms common_numerator_support
#print axioms other_linear_gap
#print axioms three_shifted_numerators
#print axioms two_card_common_depth
#print axioms three_card_common_depth
#print axioms integral_of_three_cards
#print axioms centered_product
#print axioms centered_recovery
#print axioms scaled_invariant
#print axioms centered_evaluations
#print axioms row_ratio_cube
#print axioms unique_ordered_match

end OMA.SemiMagicCubes.WholeSquareSpectralSupport
