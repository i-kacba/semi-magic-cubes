import RatioPositiveLifts

/-! A rational norm criterion for two cube differences with prescribed root increments.
The ratio is classified for four distinct positive integral roots as well as rational roots. -/

namespace OMA.SemiMagicCubes.RatioNormConic

/-- Removing the cubic factor from the conic yields a norm of minus three. -/
theorem conic_iff_negative_three {q : ℚ} (hq : 1 < q) :
    (∃ U V : ℚ, 3*(U^2-q*V^2)=q^3-1) ↔ ∃ A B : ℚ, A^2-q*B^2 = -3 := by
  have hq3 : (1:ℚ) < q^3 := by simpa using (pow_lt_pow_left₀ hq (by norm_num) (by decide : 3 ≠ 0))
  have den : 1-q^3 ≠ 0 := by linarith
  constructor
  · rintro ⟨U,V,h⟩
    let f := 3/(1-q^3)
    refine ⟨f*(U-q^2*V), f*(V-q*U), ?_⟩
    have hn : U^2-q*V^2 = -(1-q^3)/3 := by linarith only [h]
    calc
      _ = f^2*((U^2-q*V^2)*(1-q^3)) := by ring
      _ = _ := by rw [hn]; dsimp [f]; field_simp [den]
  · rintro ⟨A,B,h⟩
    refine ⟨(A+q^2*B)/3, (B+q*A)/3, ?_⟩
    calc
      _ = (A^2-q*B^2)*(1-q^3)/3 := by ring
      _ = _ := by rw [h]; ring

theorem negative_three_iff_norm {q : ℚ} (hq : 0 < q) :
    (∃ A B : ℚ, A^2-q*B^2 = -3) ↔ ∃ a b : ℚ, q=a^2+3*b^2 := by
  constructor
  · rintro ⟨A,B,hn⟩
    have hB : B ≠ 0 := by rintro rfl; nlinarith only [hn, sq_nonneg A]
    refine ⟨A/B,1/B,?_⟩
    field_simp
    linarith only [hn]
  · rintro ⟨a,b,h⟩
    by_cases hb : b = 0
    · subst b
      have ha : a≠0 := by rintro rfl; norm_num at h; linarith
      refine ⟨1,2/a,?_⟩
      field_simp
      linarith only [h]
    · refine ⟨a/b,1/b,?_⟩
      field_simp
      linarith only [h]

theorem conic_iff_norm {q : ℚ} (hq : 1 < q) :
    (∃ U V : ℚ, 3*(U^2-q*V^2)=q^3-1) ↔ ∃ a b : ℚ, q=a^2+3*b^2 :=
  (conic_iff_negative_three hq).trans (negative_three_iff_norm (by linarith))

/-- The small root increment has been normalized to one. -/
theorem cube_differences_iff_norm {q : ℚ} (hq : 1 < q) :
    (∃ x y : ℚ, (x+1)^3-x^3 = (y+q)^3-y^3) ↔ ∃ a b : ℚ, q=a^2+3*b^2 := by
  rw [← conic_iff_norm hq]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨2*x+1,2*y+q,by linear_combination 4*h⟩
  · rintro ⟨U,V,h⟩
    exact ⟨(U-1)/2,(V-q)/2,by linear_combination h/4⟩

/-- Any two parallel increments h < k of an actual rectangle have norm ratio k/h. -/
theorem increment_ratio_is_norm {x y h k : ℚ} (hh : 0 < h) (hk : h < k)
    (same : (x+h)^3-x^3=(y+k)^3-y^3) : ∃ a b : ℚ, k/h=a^2+3*b^2 := by
  apply (cube_differences_iff_norm ((one_lt_div hh).mpr hk)).mp
  refine ⟨x/h,y/h,?_⟩
  field_simp
  linear_combination same

/-- A rational number reducing to 2 mod 3 cannot be a norm of the required form.
The numerator and denominator may have any common factors away from 3. -/
theorem residue_two_excluded {M C : ℤ} (hc : (C : ZMod 3) ≠ 0)
    (hm : (M : ZMod 3) = -(C : ZMod 3)) :
    ¬ ∃ a b : ℚ, (M:ℚ)/C = a^2+3*b^2 := by
  rintro ⟨a,b,h⟩
  let A := a.num
  let B : ℤ := a.den
  have hB : (0:ℚ) < B := by dsimp [B]; exact_mod_cast a.den_pos
  have hC : (C:ℚ) ≠ 0 := by
    intro zero
    have : C=0 := by exact_mod_cast zero
    simp [this] at hc
  have cop : IsCoprime A B := Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using a.reduced)
  have prim : (A:ZMod 3) ≠ 0 ∨ (B:ZMod 3) ≠ 0 := by
    by_contra! bad
    have badUnit := cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp bad.1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp bad.2)
    norm_num [Int.isUnit_iff_abs_eq] at badUnit
  let S := M*C*B^2-(C*A)^2
  have tab : ∀ c u v : ZMod 3, c ≠ 0 → (u≠0 ∨ v≠0) → (-c)*c*v^2-(c*u)^2 ≠ 0 := by decide
  have unit : (S:ZMod 3) ≠ 0 := by
    push_cast [S]
    rw [hm]
    exact tab _ _ _ hc prim
  have S0 : (S:ℚ) ≠ 0 := by
    intro zero
    have : S=0 := by exact_mod_cast zero
    simp [this] at unit
  have rat : (A:ℚ)/B = a := a.num_div_den
  rw [← rat] at h
  field_simp [hC,hB.ne'] at h
  have eq : (S:ℚ) = 3*((C:ℚ)*B*b)^2 := by
    push_cast [S]
    linear_combination (C:ℚ)*h
  have arg : (C:ℚ)*B*b ≠ 0 := by
    intro zero
    rw [zero] at eq
    norm_num at eq
    exact S0 (by exact_mod_cast eq)
  have val : padicValRat 3 (S:ℚ) = 0 := by
    have nd : ¬(3:ℤ) ∣ S := fun hd => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd S 3).mpr hd)
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd nd, Nat.cast_zero]
  have self : padicValRat 3 (3:ℚ) = 1 := padicValRat.self (by decide)
  rw [eq, padicValRat.mul (by norm_num) (pow_ne_zero _ arg), self, padicValRat.pow] at val
  omega

/-- A single forbidden residue of the increment ratio rules out a rational rectangle. -/
theorem no_rectangle_residue_two {x y h k : ℚ} {M C : ℤ} (hh : 0 < h) (hk : h < k)
    (ratio : k/h = (M:ℚ)/C) (hc : (C:ZMod 3) ≠ 0) (hm : (M:ZMod 3) = -(C:ZMod 3)) :
    (x+h)^3-x^3 ≠ (y+k)^3-y^3 := by
  intro equal
  have norm := increment_ratio_is_norm hh hk equal
  rw [ratio] at norm
  exact residue_two_excluded hc hm norm

theorem no_double_increment {x y h : ℚ} (hh : 0 < h) :
    (x+h)^3-x^3 ≠ (y+2*h)^3-y^3 := by
  intro same
  obtain ⟨a,b,he⟩ := increment_ratio_is_norm hh (show h<2*h by linarith) same
  have eq : 2*h/h = 2 := by field_simp
  rw [eq] at he
  exact residue_two_excluded (M := 2) (C := 1) (by decide) (by decide) ⟨a,b,by simpa using he⟩

/-- A rational ratio q > 1 occurs in an ordered positive integer rectangle if and only if
q is represented over the rationals by the quadratic form a² + 3b². -/
theorem integral_rectangle_iff_norm {q : ℚ} (hq : 1 < q) :
    (∃ a b c d : ℤ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ a^3+d^3=b^3+c^3 ∧
      ((b-a : ℤ) : ℚ) = q*((d-c : ℤ) : ℚ)) ↔ ∃ u v : ℚ, q=u^2+3*v^2 := by
  constructor
  · rintro ⟨a,b,c,d,_,_,_,hcd,cubes,ratio⟩
    have h : (0:ℚ) < d-c := by exact_mod_cast sub_pos.mpr hcd
    push_cast at ratio
    have hk : (d:ℚ)-c < b-a := by nlinarith only [ratio, mul_pos (sub_pos.mpr hq) h]
    have eq : (c:ℚ)^3 + (b:ℚ)^3 = (d:ℚ)^3 + (a:ℚ)^3 := by exact_mod_cast (by linarith only [cubes] : c^3+b^3 = d^3+a^3)
    have norm := increment_ratio_is_norm (x := (c:ℚ)) (y := (a:ℚ)) h hk
      (by linear_combination -eq)
    rwa [(div_eq_iff h.ne').mpr ratio] at norm
  · intro hn
    exact RatioPositiveLifts.integral_rectangle hq ((conic_iff_norm hq).mpr hn)

/-- For a represented ratio, even the normalized least roots form an infinite set. -/
theorem infinitely_many_normalized_starts {q : ℚ} (hq : 1<q) (hn : ∃ a b : ℚ, q=a^2+3*b^2) :
    Set.Infinite {y : ℚ | 0<y ∧ ∃ x : ℚ, y+q<x ∧ (x+1)^3-x^3=(y+q)^3-y^3} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨x,y,hy,pos,lt,eq⟩ := RatioPositiveLifts.ratio_positive_lifts hq
    ((conic_iff_norm hq).mpr hn) (max B 0) (le_max_right ..)
  exact (not_lt_of_ge (hB (show y ∈ _ from ⟨pos,x,lt,eq⟩))) ((le_max_left B 0).trans_lt hy)

theorem ratio_seven_example : (9:ℤ)^3+34^3=16^3+33^3 ∧
    (16:ℤ)-9 = 7*(34-33) := by decide

#print axioms integral_rectangle_iff_norm
#print axioms infinitely_many_normalized_starts
#print axioms ratio_seven_example
#print axioms residue_two_excluded
#print axioms no_double_increment
#print axioms no_rectangle_residue_two
#print axioms conic_iff_negative_three
#print axioms negative_three_iff_norm
#print axioms cube_differences_iff_norm
#print axioms increment_ratio_is_norm

end OMA.SemiMagicCubes.RatioNormConic
