import Mathlib

/-! A joint test for the two ratios of opposite root increments in a cube rectangle. -/

namespace OMA.SemiMagicCubes.PairedRatios

/-- The two named columns and the two named rows are ordered, but b can lie on either side of c. -/
def Occurs (q r : ℚ) : Prop :=
  ∃ a b c d : ℚ, 0<a ∧ a<b ∧ a<c ∧ b<d ∧ c<d ∧ b≠c ∧
    a^3+d^3=b^3+c^3 ∧ b-a=q*(d-c) ∧ c-a=r*(d-b)

/-- Length of the shorter horizontal or vertical edge when the mixed difference is one. -/
def short (q : ℚ) := 1/(q-1)

def Normalized (A h k : ℚ) : Prop :=
  A^3+(A+h+k+1)^3=(A+h+1)^3+(A+k+1)^3

theorem chart_identity (A h k : ℚ) : Normalized A h k ↔
    1+3*(2*A+1-2*h*k)^2=12*h*(h+1)*k*(k+1) := by
  unfold Normalized
  constructor <;> intro eq
  · linear_combination -4*eq
  · linear_combination -eq/4

theorem occurs_iff_normalized {q r : ℚ} (hq : 1<q) (hr : 1<r) :
    Occurs q r ↔ short q ≠ short r ∧ ∃ A : ℚ, 0<A ∧ Normalized A (short q) (short r) := by
  have sq : 0 < short q := div_pos (by norm_num) (sub_pos.mpr hq)
  have sr : 0 < short r := div_pos (by norm_num) (sub_pos.mpr hr)
  have eqQ : (q-1)*short q=1 := by unfold short; field_simp [(sub_pos.mpr hq).ne']
  have eqR : (r-1)*short r=1 := by unfold short; field_simp [(sub_pos.mpr hr).ne']
  constructor
  · rintro ⟨a,b,c,d,ha,_,_,hbd,hcd,hbc,cub,h1,h2⟩
    let m := b+c-a-d
    have hm : 0 < m := by dsimp [m]; nlinarith only [h1,mul_pos (sub_pos.mpr hq) (sub_pos.mpr hcd)]
    have mh : m*short q=d-c := by
      have e : m=(q-1)*(d-c) := by dsimp [m]; linarith only [h1]
      rw [e]; linear_combination (d-c)*eqQ
    have mk : m*short r=d-b := by
      have e : m=(r-1)*(d-b) := by dsimp [m]; linarith only [h2]
      rw [e]; linear_combination (d-b)*eqR
    have diff : short q ≠ short r := by rintro e; rw [e] at mh; exact hbc (by linarith)
    let A := a/m
    have a' : m*A=a := by dsimp [A]; field_simp
    have b' : m*(A+short q+1)=b := by dsimp [m] at *; linarith only [a',mh]
    have c' : m*(A+short r+1)=c := by dsimp [m] at *; linarith only [a',mk]
    have d' : m*(A+short q+short r+1)=d := by dsimp [m] at *; linarith only [a',mh,mk]
    refine ⟨diff,A,div_pos ha hm,?_⟩
    have h := cub
    rw [← a',← b',← c',← d'] at h
    simp only [mul_pow] at h
    unfold Normalized
    exact (mul_left_cancel₀ (pow_ne_zero 3 hm.ne')) (by linear_combination h)
  · rintro ⟨diff,A,hA,cub⟩
    refine ⟨A,A+short q+1,A+short r+1,A+short q+short r+1,hA,by linarith,by linarith,
      by linarith,by linarith,fun e => diff (by linarith),cub,?_,?_⟩
    · linear_combination -eqQ
    · linear_combination -eqR

/-- Rational square and sign test, exact in both directions. -/
theorem occurs_iff_square {q r : ℚ} (hq : 1<q) (hr : 1<r) :
    let h := short q
    let k := short r
    Occurs q r ↔ h ≠ k ∧ ∃ z : ℚ, 1+3*z^2=12*h*(h+1)*k*(k+1) ∧ 1 < z+2*h*k := by
  dsimp only
  rw [occurs_iff_normalized hq hr]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨A,hA,cub⟩
    exact ⟨_, (chart_identity ..).mp cub, by linarith only [hA]⟩
  · rintro ⟨z,he,hs⟩
    refine ⟨(z+2*short q*short r-1)/2,by linarith only [hs], (chart_identity ..).mpr ?_⟩
    linear_combination he

/-- Clearing both increment ratios gives a ternary quadratic equation over the rationals. -/
theorem cleared_square {M N P T : ℤ} (hN : N ≠ 0) (hT : T ≠ 0)
    (hq : 1 < (M:ℚ)/N) (hr : 1 < (P:ℚ)/T) (occ : Occurs ((M:ℚ)/N) ((P:ℚ)/T)) :
    ∃ w : ℚ, 3*w^2 = ((12*M*N*P*T-(M-N)^2*(P-T)^2 : ℤ) : ℚ) := by
  obtain ⟨_,z,he,_⟩ := (occurs_iff_square hq hr).mp occ
  have frac {a b : ℚ} (hb : b ≠ 0) (hab : 1<a/b) :
      short (a/b) = b/(a-b) ∧ short (a/b)+1 = a/(a-b) ∧ a-b ≠ 0 := by
    have hd : a-b ≠ 0 := by
      intro eq
      rw [sub_eq_zero.mp eq, div_self hb] at hab
      exact (lt_irrefl _ hab)
    unfold short
    field_simp [hb,hd]
    grind
  obtain ⟨hs,hs1,hMN⟩ := frac (by exact_mod_cast hN) hq
  obtain ⟨ht,ht1,hPT⟩ := frac (by exact_mod_cast hT) hr
  rw [hs1,ht1,hs,ht] at he
  refine ⟨z*((M:ℚ)-N)*(P-T),?_⟩
  push_cast
  field_simp [hMN,hPT] at he
  linear_combination he

/-- In at least one direction the reduced numerator and denominator agree modulo three. -/
theorem one_ratio_congruent_mod_three {M N P T : ℤ} (hN : N ≠ 0) (hT : T ≠ 0)
    (hq : 1 < (M:ℚ)/N) (hr : 1 < (P:ℚ)/T) (occ : Occurs ((M:ℚ)/N) ((P:ℚ)/T)) :
    (3:ℤ) ∣ M-N ∨ (3:ℤ) ∣ P-T := by
  by_contra! bad
  obtain ⟨w,he⟩ := cleared_square hN hT hq hr occ
  let S := 12*M*N*P*T-(M-N)^2*(P-T)^2
  have ne₁ : ((M-N:ℤ):ZMod 3) ≠ 0 := fun h => bad.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have ne₂ : ((P-T:ℤ):ZMod 3) ≠ 0 := fun h => bad.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have unit : (S:ZMod 3)≠0 := by
    push_cast [S] at ne₁ ne₂ ⊢
    have zero : (12:ZMod 3)=0 := by decide
    simp only [zero,zero_mul,zero_sub,neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ ne₁) (pow_ne_zero _ ne₂)
  have nd : ¬(3:ℤ) ∣ S := fun hd => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
  have vs : padicValRat 3 (S:ℚ)=0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero]
  change 3*w^2=(S:ℚ) at he
  have hw : w ≠ 0 := by
    rintro rfl
    norm_num at he
    have zero : S = 0 := by exact_mod_cast he.symm
    simp [zero] at unit
  have self : padicValRat 3 (3:ℚ) = 1 := padicValRat.self (by decide)
  rw [← he,padicValRat.mul (by norm_num) (pow_ne_zero _ hw),padicValRat.pow,
    self] at vs
  omega

/-- The cleared discriminant, multiplied by three, must be an integer square. -/
theorem integer_square {M N P T : ℤ} (hN : N ≠ 0) (hT : T ≠ 0)
    (hq : 1 < (M:ℚ)/N) (hr : 1 < (P:ℚ)/T) (occ : Occurs ((M:ℚ)/N) ((P:ℚ)/T)) :
    IsSquare (3*(12*M*N*P*T-(M-N)^2*(P-T)^2)) := by
  obtain ⟨w,hw⟩ := cleared_square hN hT hq hr occ
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨3*w,?_⟩
  push_cast at hw ⊢
  linear_combination -3*hw

/-- The two reduced ratios cannot both have numerator and denominator of opposite parity. -/
theorem one_ratio_congruent_mod_two {M N P T : ℤ} (hN : N ≠ 0) (hT : T ≠ 0)
    (hq : 1 < (M:ℚ)/N) (hr : 1 < (P:ℚ)/T) (occ : Occurs ((M:ℚ)/N) ((P:ℚ)/T)) :
    (2:ℤ) ∣ M-N ∨ (2:ℤ) ∣ P-T := by
  by_contra! bad
  obtain ⟨w,hw⟩ := integer_square hN hT hq hr occ
  have tab : ∀ a b c d : ZMod 8, let red := ZMod.castHom (by decide : 2∣8) (ZMod 2)
      red (a-b)≠0 → red (c-d)≠0 → 3*(12*a*b*c*d-(a-b)^2*(c-d)^2)=5 := by decide +kernel
  have t := tab (M:ZMod 8) (N:ZMod 8) (P:ZMod 8) (T:ZMod 8)
  simp only [map_sub,map_intCast] at t
  have get {A B : ℤ} (h : ¬(2:ℤ)∣A-B) : (A:ZMod 2)-B≠0 := by
    rw [← Int.cast_sub]
    exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have e := congrArg (fun x : ℤ => (x:ZMod 8)) hw
  push_cast at e
  have badSq : ∀ x : ZMod 8, x*x ≠ 5 := by decide
  exact badSq w (e.symm.trans (t (get bad.1) (get bad.2)))

theorem taxicab_example : Occurs 4 3 := by
  refine ⟨1,9,10,12,?_⟩
  norm_num

theorem incompatible_example : ¬ Occurs 3 (4/3) := by
  intro h
  have k := one_ratio_congruent_mod_three (M := 3) (N := 1) (P := 4) (T := 3)
    (by decide) (by decide) (by norm_num) (by norm_num) (by simpa using h)
  norm_num at k

/-- Each of the two incompatible ratios does occur separately. -/
theorem individual_examples :
    (1:ℤ)^3+12^3=9^3+10^3 ∧ (10:ℤ)-1=3*(12-9) ∧
    (285:ℤ)^3+352^3=309^3+334^3 ∧ 3*((309:ℤ)-285)=4*(352-334) := by decide

#print axioms cleared_square
#print axioms one_ratio_congruent_mod_three
#print axioms incompatible_example
#print axioms taxicab_example
#print axioms integer_square
#print axioms one_ratio_congruent_mod_two
#print axioms individual_examples
#print axioms occurs_iff_normalized
#print axioms occurs_iff_square

end OMA.SemiMagicCubes.PairedRatios
