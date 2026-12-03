import WholeSquareSixShiftBands
import ExclusiveDiagonalHeightArith

/-! Exact height constants for the Mordell curve Y² = X³ + 9. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftDuplication

open ExclusiveDiagonalHeight (H H_frac one_le_H)

def F {R : Type*} [CommRing R] (a b : R) := a*(a^3-72*b^3)
def G {R : Type*} [CommRing R] (a b : R) := 4*b*(a^3+9*b^3)

theorem at_eight : ∀ a b : ZMod 8, F a b=0 → G a b=0 → 4*a=0 ∧ 4*b=0 := by decide
theorem at_twentyseven : ∀ a b : ZMod 27, F a b=0 → G a b=0 → 9*a=0 ∧ 9*b=0 := by decide +kernel

theorem away {R : Type*} [Field R] {a b : R} (cop : IsCoprime a b) (six : (6:R)≠0)
    (f : F a b=0) (g : G a b=0) : False := by
  have two : (2:R)≠0 := fun h => six (by linear_combination 3*h)
  have three : (3:R)≠0 := fun h => six (by linear_combination 2*h)
  have four : (4:R)≠0 := by simpa only [show (4:R)=2*2 by ring] using mul_ne_zero two two
  obtain ⟨u,v,bez⟩ := cop
  have bn : b≠0 := by
    rintro rfl
    simp [F] at f
    simp [f] at bez
  unfold G at g
  have rhs := (mul_eq_zero.mp g).resolve_left (mul_ne_zero four bn)
  have nz : (9:R)*b^3≠0 := mul_ne_zero (by simpa only [show (9:R)=3^2 by ring] using pow_ne_zero 2 three) (pow_ne_zero 3 bn)
  rcases mul_eq_zero.mp f with az|other
  · rw [az] at rhs; exact nz (by simpa using rhs)
  · apply nz
    apply mul_left_cancel₀ (show (9:R)≠0 from fun e => nz (by rw [e,zero_mul]))
    linear_combination rhs-other

theorem common_divisor {a b : ℤ} (cop : IsCoprime a b) {k : ℕ}
    (fa : (k:ℤ)∣F a b) (gb : (k:ℤ)∣G a b) : k∣36 := by
  have red (m : ℕ) (h : m∣k) :
      F (a:ZMod m) b=0 ∧ G (a:ZMod m) b=0 := by
    have div : (m:ℤ)∣k := by exact_mod_cast h
    have f := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (div.trans fa)
    have g := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (div.trans gb)
    simpa [F,G] using And.intro f g
  have scalar {m : ℕ} (d : ZMod m) (dn : d≠0) (kill : d*(a:ZMod m)=0 ∧ d*(b:ZMod m)=0) : False := by
    obtain ⟨u,v,cert⟩ := cop.map (Int.castRingHom (ZMod m))
    apply dn
    change u*(a:ZMod m)+v*b=1 at cert
    linear_combination -d*cert+u*kill.1+v*kill.2
  have eight : ¬8∣k := by
    intro h
    exact scalar 4 (by decide) (at_eight _ _ (red 8 h).1 (red 8 h).2)
  have twentyseven : ¬27∣k := by
    intro h
    exact scalar 9 (by decide) (at_twentyseven _ _ (red 27 h).1 (red 27 h).2)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p n hp hd
  by_cases zero : n=0
  · simp [zero]
  have pd := (dvd_pow_self p zero).trans hd
  let _ : Fact p.Prime := ⟨hp⟩
  have six : p∣6 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    by_contra ne
    exact away (cop.map (Int.castRingHom (ZMod p))) ne (red p pd).1 (red p pd).2
  rcases hp.dvd_mul.mp (show p∣2*3 from six) with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    have le : n≤2 := by by_contra! hh; exact eight ((pow_dvd_pow 2 hh).trans hd)
    exact (pow_dvd_pow 2 le).trans (by decide : 2^2∣36)
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    subst p
    have le : n≤2 := by by_contra! hh; exact twentyseven ((pow_dvd_pow 3 hh).trans hd)
    exact (pow_dvd_pow 3 le).trans (by decide : 3^2∣36)

/-- Bounds before cancellation, including all real chambers. -/
theorem forms_bounds (a b : ℤ) (hb : 0<b) :
    2*(max |a| b)^4 ≤ 5*max |F a b| |G a b| ∧
    max |F a b| |G a b| ≤ 73*(max |a| b)^4 := by
  let M := max |a| b
  let D := max |F a b| |G a b|
  have f : F a b≤D := (le_abs_self _).trans (le_max_left ..)
  have g : G a b≤D := (le_abs_self _).trans (le_max_right ..)
  have m : |a|≤M := le_max_left ..
  have mb : |b|≤M := (abs_of_pos hb).symm ▸ (le_max_right |a| b)
  have upperF := ExclusiveDiagonalHeight.form_bound a b M m mb [0,-72,0,0,1]
  have upperG := ExclusiveDiagonalHeight.form_bound a b M m mb [36,0,0,4,0]
  have fbound : |F a b|≤73*M^4 := by
    rw [show F a b=ExclusiveDiagonalHeight.form [0,-72,0,0,1] a b by change a*(a^3-72*b^3)=0*b^4+a*(-72*b^3+a*(0*b^2+a*(0*b^1+a*(1*b^0+a*0)))); ring]
    simpa using upperF
  have gbound : |G a b|≤40*M^4 := by
    rw [show G a b=ExclusiveDiagonalHeight.form [36,0,0,4,0] a b by simp [ExclusiveDiagonalHeight.form,G]; ring]
    simpa using upperG
  refine ⟨?_,max_le fbound (gbound.trans (by nlinarith [sq_nonneg (M^2)]))⟩
  change 2*M^4≤5*D
  rcases le_or_gt a (-b) with neg|lo
  · have an : a≤0 := by omega
    have hm : M= -a := by dsimp [M]; rw [abs_of_nonpos an,max_eq_left (by omega)]
    rw [hm]; unfold F at f
    nlinarith [mul_nonpos_of_nonpos_of_nonneg an (pow_nonneg hb.le 3),sq_nonneg (a^2)]
  rcases le_or_gt a b with mid|big
  · have hm : M=b := max_eq_right (abs_le.mpr ⟨lo.le,mid⟩)
    have cube : (-b)^3≤a^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone lo.le
    have h := mul_le_mul_of_nonneg_left cube hb.le
    rw [hm]; unfold G at g
    nlinarith [sq_nonneg (b^2)]
  have ap : 0<a := by omega
  have hm : M=a := by dsimp [M]; rw [abs_of_pos ap,max_eq_left big.le]
  rw [hm]
  rcases le_or_gt a (5*b) with le|gt
  · have h := mul_le_mul_of_nonneg_right le (pow_nonneg ap.le 3)
    unfold G at g; nlinarith [sq_nonneg (b^2),mul_nonneg hb.le (pow_nonneg ap.le 3)]
  · have c : (5*b)^3≤a^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone gt.le
    have h := mul_le_mul_of_nonneg_right c ap.le
    unfold F at f; nlinarith [mul_nonneg ap.le (pow_nonneg hb.le 3)]

def twice (x : ℚ) : ℚ := F x 1/G x 1

theorem homogeneous (x : ℚ) :
    twice x=((F x.num (x.den:ℤ):ℤ):ℚ)/(G x.num (x.den:ℤ):ℤ) := by
  have bn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have mult : ∀ (c u v : ℚ), c≠0 → c*u/(c*v)=u/v := fun c u v hc => by
    rw [mul_div_mul_left _ _ hc]
  conv_lhs => rw [twice,←Rat.num_div_den x]
  let a := (x.num:ℚ)
  let b := (x.den:ℚ)
  change F (a/b) 1/G (a/b) 1=((F x.num (x.den:ℤ):ℤ):ℚ)/(G x.num (x.den:ℤ):ℤ)
  rw [←mult (b^4) _ _ (pow_ne_zero 4 bn)]
  congr 1 <;> simp only [F,G,a,b,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] <;> field_simp

theorem twice_height (x : ℚ) (ng : G x.num (x.den:ℤ)≠0) :
    H x^4≤90*H (twice x) ∧ H (twice x)≤73*H x^4 := by
  set a := x.num
  set b := (x.den:ℤ)
  set q := twice x
  have eq : q=((F a b:ℤ):ℚ)/(G a b:ℤ) := homogeneous x
  obtain ⟨c,hf,hg⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (F a b) ng
  rw [←eq] at hf hg
  have common : c.natAbs∣36 := common_divisor (Rat.isCoprime_num_den x)
    (by simpa only [Int.natCast_natAbs,abs_dvd] using (show c∣F a b from ⟨_,hf⟩))
    (by simpa only [Int.natCast_natAbs,abs_dvd] using (show c∣G a b from ⟨_,hg⟩))
  have cb : |c|≤36 := by rw [←Int.natCast_natAbs]; exact_mod_cast Nat.le_of_dvd (by decide : 0<36) common
  have Hx : (H x:ℤ)=max |a| b := by unfold H; push_cast; rfl
  have Hq : (H q:ℤ)=max |q.num| q.den := by unfold H; push_cast; rfl
  have D : max |F a b| |G a b|=|c| * (H q:ℤ) := by
    rw [hf,hg,abs_mul,abs_mul,abs_of_nonneg (show (0:ℤ)≤q.den by positivity),Hq,
      mul_max_of_nonneg _ _ (abs_nonneg c)]
  have cf : c≠0 := by rintro rfl; simp [ng] at hg
  have cs : 1≤|c| := by have := abs_pos.mpr cf; omega
  obtain ⟨lo,hi⟩ := forms_bounds a b (by dsimp [b]; exact_mod_cast x.den_pos)
  rw [D,←Hx] at lo hi
  constructor
  · exact_mod_cast (show (H x:ℤ)^4≤90*(H q:ℤ) by nlinarith [mul_le_mul_of_nonneg_right cb (show (0:ℤ)≤H q by positivity)])
  · exact_mod_cast (show (H q:ℤ)≤73*(H x:ℤ)^4 by nlinarith [mul_le_mul_of_nonneg_right cs (show (0:ℤ)≤H q by positivity)])

#print axioms at_eight
#print axioms at_twentyseven
#print axioms away
#print axioms common_divisor
#print axioms forms_bounds
#print axioms homogeneous
#print axioms twice_height

end OMA.SemiMagicCubes.WholeSquareSixShiftDuplication
