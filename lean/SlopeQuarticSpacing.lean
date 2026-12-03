import SlopeQuarticInert
import DeterminantCredit

/-! Simultaneous inert prime congruences give a lower bound for the span of three slopes. -/

namespace OMA.SemiMagicCubes.SlopeQuarticSpacing

open SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses SlopeQuarticInert

def exceptional (u v : ℤ) := 6*u*v*(u-v)*norm u v

private theorem good_of_away {p : ℕ} [Fact p.Prime] {u v : ℤ}
    (away : ¬(p:ℤ) ∣ exceptional u v) : goodShape (u:ZMod p) v := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr away
  simp only [exceptional,SlopeQuarticIntegral.norm,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
    Int.cast_ofNat,mul_ne_zero_iff] at e
  have six := e.1.1.1.1
  rw [show (6:ZMod p)=2*3 by ring,mul_ne_zero_iff] at six
  exact ⟨six.1,six.2,e.1.1.1.2,e.1.1.2,e.1.2,e.2⟩

def modulus (S : Finset ℕ) (C : ℚ) : ℕ := ∏ p ∈ S, p^(charAt p C).val

variable {S : Finset ℕ} {u v : ℤ} {C : ℚ}

/-- Every pair in a class satisfies one determinant divisibility for all supplied good inert primes. -/
theorem product_dvd (vp : 0 < v) (pr : ∀ p ∈ S, Nat.Prime p)
    (hi : ∀ p ∈ S, p%3=2) (away : ∀ p ∈ S, ¬(p:ℤ) ∣ exceptional u v)
    {q r : ℚ} (hq : q ∈ slopesInClass ((u:ℚ)/v) C) (hr : r ∈ slopesInClass ((u:ℚ)/v) C) :
    (modulus S C : ℤ) ∣ r.num*q.den-q.num*r.den := by
  unfold modulus
  push_cast
  apply DeterminantCredit.combine_primes _ pr
  intro p h
  let _ : Fact p.Prime := ⟨pr p h⟩
  by_cases z : charAt p C=0
  · simp [z]
  · exact pair_power (hi p h) vp (good_of_away (away p h)) hr hq z

theorem separation (vp : 0 < v) (pr : ∀ p ∈ S, Nat.Prime p)
    (hi : ∀ p ∈ S, p%3=2) (away : ∀ p ∈ S, ¬(p:ℤ) ∣ exceptional u v)
    {q r : ℚ} (hq : q ∈ slopesInClass ((u:ℚ)/v) C) (hr : r ∈ slopesInClass ((u:ℚ)/v) C)
    (ord : q<r) : (modulus S C : ℚ) ≤ (r-q)*q.den*r.den := by
  have ident : (((r.num*q.den-q.num*r.den : ℤ) : ℚ))=(r-q)*q.den*r.den := by
    push_cast
    rw [←r.mul_den_eq_num,←q.mul_den_eq_num]
    ring
  have dp : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have dr : 0 < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have nz : 0 < r.num*(q.den:ℤ)-q.num*r.den := by
    exact_mod_cast (show 0 < (((r.num*q.den-q.num*r.den : ℤ) : ℚ)) by
      rw [ident]; exact mul_pos (mul_pos (sub_pos.mpr ord) dp) dr)
  rw [←ident]
  exact_mod_cast Int.le_of_dvd nz (product_dvd vp pr hi away hq hr)

/-- For three ordered slopes with denominators at most B, the product contributes twice. -/
theorem three_span (vp : 0 < v) (pr : ∀ p ∈ S, Nat.Prime p)
    (hi : ∀ p ∈ S, p%3=2) (away : ∀ p ∈ S, ¬(p:ℤ) ∣ exceptional u v)
    {q r t : ℚ} (hq : q ∈ slopesInClass ((u:ℚ)/v) C) (hr : r ∈ slopesInClass ((u:ℚ)/v) C)
    (ht : t ∈ slopesInClass ((u:ℚ)/v) C) (ab : q<r) (bc : r<t)
    {B : ℕ} (a : q.den≤B) (b : r.den≤B) (c : t.den≤B) :
    2*(modulus S C:ℚ) ≤ (t-q)*(B:ℚ)^2 := by
  have first := separation vp pr hi away hq hr ab
  have last := separation vp pr hi away hr ht bc
  have d₁ : (r-q)*q.den*r.den ≤ (r-q)*(B:ℚ)*B := by
    gcongr
  have d₂ : (t-r)*r.den*t.den ≤ (t-r)*(B:ℚ)*B := by
    gcongr
  linarith only [first.trans d₁,last.trans d₂]

/-- The two inequalities of the positive branch give a uniform strict bound for its width. -/
theorem span_square_lt {k C q t : ℚ} (hq : q ∈ slopesInClass k C)
    (ht : t ∈ slopesInClass k C) (ord : q<t) : 27*(t-q)^2<4 := by
  obtain ⟨_,_,a,_,_⟩ := hq
  obtain ⟨_,_,b,_,_⟩ := ht
  have kp := pos_of_mul_pos_left (show 0<k*q by linarith only [a.2.2.1]) a.1.le
  have tq := lt_of_mul_lt_mul_left (b.2.2.2.1.trans a.2.2.1) kp.le
  have width : t-q<t-t^3 := by linarith only [tq]
  have sq : (t-q)^2<(t-t^3)^2 := by gcongr
  have ts : t^2<1 := by simpa using pow_lt_pow_left₀ b.2.1 b.1.le (by decide : 2≠0)
  have pos := mul_nonneg (sq_nonneg (1-3*t^2)) (show 0≤4-3*t^2 by linarith only [ts])
  nlinarith only [sq,pos]

/-- In every three-slope class with these inert local obstructions, the largest
reduced slope denominator B satisfies B⁴ > 27 M², uniformly in the gap ratio. -/
theorem three_height (vp : 0 < v) (pr : ∀ p ∈ S, Nat.Prime p)
    (hi : ∀ p ∈ S, p%3=2) (away : ∀ p ∈ S, ¬(p:ℤ) ∣ exceptional u v)
    {q r t : ℚ} (hq : q ∈ slopesInClass ((u:ℚ)/v) C) (hr : r ∈ slopesInClass ((u:ℚ)/v) C)
    (ht : t ∈ slopesInClass ((u:ℚ)/v) C) (ab : q<r) (bc : r<t)
    {B : ℕ} (a : q.den≤B) (b : r.den≤B) (c : t.den≤B) :
    27*(modulus S C)^2 < B^4 := by
  have lo := three_span vp pr hi away hq hr ht ab bc a b c
  have wide := span_square_lt hq ht (ab.trans bc)
  have bp : 0<(B:ℚ) := by exact_mod_cast q.den_pos.trans_le a
  have sq : (2*(modulus S C:ℚ))^2 ≤ ((t-q)*(B:ℚ)^2)^2 :=
    pow_le_pow_left₀ (by positivity) lo 2
  have upper := mul_lt_mul_of_pos_right wide (pow_pos bp 4)
  exact_mod_cast (show 27*(modulus S C:ℚ)^2 < (B:ℚ)^4 by nlinarith only [sq,upper])

/-- The finite list from the reduced numerator and denominator of the class representative. -/
def inertSupport (u v : ℤ) (C : ℚ) : Finset ℕ :=
  (C.num.natAbs*C.den).primeFactors.filter fun p => p%3=2 ∧ ¬(p:ℤ) ∣ exceptional u v

theorem support_complete {p : ℕ} [hp : Fact p.Prime] (pos : 0<C) (hi : p%3=2)
    (away : ¬(p:ℤ) ∣ exceptional u v) (nonzero : charAt p C≠0) : p ∈ inertSupport u v C := by
  have nz : C.num.natAbs*C.den≠0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr pos).ne') C.den_pos.ne'
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.out,?_,nz⟩,hi,away⟩
  by_contra nod
  have a : ¬p∣C.num.natAbs := fun h => nod (dvd_mul_of_dvd_left h _)
  have b : ¬p∣C.den := fun h => nod (dvd_mul_of_dvd_right h _)
  have z : padicValRat p C=0 := by
    simp only [padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd a,
      padicValNat.eq_zero_of_not_dvd b,Nat.cast_zero,sub_zero]
  exact nonzero (by simp only [charAt,z,Int.cast_zero])

/-- The usable integer M is determined by the gap ratio and the class alone. -/
theorem height_from_class (vp : 0 < v) {q r t : ℚ}
    (hq : q ∈ slopesInClass ((u:ℚ)/v) C) (hr : r ∈ slopesInClass ((u:ℚ)/v) C)
    (ht : t ∈ slopesInClass ((u:ℚ)/v) C) (ab : q<r) (bc : r<t) :
    27*(modulus (inertSupport u v C) C)^2 < (max q.den (max r.den t.den))^4 := by
  apply three_height vp _ _ _ hq hr ht ab bc (le_max_left ..)
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
  · intro p h; exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  · intro p h; exact (Finset.mem_filter.mp h).2.1
  · intro p h; exact (Finset.mem_filter.mp h).2.2

#print axioms support_complete
#print axioms height_from_class
#print axioms span_square_lt
#print axioms three_height
#print axioms product_dvd
#print axioms separation
#print axioms three_span

end OMA.SemiMagicCubes.SlopeQuarticSpacing
