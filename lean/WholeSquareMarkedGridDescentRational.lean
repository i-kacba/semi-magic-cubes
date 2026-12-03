import WholeSquareMarkedGridDescentBase

/-! The rational side of the descent on the marked plus quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedGridDescent

open WholeSquareQTwoDescent (primitive_rat)

private theorem coprime_of_nat_prime {a b : ℤ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) : IsCoprime a b := by
  apply isCoprime_of_prime_dvd (fun h => ha h.1)
  intro p hp hpa hpb
  exact h p.natAbs (Int.prime_iff_natAbs_prime.mp hp)
    ⟨Int.natAbs_dvd.mpr hpa, Int.natAbs_dvd.mpr hpb⟩

private theorem tate_class {x a b : ℚ} (h : Tate x a b) (hx : x ≠ 0) :
    ∃ r : ℚ, a = r^3 ∨ a = 2*r^3 ∨ a = 4*r^3 := by
  obtain ⟨n,p,d,s,hprim,_,hd,hn,hp,hs⟩ := primitive_rat x a 1 (by norm_num)
  simp only [mul_one] at hs
  rw [← hs] at hn hp
  let q := p-9*n-64*d
  have hq : (q : ℚ) = (d : ℚ)*b := by
    dsimp [q]
    push_cast
    linear_combination hp - 9*hn + (d : ℚ)*h.2
  have prod : d*p*q = n^3 := by
    have e : ((d*p*q : ℤ) : ℚ) = ((n^3 : ℤ) : ℚ) := by
      push_cast
      rw [hn,hp,hq]
      linear_combination (d : ℚ)^3*h.1
    exact_mod_cast e
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hdq0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    exact mul_ne_zero hdq0 hx (by simpa using hn.symm)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 3 hn0) (by simpa using prod.symm)
  have hq0 : q ≠ 0 := by
    intro e
    exact (pow_ne_zero 3 hn0) (by simp [← prod, e])
  have conn {l : ℕ} (hl : l.Prime) (hld : (l : ℤ) ∣ d) (hlp : (l : ℤ) ∣ p ∨ (l : ℤ) ∣ q) : False := by
    have hln : (l : ℤ) ∣ n := Int.Prime.dvd_pow' hl (by rw [← prod]; exact (hld.mul_right _).mul_right _)
    apply hprim l hl
    refine ⟨hln, ?_, hld⟩
    rcases hlp with e | e
    · exact e
    · have hq' : p = q+9*n+64*d := by dsimp [q]; ring
      rw [hq']
      exact dvd_add (dvd_add e (hln.mul_left _)) (hld.mul_left _)
  have cop : IsCoprime d (p*q) := coprime_of_nat_prime hd (fun l hl ⟨hld,hlpq⟩ =>
    conn hl hld (Int.Prime.dvd_mul' hl hlpq))
  have prod' : d*(p*q) = n^3 := by linear_combination prod
  obtain ⟨den,od⟩ := Int.eq_pow_of_mul_eq_pow_odd_left cop (by decide : Odd 3) prod'
  obtain ⟨num,on⟩ := Int.eq_pow_of_mul_eq_pow_odd_right cop (by decide : Odd 3) prod'
  have p2 : Prime (2 : ℤ) := Int.prime_two
  obtain ⟨e,c,hc,he⟩ := WfDvdMonoid.max_power_factor' hp0 p2.not_isUnit
  have hc0 : c ≠ 0 := by rintro rfl; exact hp0 (by rw [he, mul_zero])
  have hcp : c ∣ p := Dvd.intro_left _ he.symm
  have hcop : IsCoprime c ((2 : ℤ)^e*q) := by
    apply coprime_of_nat_prime hc0
    intro l hl ⟨hlc,hlprod⟩
    have hl2 : (l : ℤ) ∣ 2 := by
      rcases Int.Prime.dvd_mul' hl hlprod with hh | hlq
      · exact Int.Prime.dvd_pow' hl hh
      have hlp := hlc.trans hcp
      have hln : (l : ℤ) ∣ n := Int.Prime.dvd_pow' hl (by rw [← prod]; exact (hlp.mul_left _).mul_right _)
      have z : 64*d = p-q-9*n := by dsimp [q]; ring
      have hz : (l : ℤ) ∣ 64*d := by rw [z]; exact dvd_sub (dvd_sub hlp hlq) (hln.mul_left _)
      have hz64 := (Int.Prime.dvd_mul' hl hz).resolve_right (fun hld => conn hl hld (.inl hlp))
      exact Int.Prime.dvd_pow' hl (show (l : ℤ) ∣ (2 : ℤ)^6 by norm_num; exact hz64)
    have hln : l = 2 := (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (by exact_mod_cast hl2)
    subst l
    exact hc hlc
  have heq : c*((2 : ℤ)^e*q)=num^3 := by rw [← on,he]; ring
  obtain ⟨u,hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide : Odd 3) heq
  have den0 : den ≠ 0 := by rintro rfl; exact hd (by simpa using od)
  have den0' : (den : ℚ) ≠ 0 := by exact_mod_cast den0
  have da : a = (2 : ℚ)^e * ((u : ℚ)/den)^3 := by
    have hdq : (d : ℚ) = (den : ℚ)^3 := by exact_mod_cast od
    have hpq : (p : ℚ) = (2 : ℚ)^e*(u : ℚ)^3 := by rw [he,hu]; push_cast; ring
    rw [hdq,hpq] at hp
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 3 den0')]
    linear_combination -hp
  have da' : a = (2 : ℚ)^(e%3) * ((2 : ℚ)^(e/3)*((u : ℚ)/den))^3 := by
    rw [mul_pow,← pow_mul,← mul_assoc,← pow_add, Nat.mul_comm (e/3) 3,Nat.mod_add_div]
    exact da
  have hr : e%3 = 0 ∨ e%3 = 1 ∨ e%3 = 2 := by omega
  let r := (2 : ℚ)^(e/3)*((u : ℚ)/den)
  change a = (2 : ℚ)^(e%3)*r^3 at da'
  rcases hr with h₀ | h₁ | h₂
  · exact ⟨r,.inl (by simpa [h₀] using da')⟩
  · exact ⟨r,.inr (.inl (by simpa [h₁] using da'))⟩
  · exact ⟨r,.inr (.inr (by simpa only [h₂, show (2 : ℚ)^2 = 4 by norm_num] using da'))⟩

def tatePhi (x a b : ℚ) : ℚ × ℚ × ℚ := phi (a+b) (a+64) (3*x)

local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

set_option maxHeartbeats 0 in
/-- The nontrivial rational cube classes have no primitive point modulo 37. -/
private theorem twist37 {r s w : ZMod 37} (h : r^3-2*s^3-9*r*s*w=32*w^3) :
    r=0 ∧ s=0 ∧ w=0 := by
  by_cases hw : w=0
  · have key : ∀ a b : ZMod 37, a^3-2*b^3=0 → a=0 ∧ b=0 := by decide +kernel
    obtain ⟨ha,hb⟩ := key r s (by simpa [hw] using h)
    exact ⟨ha,hb,hw⟩
  · have key : ∀ a b : ZMod 37, a^3-2*b^3-9*a*b≠32 := by decide +kernel
    exfalso
    apply key (r/w) (s/w)
    field_simp [hw]
    linear_combination h

private theorem no_twist {r s : ℚ} (h : r^3-2*s^3-9*r*s=32) : False := by
  obtain ⟨t,v,w,k,hp,_,_,ht,hv,hw⟩ := primitive_rat r s 1 (by norm_num)
  have he : t^3-2*v^3-9*t*v*w=32*w^3 := by
    have e : ((t^3-2*v^3-9*t*v*w : ℤ) : ℚ)=((32*w^3 : ℤ) : ℚ) := by
      push_cast
      rw [ht,hv,hw]
      linear_combination k^3*h
    exact_mod_cast e
  have hc := congrArg (Int.cast : ℤ → ZMod 37) he
  push_cast at hc
  obtain ⟨h₁,h₂,h₃⟩ := twist37 hc
  exact hp 37 (by norm_num) (by
    push_cast
    exact ⟨(dvd37_iff _).mpr h₁,(dvd37_iff _).mpr h₂,(dvd37_iff _).mpr h₃⟩)

private theorem not_class_two {x a b r : ℚ} (h : Tate x a b) (hx : x ≠ 0)
    (hr : a=2*r^3) : False := by
  have hr0 : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [hr] using h.1.symm)
  let s := x/(2*r)
  have hx' : 2*r*s=x := by dsimp [s]; field_simp
  have hb : b=4*s^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (pow_ne_zero 3 hr0))
    have hprod := h.1
    rw [hr,← hx'] at hprod
    linear_combination hprod
  apply no_twist (r := r) (s := s)
  linear_combination (1/2 : ℚ)*(h.2-hr+hb) - (9/2 : ℚ)*hx'

theorem tate_cubes {x a b : ℚ} (h : Tate x a b) (hx : x ≠ 0) : ∃ r : ℚ, a=r^3 := by
  obtain ⟨r,hr | hr | hr⟩ := tate_class h hx
  · exact ⟨r,hr⟩
  · exact False.elim (not_class_two h hx hr)
  · exfalso
    have hr0 : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [hr] using h.1.symm)
    have h' : Tate x (-b) (-a) := ⟨by linear_combination h.1,by linear_combination h.2⟩
    apply not_class_two h' hx (r := -x/(2*r))
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) hr0))]
    linear_combination -2*(h.1-b*hr)

theorem lift_tate {x a b : ℚ} (h : Tate x a b) (hx : x ≠ 0) :
    ∃ t v w : ℚ, Hesse t v w ∧ t≠0 ∧ v≠0 ∧ w≠0 ∧ trip t v w=tatePhi x a b := by
  obtain ⟨t,ht⟩ := tate_cubes h hx
  have ht0 : t ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [ht] using h.1.symm)
  let v := x/t
  have hv : t*v=x := by dsimp [v]; field_simp
  have hb : b=v^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht0)
    have hprod := h.1
    rw [ht,← hv] at hprod
    linear_combination hprod
  refine ⟨t,v,1,?_,ht0,div_ne_zero hx ht0,one_ne_zero,?_⟩
  · unfold Hesse
    linear_combination h.2 - ht + hb - 9*hv
  · unfold trip tatePhi
    congr 1 <;> first | linear_combination -ht-hb | linear_combination -ht | linear_combination 3*hv

#print axioms tate_cubes
#print axioms lift_tate

end OMA.SemiMagicCubes.WholeSquareMarkedGridDescent
