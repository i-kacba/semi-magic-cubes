import WholeSquareQTwoDescentBase

/-! The rational cube classes and their maps to the cubic at `q = 2`. -/
namespace OMA.SemiMagicCubes.WholeSquareQTwoDescent

open RectangleQuotientRankDual

private theorem exists_primitive (a b d : ℤ) (hd : d ≠ 0) :
    ∃ (g t v w : ℤ), 0 < g ∧ a=g*t ∧ b=g*v ∧ d=g*w ∧ Primitive t v w := by
  let g : ℤ := ((Int.gcd ((Int.gcd a b : ℕ) : ℤ) d : ℕ) : ℤ)
  have hg : 0 < g := by dsimp [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hd
  obtain ⟨t,ht⟩ : g ∣ a := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left a b)
  obtain ⟨v,hv⟩ : g ∣ b := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right a b)
  obtain ⟨w,hw⟩ : g ∣ d := Int.gcd_dvd_right _ _
  refine ⟨g,t,v,w,hg,ht,hv,hw,?_⟩
  intro p hp ⟨hpt,hpv,hpw⟩
  have h₁ : g*p ∣ a := by rw [ht]; exact mul_dvd_mul_left g hpt
  have h₂ : g*p ∣ b := by rw [hv]; exact mul_dvd_mul_left g hpv
  have h₃ : g*p ∣ d := by rw [hw]; exact mul_dvd_mul_left g hpw
  have hdvd : g*p ∣ g := Int.dvd_coe_gcd (Int.dvd_coe_gcd h₁ h₂) h₃
  obtain ⟨e,he⟩ := hdvd
  have hp₁ : (p : ℤ) ∣ 1 := ⟨e, mul_left_cancel₀ hg.ne' (by linear_combination he)⟩
  exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hp₁)

theorem primitive_rat (a b d : ℚ) (hd : d ≠ 0) :
    ∃ (t v w : ℤ) (s : ℚ), Primitive t v w ∧ s ≠ 0 ∧ w ≠ 0 ∧
      (t : ℚ)=s*a ∧ (v : ℚ)=s*b ∧ (w : ℚ)=s*d := by
  let den : ℚ := (a.den : ℚ)*b.den*d.den
  have hn : den ≠ 0 := by dsimp [den]; positivity
  have Ha : ((a.num*b.den*d.den : ℤ) : ℚ) = den*a := by
    push_cast; dsimp [den]; rw [← Rat.mul_den_eq_num a]; ring
  have Hb : ((b.num*a.den*d.den : ℤ) : ℚ) = den*b := by
    push_cast; dsimp [den]; rw [← Rat.mul_den_eq_num b]; ring
  have Hd : ((d.num*a.den*b.den : ℤ) : ℚ) = den*d := by
    push_cast; dsimp [den]; rw [← Rat.mul_den_eq_num d]; ring
  have hd' : d.num * a.den * b.den ≠ (0 : ℤ) := by
    rintro h
    rw [h, Int.cast_zero] at Hd
    exact mul_ne_zero hn hd Hd.symm
  obtain ⟨g,t,v,w,hg,ht,hv,hw,hp⟩ := exists_primitive (a.num*b.den*d.den) (b.num*a.den*d.den) _ hd'
  rw [ht] at Ha
  rw [hv] at Hb
  rw [hw] at Hd
  push_cast at Ha Hb Hd
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨t,v,w,den/g,hp,div_ne_zero hn hg',?_,?_,?_,?_⟩
  · rintro rfl; exact hd' (by simpa using hw)
  all_goals
    rw [div_mul_eq_mul_div, eq_div_iff hg']
    first | linear_combination Ha | linear_combination Hb | linear_combination Hd

private theorem coprime_of_nat_prime {a b : ℤ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) : IsCoprime a b := by
  apply isCoprime_of_prime_dvd (fun h => ha h.1)
  intro p hp hpa hpb
  exact h p.natAbs (Int.prime_iff_natAbs_prime.mp hp)
    ⟨Int.natAbs_dvd.mpr hpa, Int.natAbs_dvd.mpr hpb⟩

theorem tate_class {x a b : ℚ} (h : Tate x a b) (hx : x ≠ 0) :
    ∃ r : ℚ, a = r^3 ∨ a = -7*r^3 ∨ a = 49*r^3 := by
  obtain ⟨n,p,d,s,hprim,_,hd,hn,hp,hs⟩ := primitive_rat x a 1 (by norm_num)
  simp only [mul_one] at hs
  rw [← hs] at hn hp
  let q := p-3*n+7*d
  have hq : (q : ℚ) = (d : ℚ)*b := by
    dsimp [q]
    push_cast
    linear_combination hp - 3*hn + (d : ℚ)*h.2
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
    · have hq' : p = q+3*n-7*d := by dsimp [q]; ring
      rw [hq']
      exact dvd_sub (dvd_add e (hln.mul_left _)) (hld.mul_left _)
  have cop : IsCoprime d (p*q) := coprime_of_nat_prime hd (fun l hl ⟨hld,hlpq⟩ =>
    conn hl hld (Int.Prime.dvd_mul' hl hlpq))
  have prod' : d*(p*q) = n^3 := by linear_combination prod
  obtain ⟨den,od⟩ := Int.eq_pow_of_mul_eq_pow_odd_left cop (by decide : Odd 3) prod'
  obtain ⟨num,on⟩ := Int.eq_pow_of_mul_eq_pow_odd_right cop (by decide : Odd 3) prod'
  have p7 : Prime (7 : ℤ) := by norm_num
  obtain ⟨e,c,hc,he⟩ := WfDvdMonoid.max_power_factor' hp0 p7.not_isUnit
  have hc0 : c ≠ 0 := by rintro rfl; exact hp0 (by rw [he, mul_zero])
  have hcp : c ∣ p := Dvd.intro_left _ he.symm
  have hcop : IsCoprime c ((7 : ℤ)^e*q) := by
    apply coprime_of_nat_prime hc0
    intro l hl ⟨hlc,hlprod⟩
    have hl7 : (l : ℤ) ∣ 7 := by
      rcases Int.Prime.dvd_mul' hl hlprod with hh | hlq
      · exact Int.Prime.dvd_pow' hl hh
      have hlp := hlc.trans hcp
      have hln : (l : ℤ) ∣ n := Int.Prime.dvd_pow' hl (by rw [← prod]; exact (hlp.mul_left _).mul_right _)
      have z : 7*d = q-p+3*n := by dsimp [q]; ring
      have hz : (l : ℤ) ∣ 7*d := by rw [z]; exact dvd_add (dvd_sub hlq hlp) (hln.mul_left _)
      exact (Int.Prime.dvd_mul' hl hz).resolve_right (fun hld => conn hl hld (.inl hlp))
    have hln : l = 7 := (Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (by exact_mod_cast hl7)
    subst l
    exact hc hlc
  have heq : c*((7 : ℤ)^e*q)=num^3 := by rw [← on,he]; ring
  obtain ⟨u,hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop (by decide : Odd 3) heq
  have den0 : den ≠ 0 := by rintro rfl; exact hd (by simpa using od)
  have den0' : (den : ℚ) ≠ 0 := by exact_mod_cast den0
  have da : a = (7 : ℚ)^e * ((u : ℚ)/den)^3 := by
    have hdq : (d : ℚ) = (den : ℚ)^3 := by exact_mod_cast od
    have hpq : (p : ℚ) = (7 : ℚ)^e*(u : ℚ)^3 := by rw [he,hu]; push_cast; ring
    rw [hdq,hpq] at hp
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 3 den0')]
    linear_combination -hp
  have da' : a = (7 : ℚ)^(e%3) * ((7 : ℚ)^(e/3)*((u : ℚ)/den))^3 := by
    rw [mul_pow,← pow_mul,← mul_assoc,← pow_add, Nat.mul_comm (e/3) 3,Nat.mod_add_div]
    exact da
  have hr : e%3 = 0 ∨ e%3 = 1 ∨ e%3 = 2 := by omega
  let r := (7 : ℚ)^(e/3)*((u : ℚ)/den)
  change a = (7 : ℚ)^(e%3)*r^3 at da'
  rcases hr with h₀ | h₁ | h₂
  · exact ⟨r,.inl (by simpa [h₀] using da')⟩
  · exact ⟨-r,.inr (.inl (by rw [da',h₁]; ring))⟩
  · exact ⟨r,.inr (.inr (by simpa only [h₂, show (7 : ℚ)^2 = 49 by norm_num] using da'))⟩

def tatePhi (x a b : ℚ) : ℚ × ℚ × ℚ := phi (a+b) (a-7) (3*x)

private theorem lift_cube {x a b r : ℚ} (h : Tate x a b) (hx : x ≠ 0) (hr : a = r^3) :
    ∃ t v w : ℚ, Hesse t v w ∧ w ≠ 0 ∧ trip t v w = tatePhi x a b := by
  have hr0 : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [hr] using h.1.symm)
  let v := x/r
  have hv : r*v=x := by dsimp [v]; field_simp
  have hb : b=v^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hr0)
    have hprod := h.1
    rw [hr, ← hv] at hprod
    linear_combination hprod
  refine ⟨r,v,1,?_,one_ne_zero,?_⟩
  · unfold Hesse
    linear_combination h.2 - hr + hb - 3*hv
  · unfold trip tatePhi
    congr 1 <;> first | linear_combination -hr-hb | linear_combination -hr | linear_combination 3*hv

private theorem lift_seven {x a b r : ℚ} (h : Tate x a b) (hx : x ≠ 0) (hr : a = -7*r^3) :
    ∃ t v w : ℚ, Hesse t v w ∧ w ≠ 0 ∧ trip t v w = smul3 ((-1/7 : ℚ)^3) (neg3 (tatePhi x a b)) := by
  have hr0 : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [hr] using h.1.symm)
  let w := x/(-7*r)
  have hw : w ≠ 0 := div_ne_zero hx (mul_ne_zero (by norm_num) hr0)
  have hx' : -7*r*w=x := by dsimp [w]; field_simp
  have hb : b=49*w^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-7 : ℚ) ≠ 0) (pow_ne_zero 3 hr0))
    have hprod := h.1
    rw [hr,← hx'] at hprod
    linear_combination hprod
  have hh : Hesse r 1 w := by
    unfold Hesse
    linear_combination (-1/7 : ℚ)*(h.2-hr+hb) + (3/7 : ℚ)*hx'
  refine ⟨r,1,w,hh,hw,?_⟩
  unfold trip tatePhi
  rw [← phi_swap, ← phi_scale]
  unfold Hesse at hh
  congr 1
  · linear_combination (1/7 : ℚ)*hr
  · linear_combination (1/7 : ℚ)*(hr+hb)
  · linear_combination (-3/7 : ℚ)*hx'

theorem lift_tate {x a b : ℚ} (h : Tate x a b) (hx : x ≠ 0) :
    ∃ t v w s : ℚ, Hesse t v w ∧ w ≠ 0 ∧
      (trip t v w = smul3 s (tatePhi x a b) ∨ trip t v w = smul3 s (neg3 (tatePhi x a b))) := by
  obtain ⟨r,hr | hr | hr⟩ := tate_class h hx
  · obtain ⟨t,v,w,hh,hw,heq⟩ := lift_cube h hx hr
    exact ⟨t,v,w,1,hh,hw,.inl (by rw [heq]; simp [smul3])⟩
  · obtain ⟨t,v,w,hh,hw,heq⟩ := lift_seven h hx hr
    exact ⟨t,v,w,_,hh,hw,.inr heq⟩
  · have hr0 : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 3 hx) (by simpa [hr] using h.1.symm)
    let r' := x/(7*r)
    have h' : Tate x (-b) (-a) := ⟨by linear_combination h.1, by linear_combination h.2⟩
    have hb : -b = -7*r'^3 := by
      dsimp [r']
      field_simp
      linear_combination b*hr - h.1
    obtain ⟨t,v,w,hh,hw,heq⟩ := lift_seven h' hx hb
    have swap : tatePhi x (-b) (-a) = neg3 (tatePhi x a b) := by
      unfold tatePhi
      rw [← phi_neg]
      congr 1 <;> ring
    rw [swap] at heq
    have id : neg3 (neg3 (tatePhi x a b)) = tatePhi x a b := by simp [neg3]
    rw [id] at heq
    exact ⟨t,v,w,_,hh,hw,.inl heq⟩

#print axioms tate_class
#print axioms lift_tate

end OMA.SemiMagicCubes.WholeSquareQTwoDescent
