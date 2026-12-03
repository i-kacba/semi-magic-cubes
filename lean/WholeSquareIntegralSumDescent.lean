import WholeSquareDiscriminantPair
import Mathlib

/-! Explicit square-class arithmetic and rational halving for the discriminant model at s=5. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralSumDescent

def On (a b x t : ℚ) : Prop := x^2+a*x+b=x*t^2
abbrev E := On (-26) (-343)
abbrev Dual := On 52 2048

theorem val_add_lt {p : ℕ} [Fact p.Prime] {a b : ℚ} (an : a≠0) (bn : b≠0)
    (lt : padicValRat p a < padicValRat p b) :
    a+b≠0 ∧ padicValRat p (a+b)=padicValRat p a := by
  have nz : a+b≠0 := by
    intro e
    have e' : a= -b := eq_neg_of_add_eq_zero_left e
    rw [e',padicValRat.neg] at lt
    omega
  exact ⟨nz,padicValRat.add_eq_of_lt nz an bn lt⟩

private theorem val_add_swap {p : ℕ} [Fact p.Prime] {a b : ℚ} (an : a≠0) (bn : b≠0)
    (lt : padicValRat p b < padicValRat p a) :
    a+b≠0 ∧ padicValRat p (a+b)=padicValRat p b := by
  simpa only [add_comm] using val_add_lt bn an lt

theorem val_two : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
theorem val_const {p n : ℕ} [Fact p.Prime] (nd : ¬p ∣ n) :
    padicValRat p (n:ℚ)=0 := by
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd,Nat.cast_zero]

private theorem nat_square {a : ℕ} (an : a ≠ 0) (h : ∀ p : ℕ, 2 ∣ a.factorization p) :
    ∃ c : ℕ, a=c^2 := by
  let c := Nat.floorRoot 2 a
  refine ⟨c,Nat.eq_of_factorization_eq an (pow_ne_zero _ (Nat.floorRoot_ne_zero.mpr ⟨by decide,an⟩)) ?_⟩
  intro p
  rw [Nat.factorization_pow,Nat.factorization_floorRoot]
  change a.factorization p = 2*(a.factorization p/2)
  exact (Nat.mul_div_cancel' (h p)).symm

private theorem positive_square {x : ℚ} (xp : 0<x)
    (h : ∀ p : ℕ, p.Prime → (2:ℤ) ∣ padicValRat p x) : ∃ t : ℚ, x=t^2 := by
  let n : ℕ := x.num.natAbs*x.den
  have xd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have num : 0≤x.num := Rat.num_nonneg.mpr xp.le
  have eq : (n:ℚ)=x*(x.den:ℚ)^2 := by
    dsimp [n]; push_cast
    rw [show (x.num.natAbs:ℚ)=(x.num:ℚ) by rw [← Int.cast_natCast,Int.natAbs_of_nonneg num]]
    rw [← Rat.mul_den_eq_num]
    ring
  have nn : n≠0 := by
    intro e
    rw [e,Nat.cast_zero] at eq
    exact (mul_ne_zero xp.ne' (pow_ne_zero _ xd)) eq.symm
  obtain ⟨k,hk⟩ := nat_square nn (fun p => by
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      have v := congrArg (padicValRat p) eq
      rw [padicValRat.of_nat,padicValRat.mul xp.ne' (pow_ne_zero _ xd),padicValRat.pow] at v
      rw [Nat.factorization_def _ pp]
      have hd := h p pp
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ pp]; simp)
  refine ⟨(k:ℚ)/x.den,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ xd),← eq,hk,Nat.cast_pow]

private theorem signed_square {x : ℚ} (xn : x≠0)
    (h : ∀ p : ℕ, p.Prime → (2:ℤ) ∣ padicValRat p x) :
    ∃ t : ℚ, x=t^2 ∨ x= -t^2 := by
  rcases lt_or_gt_of_ne xn with l|u
  · obtain ⟨t,ht⟩ := positive_square (neg_pos.mpr l) (by simpa only [padicValRat.neg] using h)
    exact ⟨t,Or.inr (by linarith)⟩
  · obtain ⟨t,ht⟩ := positive_square u h
    exact ⟨t,Or.inl ht⟩

theorem invert {a b x t : ℚ} (xn : x≠0) (h : On a b x t) : On a b (b/x) t := by
  unfold On at *
  field_simp [xn]
  linear_combination b*h

private theorem even_outside {p : ℕ} [Fact p.Prime] {a b x t : ℚ}
    (an : a≠0) (bn : b≠0) (xn : x≠0) (tn : t≠0)
    (av : 0≤padicValRat p a) (bv : padicValRat p b=0) (h : On a b x t) :
    (2:ℤ) ∣ padicValRat p x := by
  have vx := padicValRat.mul (p:=p) an xn
  rcases lt_trichotomy (padicValRat p x) 0 with l|e|g
  · have h₁ := val_add_lt (p:=p) (pow_ne_zero 2 xn) (mul_ne_zero an xn)
      (by rw [padicValRat.pow,vx]; push_cast; omega)
    have h₂ := val_add_lt (p:=p) h₁.1 bn (by
      rw [h₁.2,padicValRat.pow,bv]; push_cast; omega)
    unfold On at h
    have he := h₂.2
    rw [h,padicValRat.mul xn (pow_ne_zero _ tn),padicValRat.pow,h₁.2,padicValRat.pow] at he
    push_cast at he
    omega
  · simp [e]
  · have low : (x^2+a*x=0) ∨ (0<padicValRat p (x^2+a*x)) := by
      by_cases z : x^2+a*x=0
      · exact Or.inl z
      right
      have hv := padicValRat.min_le_padicValRat_add (p:=p) z
      rw [padicValRat.pow,vx] at hv
      push_cast at hv
      omega
    have hv : padicValRat p (x^2+a*x+b)=0 := by
      rcases low with z|g'
      · rw [z,zero_add,bv]
      · have nz : x^2+a*x≠0 := by intro z; rw [z,padicValRat.zero] at g'; omega
        exact (val_add_swap nz bn (bv.symm ▸ g')).2.trans bv
    unfold On at h
    rw [h,padicValRat.mul xn (pow_ne_zero _ tn),padicValRat.pow] at hv
    push_cast at hv
    omega

private theorem square_choice {p : ℕ} (pp : p.Prime) {a b x t : ℚ} (an : a≠0)
    (bn : b≠0) (xn : x≠0) (tn : t≠0)
    (av : ∀ q : ℕ, q.Prime → 0≤padicValRat q a)
    (bv : ∀ q : ℕ, q.Prime → q≠p → padicValRat q b=0)
    (oddB : padicValRat p b % 2=1) (h : On a b x t) :
    ∃ X r : ℚ, (X=x ∨ X=b/x) ∧ (X=r^2 ∨ X= -r^2) ∧ On a b X t := by
  let : Fact p.Prime := ⟨pp⟩
  by_cases e : (2:ℤ) ∣ padicValRat p x
  · obtain ⟨r,hr⟩ := signed_square xn (fun q qp => by
      by_cases eq : q=p
      · subst q; exact e
      · let : Fact q.Prime := ⟨qp⟩
        exact even_outside an bn xn tn (av q qp) (bv q qp eq) h)
    exact ⟨x,r,Or.inl rfl,hr,h⟩
  · obtain ⟨r,hr⟩ := signed_square (div_ne_zero bn xn) (fun q qp => by
      let : Fact q.Prime := ⟨qp⟩
      rw [padicValRat.div bn xn]
      by_cases eq : q=p
      · subst q; omega
      · have hq := even_outside an bn xn tn (av q qp) (bv q qp eq) h
        rw [bv q qp eq]; omega)
    exact ⟨b/x,r,Or.inr rfl,hr,invert xn h⟩

theorem e_q_ne (x : ℚ) : x^2-26*x-343≠0 := by
  intro h
  have eq : (x-13)^2=512 := by linear_combination h
  have v := congrArg (padicValRat 2) eq
  have val : padicValRat 2 (512:ℚ)=9 := by
    rw [show (512:ℚ)=2^9 by norm_num,padicValRat.pow,val_two]; norm_num
  rw [padicValRat.pow,val] at v
  norm_num at v
  omega

private theorem e_t_ne {x t : ℚ} (h : E x t) : t≠0 := by
  rintro rfl
  apply e_q_ne x
  unfold E On at h
  linear_combination h

private theorem dual_positive {x t : ℚ} (h : Dual x t) : 0<x := by
  change x^2+52*x+2048=x*t^2 at h
  by_contra! hle
  have hh := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg t)
  nlinarith only [h,hh,sq_nonneg (x+26)]

set_option maxRecDepth 8192 in
private theorem negative_square_mod16 :
    ∀ a b w : ZMod 16, -a^4-26*a^2*b^2+343*b^4=w^2 →
      a.val%2=0 ∧ b.val%2=0 := by decide

private theorem e_excludes_negative_square {x t r : ℚ} (h : E x t) (hr : x= -r^2) : False := by
  let a := r.num
  let b : ℤ := r.den
  have bq : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_ne_zero
  have ar : (a:ℚ)=r*b := (div_eq_iff bq).mp (by simpa [a,b] using r.num_div_den)
  have cp : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using r.reduced)
  have sq : IsSquare (((-a^4-26*a^2*b^2+343*b^4:ℤ):ℚ)) := by
    refine ⟨r*t*b^2,?_⟩
    push_cast; rw [ar]
    unfold E On at h
    rw [hr] at h
    linear_combination -(b:ℚ)^4*h
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  have eq := congrArg (fun z : ℤ => (z:ZMod 16)) hw
  push_cast at eq
  obtain ⟨da,db⟩ := negative_square_mod16 (a:ZMod 16) (b:ZMod 16) (w:ZMod 16)
    (by simpa [pow_two] using eq)
  have cv (c:ℤ) (hh : (c:ZMod 16).val%2=0) : (2:ℤ)∣c := by
    have := ZMod.val_intCast (n:=16) c
    omega
  exact (by decide : ¬IsUnit (2:ℤ)) (cp.isUnit_of_dvd' (cv a da) (cv b db))

private theorem e_square_choice {x t : ℚ} (xn : x≠0) (h : E x t) :
    ∃ X r : ℚ, (X=x ∨ X= -343/x) ∧ X=r^2 ∧ E X t := by
  have bv (q : ℕ) (qp : q.Prime) (ne : q≠7) : padicValRat q (-343)=0 := by
    let : Fact q.Prime := ⟨qp⟩
    have v : padicValRat q (7:ℚ)=0 :=
      val_const (show ¬ q∣7 from fun d => ne ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp d |>.resolve_left qp.ne_one))
    rw [show (-343:ℚ)= -(7^3) by norm_num,padicValRat.neg,padicValRat.pow,v]
    simp
  have odd : padicValRat 7 (-343) % 2=1 := by
    have v : padicValRat 7 (7:ℚ)=1 := padicValRat.self (p:=7) (by decide)
    rw [show (-343:ℚ)= -(7^3) by norm_num,padicValRat.neg,padicValRat.pow,v]
    norm_num
  obtain ⟨X,r,hX,hr,hc⟩ := square_choice (by decide : Nat.Prime 7)
    (by norm_num : (-26:ℚ)≠0) (by norm_num : (-343:ℚ)≠0) xn (e_t_ne h)
    (fun q _ => by rw [padicValRat.neg]; exact zero_le_padicValRat_of_nat 26) bv odd h
  exact ⟨X,r,hX,hr.resolve_right (e_excludes_negative_square hc),hc⟩

theorem e_classes {x t : ℚ} (xn : x≠0) (h : E x t) :
    ∃ r : ℚ, x=r^2 ∨ x= -7*r^2 := by
  obtain ⟨X,r,hX,hr,_⟩ := e_square_choice xn h
  rcases hX with rfl|e
  · exact ⟨r,Or.inl hr⟩
  · have rn : r≠0 := by
      rintro rfl
      rw [e] at hr
      exact (div_ne_zero (by norm_num : (-343:ℚ)≠0) xn) (by simpa using hr)
    refine ⟨7/r,Or.inr ?_⟩
    rw [e] at hr
    field_simp [xn] at hr
    field_simp [rn]
    linear_combination -hr

private theorem dual_square_choice {x t : ℚ} (xn : x≠0) (h : Dual x t) :
    ∃ X r : ℚ, (X=x ∨ X=2048/x) ∧ X=r^2 ∧ Dual X t := by
  have tn : t≠0 := by
    rintro rfl
    change x^2+52*x+2048=x*0^2 at h
    nlinarith only [h,sq_nonneg (x+26)]
  have bv (q : ℕ) (qp : q.Prime) (ne : q≠2) : padicValRat q 2048=0 := by
    let : Fact q.Prime := ⟨qp⟩
    have v : padicValRat q (2:ℚ)=0 :=
      val_const (show ¬ q∣2 from fun d => ne ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left qp.ne_one))
    rw [show (2048:ℚ)=2^11 by norm_num,padicValRat.pow,v]
    simp
  have odd : padicValRat 2 2048 % 2=1 := by
    rw [show (2048:ℚ)=2^11 by norm_num,padicValRat.pow,val_two]
    norm_num
  obtain ⟨X,r,hX,hr,hc⟩ := square_choice Nat.prime_two
    (by norm_num : (52:ℚ)≠0) (by norm_num : (2048:ℚ)≠0) xn tn
    (fun q _ => zero_le_padicValRat_of_nat 52) bv odd h
  have xp := dual_positive hc
  refine ⟨X,r,hX,hr.resolve_right ?_,hc⟩
  intro e
  nlinarith only [e,xp,sq_nonneg r]

def doubleX (x : ℚ) : ℚ := (x^2+343)^2/(4*x*(x^2-26*x-343))
def translateX (x : ℚ) : ℚ := -343/x

/-- Rational halving up to translation by the rational point of order two. -/
theorem half {x t : ℚ} (xn : x≠0) (h : E x t) :
    ∃ w s : ℚ, w≠0 ∧ E w s ∧ (doubleX w=x ∨ doubleX w=translateX x) := by
  obtain ⟨X,r,hX,hr,H⟩ := e_square_choice xn h
  let u := 2*X-26+2*r*t
  let v := 2*X-26-2*r*t
  have uv : u*v=2048 := by
    unfold E On at H
    dsimp [u,v]
    rw [hr] at *
    linear_combination 4*H
  have un : u≠0 := by intro e; rw [e,zero_mul] at uv; norm_num at uv
  have U : Dual u (2*r) := by
    change u^2+52*u+2048=u*(2*r)^2
    dsimp [u,v] at uv ⊢
    rw [hr] at *
    linear_combination -uv
  obtain ⟨Q,s,hQ,qs,qd⟩ := dual_square_choice un U
  have hs : s^4+52*s^2+2048=4*X*s^2 := by
    change Q^2+52*Q+2048=Q*(2*r)^2 at qd
    rw [qs] at qd
    rw [hr]
    linear_combination qd
  let w := (s^2+26+2*r*s)/2
  let w' := (s^2+26-2*r*s)/2
  have ww : w*w'= -343 := by dsimp [w,w']; rw [hr] at hs; linear_combination hs/4
  have nw : w≠0 := by intro e; rw [e,zero_mul] at ww; norm_num at ww
  have add : w+w'=s^2+26 := by dsimp [w,w']; ring
  have sub : w-w'=2*r*s := by dsimp [w,w']; ring
  have curve : E w s := by unfold E On; linear_combination w*add-ww
  have e : w^2+343=2*r*s*w := by linear_combination w*sub+ww
  have dbl : doubleX w = X := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) nw) (e_q_ne w))).mpr
    rw [e,hr]
    unfold E On at curve
    linear_combination -4*r^2*w*curve
  exact ⟨w,s,nw,curve,hX.imp (fun e => dbl.trans e) (fun e => dbl.trans e)⟩

#print axioms e_classes
#print axioms half

end OMA.SemiMagicCubes.WholeSquareIntegralSumDescent
