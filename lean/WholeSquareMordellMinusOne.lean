import Mathlib

/-! An elementary rational halving and 2-adic descent on `Y² = X³ - 1`. -/
namespace OMA.SemiMagicCubes.WholeSquareMordellMinusOne

private def On (A B x t : ℚ) : Prop := x^2+A*x+B=x*t^2

private theorem invert_on {A B x t : ℚ} (hx : x≠0) (h : On A B x t) :
    On A B (B/x) t := by
  unfold On at *
  field_simp
  linear_combination B*h

private theorem reduced (x : ℚ) : IsCoprime x.num (x.den:ℤ) := by
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)

private def SignedSquare (x : ℚ) : Prop := ∃ r : ℚ, x=r^2 ∨ x= -r^2

private theorem signed_first {A B a b : ℤ} {t : ℚ} (hB : B=3 ∨ B= -3)
    (hb : b≠0) (cp : IsCoprime a b) (h3 : ¬ (3:ℤ) ∣ a)
    (h : On A B ((a:ℚ)/b) t) : SignedSquare ((a:ℚ)/b) := by
  let N := a^2+A*a*b+B*b^2
  have a3 : IsCoprime a (3:ℤ) := by
    by_cases hr : a%3=1
    · exact ⟨1,-(a/3),by omega⟩
    · exact ⟨-1,a/3+1,by omega⟩
  have aB : IsCoprime a B := by rcases hB with rfl|rfl; exact a3; exact a3.neg_right
  have ca : IsCoprime a N := by
    rw [show N = B*b^2+a*(a+A*b) by dsimp [N]; ring]
    exact (aB.mul_right cp.pow_right).add_mul_left_right _
  have cb : IsCoprime b N := by
    rw [show N=a^2+b*(A*a+B*b) by dsimp [N]; ring]
    exact cp.symm.pow_right.add_mul_left_right _
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
  unfold On at h
  field_simp at h
  have sq : IsSquare (((a*b*N:ℤ):ℚ)) := by
    refine ⟨a*b*t,?_⟩
    simp only [N,Int.cast_mul,Int.cast_add,Int.cast_pow]
    linear_combination (a:ℚ)*b*h
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  obtain ⟨r,hr⟩ := Int.sq_of_isCoprime (ca.mul_left cb) (by simpa only [pow_two] using hw)
  refine ⟨(r:ℚ)/b,?_⟩
  rcases hr with hr|hr
  · left; field_simp; exact_mod_cast hr
  · right; field_simp; exact_mod_cast hr

private theorem signed_choice {A B : ℤ} (hB : B=3 ∨ B= -3) {x t : ℚ} (hx : x≠0)
    (h : On A B x t) : SignedSquare x ∨ SignedSquare ((B:ℚ)/x) := by
  have hc := reduced x
  have hb : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have bq : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  by_cases d : (3:ℤ) ∣ x.num
  · right
    have dB : B ∣ x.num := by rcases hB with rfl|rfl <;> simpa using d
    obtain ⟨k,hk⟩ := dB
    have hk0 : k≠0 := by rintro rfl; simp at hk; exact hx hk
    have h3 : ¬(3:ℤ)∣(x.den:ℤ) := by
      intro hd
      exact (by decide : ¬ IsUnit (3:ℤ)) (hc.isUnit_of_dvd' d hd)
    have ck : IsCoprime (x.den:ℤ) k := by rw [hk] at hc; exact hc.of_mul_left_right.symm
    have hBq : (B:ℚ)≠0 := by rcases hB with rfl|rfl <;> norm_num
    have hkk : (k:ℚ)≠0 := by exact_mod_cast hk0
    have ex : (B:ℚ)/x = (x.den:ℚ)/k := by
      conv_lhs => rw [←x.num_div_den,hk,Int.cast_mul]
      field_simp
    rw [ex]
    exact signed_first hB hk0 ck h3 (ex ▸ invert_on hx h)
  · left
    rw [←x.num_div_den] at h ⊢
    exact signed_first hB hb hc d h

/-- The negative-square class on the dual curve fails modulo 9. -/
private theorem not_negative_dual {x t r : ℚ}
    (h : On (-6) (-3) x t) (hr : x= -r^2) : False := by
  let a := r.num
  let b : ℤ := r.den
  have bq : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_ne_zero
  have ar : (a:ℚ)=r*b := (div_eq_iff bq).mp (by simpa [a,b] using r.num_div_den)
  have cp := reduced r
  have sq : IsSquare (((-a^4-6*a^2*b^2+3*b^4:ℤ):ℚ)) := by
    refine ⟨r*t*b^2,?_⟩
    push_cast; rw [ar]
    unfold On at h; rw [hr] at h
    linear_combination -(b:ℚ)^4*h
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  have eq := congrArg (fun z : ℤ => (z:ZMod 9)) hw
  push_cast at eq
  have tab : ∀ a b w : ZMod 9, -a^4-6*a^2*b^2+3*b^4=w*w →
      a.val%3=0 ∧ b.val%3=0 := by decide
  obtain ⟨da,db⟩ := tab _ _ _ eq
  have cv (c:ℤ) (hh : (c:ZMod 9).val%3=0) : (3:ℤ)∣c := by
    have := ZMod.val_intCast (n:=9) c
    omega
  exact (by decide : ¬IsUnit (3:ℤ)) (cp.isUnit_of_dvd' (cv a da) (cv b db))

/-- The two inverse isogenies give a rational half, up to X ↦ 3/X. -/
private theorem half {x t : ℚ} (hx : 0<x) (h : On 3 3 x t) :
    ∃ w s X : ℚ, 0<w ∧ On 3 3 w s ∧ (X=x ∨ X=3/x) ∧
      (w^2-3)^2=X*(4*w*(w^2+3*w+3)) := by
  obtain ⟨X,r,hX,hr,hp,H⟩ : ∃ X r : ℚ, (X=x ∨ X=3/x) ∧ X=r^2 ∧ 0<X ∧ On 3 3 X t := by
    rcases signed_choice (A := 3) (B := 3) (Or.inl rfl) hx.ne' (by exact_mod_cast h) with h'|h'
    · obtain ⟨r,hr|hr⟩ := h'
      · exact ⟨x,r,Or.inl rfl,hr,hx,h⟩
      · nlinarith [sq_nonneg r]
    · obtain ⟨r,hr|hr⟩ := h'
      · exact ⟨3/x,r,Or.inr rfl,hr,by positivity,invert_on hx.ne' h⟩
      · have : (0:ℚ)<3/x := by positivity
        norm_num at hr; nlinarith [sq_nonneg r]
  let u := 2*X+3+2*r*t
  let v := 2*X+3-2*r*t
  have uv : u*v= -3 := by
    unfold On at H
    dsimp [u,v]; rw [hr] at *
    linear_combination 4*H
  have un : u≠0 := by intro e; rw [e,zero_mul] at uv; norm_num at uv
  have U : On (-6) (-3) u (2*r) := by
    unfold On
    dsimp [u,v] at uv ⊢
    rw [hr] at *
    linear_combination -uv
  have one (q : ℚ) (hq' : On (-6) (-3) q (2*r)) (sq : SignedSquare q) :
      ∃ s : ℚ, s^4+(-6-4*X)*s^2-3=0 := by
    obtain ⟨s,hs|hs⟩ := sq
    · refine ⟨s,?_⟩
      unfold On at hq'; rw [hs] at hq'; rw [hr]; linear_combination hq'
    · exact False.elim (not_negative_dual hq' hs)
  have hs : ∃ s : ℚ, s^4+(-6-4*X)*s^2-3=0 := by
    rcases signed_choice (A:= -6) (B:= -3) (Or.inr rfl) un (by exact_mod_cast U) with a|b
    · exact one u U a
    · exact one (-3/u) (invert_on un U) b
  obtain ⟨s,hs⟩ := hs
  let w := (s^2-3+2*r*s)/2
  let w' := (s^2-3-2*r*s)/2
  have ww : w*w'=3 := by dsimp [w,w']; rw [hr] at hs; linear_combination hs/4
  have nw : w≠0 := by intro e; rw [e,zero_mul] at ww; norm_num at ww
  have add : w+w'=s^2-3 := by dsimp [w,w']; ring
  have sub : w-w'=2*r*s := by dsimp [w,w']; ring
  have curve : On 3 3 w s := by unfold On; linear_combination w*add-ww
  have pos : 0<w := by
    unfold On at curve
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg s),sq_nonneg (2*w+3)]
  have e : w^2-3=2*r*s*w := by linear_combination w*sub+ww
  refine ⟨w,s,X,pos,curve,hX,?_⟩
  rw [e,hr]
  unfold On at curve
  linear_combination -4*r^2*w*curve

private def product (a b : ℤ) := a*b

private def PrimitiveTwo (a b : ℤ) : Prop := (a : ZMod 2) ≠ 0 ∨ (b : ZMod 2) ≠ 0

private def Level (n : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, b≠0 ∧ PrimitiveTwo a b ∧ x=(a:ℚ)/b ∧ (2:ℤ)^n ∣ product a b

private theorem level_zero (x : ℚ) : Level 0 x := by
  refine ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,?_,x.num_div_den.symm,by simp⟩
  by_contra! h
  simp only [PrimitiveTwo,not_or,not_not] at h
  exact (by decide : ¬ IsUnit (2:ℤ)) ((reduced x).isUnit_of_dvd'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2))

private theorem level_invert {n : ℕ} {x : ℚ} (hx : x≠0) (h : Level n x) : Level n (3/x) := by
  obtain ⟨a,b,hb,hab,he,hd⟩ := h
  have ha : a≠0 := by rintro rfl; simp [he] at hx
  have hq : (b:ℚ)≠0 := by exact_mod_cast hb
  refine ⟨3*b,a,ha,?_,?_,?_⟩
  · rcases hab with h|h
    · exact Or.inr h
    · left; push_cast; exact mul_ne_zero (by decide) h
  · rw [he]; push_cast; field_simp
  · rw [show product (3*b) a=product a b*3 by unfold product; ring]
    exact dvd_mul_of_dvd_left hd _

private theorem level_double {n : ℕ} {w s X : ℚ} (wp : 0<w)
    (curve : On 3 3 w s)
    (dbl : (w^2-3)^2=X*(4*w*(w^2+3*w+3))) (h : Level n w) : Level (n+1) X := by
  obtain ⟨a,b,hb,prim,ew,hd⟩ := h
  have ha : a≠0 := by rintro rfl; simp [ew] at wp
  let q := a^2+3*a*b+3*b^2
  let p := a^2-3*b^2
  have hq : 0<q := by dsimp [q]; nlinarith [sq_nonneg (2*a+3*b),sq_pos_of_ne_zero hb]
  have hden : 4*a*b*q≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) hb) hq.ne'
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
  have d : X=(p^2:ℤ)/(4*a*b*q:ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hden)).mpr
    rw [ew] at dbl
    field_simp at dbl
    dsimp [p,q]; push_cast
    linear_combination -dbl
  have odd_contradiction : ¬((a:ZMod 2)≠0 ∧ (b:ZMod 2)≠0) := by
    intro both
    have nonEven (i : ℤ) (e : (i:ZMod 2)≠0) : i%2=1 := by
      have nc := (ZMod.intCast_zmod_eq_zero_iff_dvd i 2).not.mp e
      omega
    have sq : IsSquare (((a*b*q:ℤ):ℚ)) := by
      refine ⟨a*b*s,?_⟩
      unfold On at curve
      rw [ew] at curve
      field_simp at curve
      dsimp [q]; push_cast
      linear_combination (a:ℚ)*b*curve
    obtain ⟨t,ht⟩ := Rat.isSquare_intCast_iff.mp sq
    have eq := congrArg (fun z : ℤ => (z:ZMod 4)) ht
    dsimp [q] at eq
    push_cast at eq
    have residue (i : ℤ) (h : i%2=1) : (i:ZMod 4).val%2=1 := by
      have := ZMod.val_intCast (n:=4) i
      omega
    have tab : ∀ a b t : ZMod 4, a.val%2=1 → b.val%2=1 →
        a*b*(a^2+3*a*b+3*b^2) ≠ t*t := by decide
    exact tab _ _ _ (residue a (nonEven a both.1)) (residue b (nonEven b both.2)) eq
  have cu : ((p^2:ℤ):ZMod 2) ≠ 0 := by
    unfold PrimitiveTwo at prim
    dsimp [p]; push_cast
    exact (by decide : ∀ a b : ZMod 2, (a≠0 ∨ b≠0) → ¬(a≠0 ∧ b≠0) →
      (a^2-3*b^2)^2≠0) _ _ prim odd_contradiction
  refine ⟨p^2,4*a*b*q,hden,Or.inl cu,d,?_⟩
  rw [pow_succ']
  apply (mul_dvd_mul_left 2 hd).trans
  refine ⟨2*q*p^2,?_⟩
  unfold product
  ring

private theorem every_level (n : ℕ) : ∀ {x t}, 0<x → On 3 3 x t → Level n x := by
  induction n with
  | zero => exact fun {x _} _ _ => level_zero x
  | succ n ih =>
    intro x t hx h
    obtain ⟨w,s,X,hw,hws,choice,dbl⟩ := half hx h
    have hd := level_double hw hws dbl (ih hw hws)
    rcases choice with rfl|rfl
    · exact hd
    · simpa [hx.ne'] using level_invert (div_ne_zero (by norm_num) hx.ne') hd

private theorem level_reduced {x : ℚ} {n : ℕ} (h : Level n x) :
    (2:ℤ)^n ∣ product x.num (x.den:ℤ) := by
  obtain ⟨a,b,hb,prim,ex,hd⟩ := h
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
  have dx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have eqQ := (div_eq_div_iff hbq dx).mp (ex.symm.trans x.num_div_den.symm)
  have eq : a*(x.den:ℤ)=x.num*b := by exact_mod_cast eqQ
  obtain ⟨i,j,hij⟩ := reduced x
  let k := i*a+j*b
  have ka : a=k*x.num := by dsimp [k]; linear_combination -a*hij+j*eq
  have kb : b=k*(x.den:ℤ) := by dsimp [k]; linear_combination -b*hij-i*eq
  have ko : ¬(2:ℤ) ∣ k := by
    intro hh
    have kz := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr hh
    unfold PrimitiveTwo at prim
    rw [ka,kb] at prim
    push_cast at prim
    simp [kz] at prim
  have cp : IsCoprime 2 k := ⟨-(k/2),1,by omega⟩
  have e : product a b=k^2*product x.num x.den := by rw [ka,kb]; unfold product; ring
  rw [e] at hd
  exact (cp.pow_left.pow_right).dvd_of_dvd_mul_left hd

/-- The only rational affine point on this model is (1,0). -/
theorem affine {x y : ℚ} (h : y^2=x^3-1) : x=1 ∧ y=0 := by
  have le : 1≤x := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).le_iff_le.mp
    (by nlinarith only [h,sq_nonneg y])
  have eq : x=1 := by
    by_contra e
    have up : 0<x-1 := sub_pos.mpr (lt_of_le_of_ne le (Ne.symm e))
    have on : On 3 3 (x-1) (y/(x-1)) := by
      unfold On
      field_simp [up.ne']
      linear_combination -h
    let P := product (x-1 : ℚ).num ((x-1 : ℚ).den:ℤ)
    have hv := (padicValInt_dvd_iff (p:=2) (padicValInt 2 P+1) P).mp
      (level_reduced (every_level _ up on))
    have hz : P=0 := by rcases hv with hf|hv <;> omega
    exact (mul_ne_zero (Rat.num_ne_zero.mpr up.ne')
      (by exact_mod_cast (x-1 : ℚ).den_ne_zero)) hz
  exact ⟨eq,by rw [eq] at h; nlinarith [sq_nonneg y]⟩

#print axioms half
#print axioms affine

end OMA.SemiMagicCubes.WholeSquareMordellMinusOne
