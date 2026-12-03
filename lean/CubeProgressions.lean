import Mathlib

/-! # Three rational cubes in arithmetic progression

An elementary two-isogeny descent on y²=X(X²−3X+3). Multiplication by two
increases the 2-adic divisibility of AB(A−B)(A−3B) in coordinates X=A/B.
-/

namespace OMA.SemiMagicCubes.CubeProgressions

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
    (h : On 6 (-3) x t) (hr : x= -r^2) : False := by
  let a := r.num
  let b : ℤ := r.den
  have bq : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_ne_zero
  have ar : (a:ℚ)=r*b := (div_eq_iff bq).mp (by simpa [a,b] using r.num_div_den)
  have cp := reduced r
  have sq : IsSquare (((-a^4+6*a^2*b^2+3*b^4:ℤ):ℚ)) := by
    refine ⟨r*t*b^2,?_⟩
    push_cast; rw [ar]
    unfold On at h; rw [hr] at h
    linear_combination -(b:ℚ)^4*h
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  have eq := congrArg (fun z : ℤ => (z:ZMod 9)) hw
  push_cast at eq
  have tab : ∀ a b w : ZMod 9, -a^4+6*a^2*b^2+3*b^4=w*w →
      a.val%3=0 ∧ b.val%3=0 := by decide
  obtain ⟨da,db⟩ := tab _ _ _ eq
  have cv (c:ℤ) (hh : (c:ZMod 9).val%3=0) : (3:ℤ)∣c := by
    have := ZMod.val_intCast (n:=9) c
    omega
  exact (by decide : ¬IsUnit (3:ℤ)) (cp.isUnit_of_dvd' (cv a da) (cv b db))

/-- The two inverse isogenies give a rational half, up to X ↦ 3/X. -/
private theorem half {x t : ℚ} (hx : 0<x) (h : On (-3) 3 x t) :
    ∃ w s X : ℚ, 0<w ∧ On (-3) 3 w s ∧ (X=x ∨ X=3/x) ∧
      (w^2-3)^2=X*(4*w*(w^2-3*w+3)) := by
  obtain ⟨X,r,hX,hr,hp,H⟩ : ∃ X r : ℚ, (X=x ∨ X=3/x) ∧ X=r^2 ∧ 0<X ∧ On (-3) 3 X t := by
    rcases signed_choice (A := -3) (B := 3) (Or.inl rfl) hx.ne' (by exact_mod_cast h) with h'|h'
    · obtain ⟨r,hr|hr⟩ := h'
      · exact ⟨x,r,Or.inl rfl,hr,hx,h⟩
      · nlinarith [sq_nonneg r]
    · obtain ⟨r,hr|hr⟩ := h'
      · exact ⟨3/x,r,Or.inr rfl,hr,by positivity,invert_on hx.ne' h⟩
      · have : (0:ℚ)<3/x := by positivity
        norm_num at hr; nlinarith [sq_nonneg r]
  let u := 2*X-3+2*r*t
  let v := 2*X-3-2*r*t
  have uv : u*v= -3 := by
    unfold On at H
    dsimp [u,v]; rw [hr] at *
    linear_combination 4*H
  have un : u≠0 := by intro e; rw [e,zero_mul] at uv; norm_num at uv
  have U : On 6 (-3) u (2*r) := by
    unfold On
    dsimp [u,v] at uv ⊢
    rw [hr] at *
    linear_combination -uv
  have one (q : ℚ) (hq' : On 6 (-3) q (2*r)) (sq : SignedSquare q) :
      ∃ s : ℚ, s^4+(6-4*X)*s^2-3=0 := by
    obtain ⟨s,hs|hs⟩ := sq
    · refine ⟨s,?_⟩
      unfold On at hq'; rw [hs] at hq'; rw [hr]; linear_combination hq'
    · exact False.elim (not_negative_dual hq' hs)
  have hs : ∃ s : ℚ, s^4+(6-4*X)*s^2-3=0 := by
    rcases signed_choice (A:=6) (B:= -3) (Or.inr rfl) un (by exact_mod_cast U) with a|b
    · exact one u U a
    · exact one (-3/u) (invert_on un U) b
  obtain ⟨s,hs⟩ := hs
  let w := (s^2+3+2*r*s)/2
  let w' := (s^2+3-2*r*s)/2
  have ww : w*w'=3 := by dsimp [w,w']; rw [hr] at hs; linear_combination hs/4
  have nw : w≠0 := by intro e; rw [e,zero_mul] at ww; norm_num at ww
  have add : w+w'=s^2+3 := by dsimp [w,w']; ring
  have sub : w-w'=2*r*s := by dsimp [w,w']; ring
  have curve : On (-3) 3 w s := by unfold On; linear_combination w*add-ww
  have pos : 0<w := by
    unfold On at curve
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg s),sq_nonneg w]
  have e : w^2-3=2*r*s*w := by linear_combination w*sub+ww
  refine ⟨w,s,X,pos,curve,hX,?_⟩
  rw [e,hr]
  unfold On at curve
  linear_combination -4*r^2*w*curve

private def quartic (a b : ℤ) := a*b*(a-b)*(a-3*b)

private def PrimitiveTwo (a b : ℤ) : Prop := (a : ZMod 2) ≠ 0 ∨ (b : ZMod 2) ≠ 0

private def Level (n : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, b≠0 ∧ PrimitiveTwo a b ∧ x=(a:ℚ)/b ∧ (2:ℤ)^n ∣ quartic a b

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
  · rw [show quartic (3*b) a=quartic a b*9 by unfold quartic; ring]
    exact dvd_mul_of_dvd_left hd _

private theorem level_double {n : ℕ} {w X : ℚ} (wp : 0<w)
    (dbl : (w^2-3)^2=X*(4*w*(w^2-3*w+3))) (h : Level n w) : Level (n+1) X := by
  obtain ⟨a,b,hb,prim,ew,hd⟩ := h
  have ha : a≠0 := by rintro rfl; simp [ew] at wp
  let q := a^2-3*a*b+3*b^2
  let p := a^2-3*b^2
  have hq : 0<q := by dsimp [q]; nlinarith [sq_nonneg (2*a-3*b),sq_pos_of_ne_zero hb]
  have hden : 4*a*b*q≠0 := by apply mul_ne_zero _ hq.ne'; exact mul_ne_zero (mul_ne_zero (by decide) ha) hb
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
  have d : X=(p^2:ℤ)/(4*a*b*q:ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hden)).mpr
    rw [ew] at dbl
    field_simp at dbl
    dsimp [p,q]; push_cast
    linear_combination -dbl
  have step (c d : ℤ) (dn : d≠0) (pr : PrimitiveTwo c d)
      (ex : X=(c:ℚ)/d) (dv : 2*quartic a b ∣ quartic c d) : Level (n+1) X :=
    ⟨c,d,dn,pr,ex,(by rw [pow_succ']; exact (mul_dvd_mul_left 2 hd).trans dv)⟩
  by_cases both : (a : ZMod 2) ≠ 0 ∧ (b : ZMod 2) ≠ 0
  · have odd (x : ℤ) (h : (x:ZMod 2) ≠ 0) : ∃ k : ℤ, x = 2*k+1 := by
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).not.mp h
      exact ⟨x/2, by omega⟩
    obtain ⟨A,hA⟩ := odd a both.1
    obtain ⟨B,hB⟩ := odd b both.2
    let u := 2*A^2+2*A-6*B^2-6*B-1
    let v := A^2+A+3*B^2+3*B+1
    let c := u^2
    let e := a*b*q
    have e0 : e≠0 := mul_ne_zero (mul_ne_zero ha hb) hq.ne'
    have pu : p=2*u := by dsimp [p,u]; rw [hA,hB]; ring
    have diff : c-e=(a-b)*(a-3*b)*v := by dsimp [c,e,u,q,v]; rw [hA,hB]; ring
    have cu : (c:ZMod 2)=1 := by
      dsimp [c,u]; push_cast
      simp [show (2:ZMod 2)=0 by decide,show (6:ZMod 2)=0 by decide]
    have eu : (e:ZMod 2)=1 := by
      dsimp [e,q]; rw [hA,hB]; push_cast
      simp [show (2:ZMod 2)=0 by decide]
    have even : (2:ℤ)∣ c-3*e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast; rw [cu,eu]; decide)
    obtain ⟨m,hm⟩ := even
    apply step c e e0 (Or.inl (cu ▸ one_ne_zero)) _ _
    · rw [d,pu]
      dsimp [c,e]; push_cast
      field_simp; ring
    · refine ⟨c*q*v*m,?_⟩
      unfold quartic
      rw [diff,hm]; dsimp [e]; ring
  · have cu : ((p^2:ℤ):ZMod 2) ≠ 0 := by
      unfold PrimitiveTwo at prim
      dsimp [p]; push_cast
      exact (by decide : ∀ a b : ZMod 2, (a≠0 ∨ b≠0) → ¬(a≠0 ∧ b≠0) →
        (a^2-3*b^2)^2≠0) _ _ prim both
    apply step (p^2) (4*a*b*q) hden (Or.inl cu) d
    refine ⟨2*q*p^2*(a^2+3*b^2)*(p^2-3*(4*a*b*q)),?_⟩
    unfold quartic
    have e : p^2-4*a*b*q=(a-b)*(a-3*b)*(a^2+3*b^2) := by dsimp [p,q]; ring
    rw [e]; ring

private theorem every_level (n : ℕ) : ∀ {x t}, 0<x → On (-3) 3 x t → Level n x := by
  induction n with
  | zero => exact fun {x _} _ _ => level_zero x
  | succ n ih =>
    intro x t hx h
    obtain ⟨w,s,X,hw,hws,choice,dbl⟩ := half hx h
    have hd := level_double hw dbl (ih hw hws)
    rcases choice with rfl|rfl
    · exact hd
    · simpa [hx.ne'] using level_invert (div_ne_zero (by norm_num) hx.ne') hd

private theorem level_reduced {x : ℚ} {n : ℕ} (h : Level n x) :
    (2:ℤ)^n ∣ quartic x.num (x.den:ℤ) := by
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
  have e : quartic a b=k^4*quartic x.num x.den := by rw [ka,kb]; unfold quartic; ring
  rw [e] at hd
  exact (cp.pow_left.pow_right).dvd_of_dvd_mul_left hd

/-- All positive abscissae of y²=X(X²−3X+3), with t=y/X. -/
theorem descent_abscissae {x t : ℚ} (hx : 0<x) (h : x^2-3*x+3=x*t^2) : x=1 ∨ x=3 := by
  have on : On (-3) 3 x t := by unfold On; linear_combination h
  let q := quartic x.num (x.den:ℤ)
  have hv := (padicValInt_dvd_iff (p:=2) (padicValInt 2 q+1) q).mp
    (level_reduced (every_level _ hx on))
  have hz : q=0 := by rcases hv with hf|hv <;> omega
  have hn : x.num≠0 := Rat.num_ne_zero.mpr hx.ne'
  have hd : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  simp only [q,quartic,mul_eq_zero,sub_eq_zero] at hz
  have dx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  rcases hz with ((a|b)|c)|d
  · contradiction
  · contradiction
  · left; calc x=(x.num:ℚ)/x.den := x.num_div_den.symm
               _=1 := by rw [c]; push_cast; field_simp
  · right; calc x=(x.num:ℚ)/x.den := x.num_div_den.symm
                _=3 := by rw [d]; push_cast; field_simp

#print axioms descent_abscissae
private theorem mod_seven (r : ℚ) : ¬(r^3=4 ∨ r^3-6*r^2=4) := by
  intro h
  let a := r.num
  let b : ℤ := r.den
  have bq : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_ne_zero
  have ar : (a:ℚ)=r*b := (div_eq_iff bq).mp (by simpa [a,b] using r.num_div_den)
  have he : a^3=4*b^3 ∨ a^3-6*a^2*b=4*b^3 := by
    rcases h with h|h
    · left; apply (Int.cast_injective (α:=ℚ)); push_cast; rw [ar]; linear_combination (b:ℚ)^3*h
    · right; apply (Int.cast_injective (α:=ℚ)); push_cast; rw [ar]; linear_combination (b:ℚ)^3*h
  have hh : (a:ZMod 7)^3=4*(b:ZMod 7)^3 ∨
      (a:ZMod 7)^3-6*(a:ZMod 7)^2*b=4*(b:ZMod 7)^3 := by
    rcases he with e|e
    · left; exact_mod_cast congrArg (Int.cast (R:=ZMod 7)) e
    · right; exact_mod_cast congrArg (Int.cast (R:=ZMod 7)) e
  have tab : ∀ a b : ZMod 7, (a^3=4*b^3 ∨ a^3-6*a^2*b=4*b^3) → a=0 ∧ b=0 := by decide
  obtain ⟨av,bv⟩ := tab _ _ hh
  exact (by decide : ¬ IsUnit (7:ℤ)) ((reduced r).isUnit_of_dvd'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp av) ((ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp bv))

/-- The transformation to the curve of the descent also treats rational roots of mixed signs. -/
theorem one_plus_three_square {r s : ℚ} (h : r^3=1+3*s^2) : s=0 := by
  by_contra sn
  have gr : 1<r := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    (by nlinarith [sq_pos_of_ne_zero sn])
  have rn : r≠0 := by linarith
  let u := (r^3-4)/(3*r^2)
  let y := s*(r^3+8)/(3*r^3)
  have yy : y^2=u^3+1 := by
    dsimp [u,y]
    field_simp
    linear_combination -(r^3+8)^2*h
  have xp : 0 < u+1 := by
    dsimp [u]
    rw [div_add_one (by positivity : 3*r^2≠0)]
    apply div_pos _ (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr gr) (sq_pos_of_pos (by linarith : 0<r+2))]
  have ex : (u+1)^2-3*(u+1)+3=(u+1)*(y/(u+1))^2 := by
    field_simp [xp.ne']; linear_combination -yy
  rcases descent_abscissae xp ex with x|x <;> dsimp [u] at x <;> field_simp at x
  · exact mod_seven r (Or.inl (by linarith))
  · exact mod_seven r (Or.inr (by linarith))

/-- Complete signed classification, including all rescalings of (−1,0,1). -/
theorem rational_cube_progression {a b c : ℚ} :
    a^3+c^3=2*b^3 ↔ (a=b ∧ b=c) ∨ (b=0 ∧ a= -c) := by
  constructor
  · intro h
    by_cases hz : a+c=0
    · right; have e : a= -c := by linarith
      refine ⟨?_,e⟩
      apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      rw [e] at h; linear_combination -h/2
    · have eq : (2*b/(a+c))^3 = 1+3*((c-a)/(a+c))^2 := by
        field_simp; linear_combination -4*h
      have eq' := (div_eq_zero_iff.mp (one_plus_three_square eq)).resolve_right hz
      have e : c=a := by linarith
      rw [e] at h
      have ab := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
        (show a^3=b^3 by linarith)
      exact Or.inl ⟨ab,ab.symm.trans e.symm⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring

/-- Distinct positive rational cubes cannot form a three-term arithmetic progression. -/
theorem no_positive_rational_cube_progression {a b c : ℚ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    a^3+c^3 ≠ 2*b^3 := by
  intro h
  rcases rational_cube_progression.mp h with ⟨_,e⟩|⟨e,_⟩
  · exact hbc.ne e
  · exact (ha.trans hab).ne' e

theorem no_positive_integer_cube_progression {a b c : ℤ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    a^3+c^3 ≠ 2*b^3 := by
  intro h
  exact no_positive_rational_cube_progression (a:=(a:ℚ)) (b:=(b:ℚ)) (c:=(c:ℚ)) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast h)

def CubeValue (z : ℚ) : Prop := ∃ r : ℚ, r^3=z

/-- An intersection of two distinct translates of any common offset family of signed cubes
can occur only at zero. No ordering or injectivity of the offset indices is needed. -/
theorem shared_value_zero {I : Type*} (o : I → ℚ) {x y : ℚ} (hxy : x≠y)
    (hx : ∀ i, CubeValue (x+o i)) (hy : ∀ i, CubeValue (y+o i))
    {i j : I} (same : x+o i=y+o j) : x+o i=0 := by
  obtain ⟨a,ha⟩ := hx j
  obtain ⟨b,hb⟩ := hx i
  obtain ⟨c,hc⟩ := hy i
  have e : a^3+c^3=2*b^3 := by linarith
  rcases rational_cube_progression.mp e with ⟨ab,bc⟩|⟨bz,_⟩
  · rw [ab,bc] at ha; exact False.elim (hxy (by linarith))
  · simpa [bz] using hb.symm

/-- Two differently translated triples of positive rational cubes are pairwise disjoint. -/
theorem disjoint_translates {I : Type*} (o : I → ℚ) {x y : ℚ} (hxy : x≠y)
    (hx : ∀ i, CubeValue (x+o i)) (hy : ∀ i, CubeValue (y+o i))
    (nz : ∀ i, x+o i ≠ 0) :
    Disjoint (Set.range (fun i => x+o i)) (Set.range (fun i => y+o i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact nz i (shared_value_zero o hxy hx hy hj.symm)

/-- With distinct bases and offsets, the nonzero rational cube cells are all distinct. -/
theorem translated_cells_injective {I J : Type*} (x : I → ℚ) (o : J → ℚ)
    (bx : Function.Injective x) (ofst : Function.Injective o)
    (cubes : ∀ i j, CubeValue (x i+o j)) (nz : ∀ i j, x i+o j ≠ 0) :
    Function.Injective (fun t : I × J => x t.1+o t.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change x i+o j=x k+o l at h
  by_cases e : x i=x k
  · obtain rfl := bx e
    exact Prod.ext rfl (ofst (by linarith))
  · exact False.elim (nz i j (shared_value_zero o e (cubes i) (cubes k) h))

/-- Three distinct positive starts with cube values at the offsets 0,p,q give nine
distinct values, exactly as in the translated-triple formulation. -/
theorem nine_distinct_cells (x : Fin 3 → ℚ) (bx : Function.Injective x) (xp : ∀ i, 0<x i)
    {p q : ℚ} (hp : 0<p) (hpq : p<q)
    (rows : ∀ i, CubeValue (x i) ∧ CubeValue (x i+p) ∧ CubeValue (x i+q)) :
    (Finset.univ.image (fun t : Fin 3 × Fin 3 => x t.1+![0,p,q] t.2)).card=9 := by
  let o : Fin 3 → ℚ := ![0,p,q]
  have om : StrictMono o := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i
    exacts [hp,hpq])
  have cc (i j) : CubeValue (x i+o j) := by
    fin_cases j
    · change CubeValue (x i+0); simpa using (rows i).1
    · exact (rows i).2.1
    · exact (rows i).2.2
  have nn (i j) : x i+o j ≠ 0 := by
    have nonneg : 0 ≤ o j := om.monotone (Fin.zero_le j)
    exact (add_pos_of_pos_of_nonneg (xp i) nonneg).ne'
  rw [Finset.card_image_of_injective _ (translated_cells_injective x o bx om.injective cc nn)]
  decide

#print axioms nine_distinct_cells
#print axioms one_plus_three_square
#print axioms rational_cube_progression
#print axioms no_positive_rational_cube_progression
#print axioms no_positive_integer_cube_progression
#print axioms shared_value_zero
#print axioms disjoint_translates
#print axioms translated_cells_injective

end OMA.SemiMagicCubes.CubeProgressions
