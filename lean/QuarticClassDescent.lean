import SmoothClassDescent

/-! # Descent on the quartics u⁴+c=v²

An affine rational point gives a primitive integral equation
`z² = a⁴ + c*b⁴`. For each of the three coefficients 12, 108 and 27, the
two consecutive factorizations below give a new positive ordinate strictly
smaller than z. The residue calculations select the fourth-power factors;
strong induction on z completes the global obstruction.

Build this module and its imports with `lake build +QuarticClassDescent`.
-/

namespace OMA.SemiMagicCubes.QuarticClassDescent

open SmoothClassDescent

private def Split (r s A B : ℤ) : Prop :=
  ∃ x y : ℤ, 0<x ∧ 0<y ∧ IsCoprime x y ∧ r=A*x^4 ∧ s=B*y^4

private theorem fourth_factor {r s t : ℤ} (hr : 0<r) (cop : IsCoprime r s) (e : r*s=t^4) :
    ∃ x : ℤ, 0<x ∧ r=x^4 := by
  have ec := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_pow] at ec
  have gc := Int.isCoprime_iff_nat_coprime.mp cop
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd r.natAbs s.natAbs) by
    change IsUnit (r.natAbs.gcd s.natAbs); rw [gc.gcd_eq_one]; exact isUnit_one) ec
  have h : r=(u:ℤ)^4 := by
    have E:= congrArg (fun x:ℕ => (x:ℤ)) hu
    simpa [Int.natCast_natAbs,abs_of_pos hr] using E
  exact ⟨u, by have : u≠0 := by rintro rfl; simp at h; omega
               positivity, h⟩

private theorem split_of_dvd {r s A B t : ℤ} (hr : 0<r) (hs : 0<s) (hA : 0<A) (hB : 0<B)
    (cop : IsCoprime r s) (da : A∣r) (db : B∣s) (e : r*s=(A*B)*t^4) : Split r s A B := by
  obtain ⟨R,rfl⟩ := da
  obtain ⟨S,rfl⟩ := db
  have cop' := cop.of_mul_left_right.of_mul_right_right
  have E : R*S=t^4 := by
    apply (mul_left_cancel₀ (mul_ne_zero hA.ne' hB.ne'))
    linear_combination e
  obtain ⟨x,hx,hR⟩ := fourth_factor (pos_of_mul_pos_right hr hA.le) cop' E
  obtain ⟨y,hy,hS⟩ := fourth_factor (pos_of_mul_pos_right hs hB.le) cop'.symm (mul_comm R S ▸ E)
  rw [hR,hS] at cop'
  exact ⟨x,y,hx,hy,(IsCoprime.pow_iff (by decide) (by decide)).mp cop',by rw [hR],by rw [hS]⟩

private theorem prime_slot {p r s : ℤ} {e : ℕ} (pp : Prime p) (he : e≠0) (cop : IsCoprime r s)
    (dvd : p^e∣r*s) : p^e∣r ∨ p^e∣s := by
  rcases pp.dvd_mul.mp (dvd_trans (dvd_pow_self p he) dvd) with dr|ds
  · exact Or.inl ((cop.of_isCoprime_of_dvd_left dr).pow_left.dvd_of_dvd_mul_right dvd)
  · exact Or.inr ((cop.symm.of_isCoprime_of_dvd_left ds).pow_left.dvd_of_dvd_mul_left dvd)

private theorem k_slot {k r s : ℤ} (hk : k=3 ∨ k=27) (cop : IsCoprime r s) (dvd : k∣r*s) :
    k∣r ∨ k∣s := by
  have prime : Prime (3:ℤ) := by norm_num
  rcases hk with rfl|rfl
  · exact prime.dvd_mul.mp dvd
  · exact prime_slot (e:=3) prime (by decide) cop dvd

private theorem split_k {k r s t : ℤ} (hk : k=3 ∨ k=27) (hr : 0<r) (hs : 0<s)
    (cop : IsCoprime r s) (e : r*s=k*t^4) :
    Split r s 1 k ∨ Split r s k 1 := by
  have kp : 0<k := by rcases hk with rfl|rfl <;> decide
  rcases k_slot hk cop (e ▸ dvd_mul_right ..) with dr|ds
  · exact Or.inr (split_of_dvd hr hs kp (by decide) cop dr (one_dvd _) (by simpa using e))
  · exact Or.inl (split_of_dvd hr hs (by decide) kp cop (one_dvd _) ds (by simpa using e))

private theorem split_four_k {k r s t : ℤ} (hk : k=3 ∨ k=27) (hr : 0<r) (hs : 0<s)
    (cop : IsCoprime r s) (e : r*s=(4*k)*t^4) :
    Split r s 1 (4*k) ∨ Split r s (4*k) 1 ∨ Split r s 4 k ∨ Split r s k 4 := by
  have kp : 0<k := by rcases hk with rfl|rfl <;> decide
  have ck : IsCoprime 4 k := by rcases hk with rfl|rfl <;> norm_num [Int.isCoprime_iff_gcd_eq_one]
  have d := e ▸ dvd_mul_right (4*k) (t^4)
  have d₄ := prime_slot (p:=2) (e:=2) (by norm_num) (by decide) cop (dvd_trans (dvd_mul_right 4 k) d)
  have dₖ := k_slot hk cop (dvd_trans (dvd_mul_left k 4) d)
  rcases d₄ with a|a <;> rcases dₖ with b|b
  · exact Or.inr (Or.inl (split_of_dvd hr hs (by positivity) (by decide) cop (ck.mul_dvd a b)
      (one_dvd _) (by simpa using e)))
  · exact Or.inr (Or.inr (Or.inl (split_of_dvd hr hs (by decide) kp cop a b e)))
  · exact Or.inr (Or.inr (Or.inr (split_of_dvd (t:=t) hr hs kp (by decide) cop b a (by linear_combination e))))
  · exact Or.inl (split_of_dvd hr hs (by decide) (by positivity) cop (one_dvd _) (ck.mul_dvd a b)
      (by simpa using e))

theorem global_control : (7/4:ℚ)^4+15=(79/16:ℚ)^2 := by norm_num

private def Coeff (c : ℤ) : Prop := c=12 ∨ c=108 ∨ c= -3 ∨ c= -27 ∨ c=27

private theorem primitive_at {a b : ℤ} {p : ℕ} (cop : IsCoprime a b) (hp : ¬IsUnit (p:ℤ)) :
    (a:ZMod p)≠0 ∨ (b:ZMod p)≠0 := by
  by_contra! H
  exact hp (cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H.2))

private theorem residues_two {a b z c : ℤ} (cop : IsCoprime a b) (C : Coeff c)
    (eq : z^2=a^4+c*b^4) : (a:ZMod 2)=1 ∧ (b:ZMod 2)=0 ∧ (z:ZMod 2)=1 := by
  let red := ZMod.castHom (by decide : 2∣16) (ZMod 2)
  have pow4 : ∀ x : ZMod 16, (red x=0 ∧ x^4=0) ∨ (red x=1 ∧ x^4=1) := by decide
  have pow2 : ∀ x : ZMod 16, (red x=0 ∧ (x^2=0 ∨ x^2=4)) ∨
      (red x=1 ∧ (x^2=1 ∨ x^2=9)) := by decide
  have A:=pow4 (a:ZMod 16)
  have B:=pow4 (b:ZMod 16)
  have Z:=pow2 (z:ZMod 16)
  simp only [red,map_intCast] at A B Z
  have p:=primitive_at (p:=2) cop (by decide)
  have e:=congrArg (fun x:ℤ => (x:ZMod 16)) eq
  push_cast at e
  rcases A with ⟨ar,av⟩|⟨ar,av⟩ <;> rcases B with ⟨br,bv⟩|⟨br,bv⟩ <;>
    rcases Z with ⟨zr,zv|zv⟩|⟨zr,zv|zv⟩ <;>
    first | exact ⟨ar,br,zr⟩ | exact False.elim (p.elim (· ar) (· br)) |
      (exfalso; rw [av,bv,zv] at e; rcases C with rfl|rfl|rfl|rfl|rfl <;> revert e <;> decide)

private theorem unit_three {a b z c : ℤ} (cop : IsCoprime a b) (C : Coeff c)
    (eq : z^2=a^4+c*b^4) : (a:ZMod 3)≠0 := by
  intro A
  have B := (primitive_at (p:=3) cop (by decide)).resolve_left (not_not.mpr A)
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp A
  have B4 : ((b^4-1:ℤ):ZMod 3)=0 := by
    push_cast
    exact (show ∀ x:ZMod 3, x≠0 → x^4-1=0 by decide) _ B
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp B4
  change b^4-1=3*v at hv
  have bad (p : ℕ) (r : ℤ) (dvd : (p:ℤ)∣z^2-r)
      (table : ∀ x : ZMod p, x^2≠(r:ZMod p)) : False := by
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
    push_cast at E
    exact table _ (sub_eq_zero.mp E)
  rcases C with rfl|rfl|rfl|rfl|rfl
  · exact bad 9 3 ⟨9*u^4+4*v+1,by linear_combination eq+12*hv⟩ (by decide)
  · exact bad 81 27 ⟨u^4+4*v+1,by linear_combination eq+108*hv⟩ (by decide)
  · exact bad 9 (-3) ⟨9*u^4-v,by linear_combination eq-3*hv⟩ (by decide)
  · exact bad 81 (-27) ⟨u^4-v,by linear_combination eq-27*hv⟩ (by decide)
  · exact bad 81 27 ⟨u^4+v,by linear_combination eq+27*hv⟩ (by decide)

private theorem coprime_ordinate {a b z c : ℤ} (cop : IsCoprime a b) (C : Coeff c)
    (eq : z^2=a^4+c*b^4) : IsCoprime a z := by
  have A := (residues_two cop C eq).1
  have B := unit_three cop C eq
  have na : ¬(2:ℤ)∣a := fun h => by rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h] at A; contradiction
  have nb : ¬(3:ℤ)∣a := fun h => B ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have a2 : IsCoprime a 2 := ⟨1,-(a/2),by omega⟩
  have a3 : IsCoprime a 3 := by
    by_cases h : a%3=1
    · exact ⟨1,-(a/3),by omega⟩
    · exact ⟨-1,a/3+1,by omega⟩
  have a4 : IsCoprime a 4 := a2.pow_right (n:=2)
  have a27 : IsCoprime a 27 := a3.pow_right (n:=3)
  have ac : IsCoprime a c := by
    rcases C with rfl|rfl|rfl|rfl|rfl
    · exact a4.mul_right a3
    · exact a4.mul_right a27
    · exact a3.neg_right
    · exact a27.neg_right
    · exact a27
  apply (IsCoprime.pow_right_iff (by decide : 0<2)).mp
  rw [eq,show a^4+c*b^4=c*b^4+a*a^3 by ring]
  exact (ac.mul_right cop.pow_right).add_mul_left_right _

private theorem halves_coprime {a z r s : ℤ} (cop : IsCoprime a z) (sub : r-s=a^2)
    (add : r+s=z) : IsCoprime r s := by
  obtain ⟨x,y,e⟩:= cop.pow_left (m:=2)
  refine ⟨x+y,y-x,?_⟩
  linear_combination e+x*sub+y*add

private theorem halves_coprime' {a z r s : ℤ} (cop : IsCoprime a z) (sub : r-s=z)
    (add : r+s=a^2) : IsCoprime r s := by
  obtain ⟨x,y,e⟩:= cop.pow_left (m:=2)
  refine ⟨x+y,x-y,?_⟩
  linear_combination e+x*add+y*sub

private theorem halves {u v : ℤ} (hv : 0<v) (hlt : v<u) (par : u%2=v%2) :
    ∃ r s : ℤ, 0<r ∧ 0<s ∧ r+s=u ∧ r-s=v := by
  exact ⟨(u+v)/2,(u-v)/2,by omega,by omega,by omega,by omega⟩

private theorem odd_int {u : ℤ} (h : (u:ZMod 2)=1) : u%2=1 := by
  have nd : ¬(2:ℤ)∣u := by intro d; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d] at h; contradiction
  omega

private theorem odd_sq {u : ℤ} (h : u%2=1) : u^2%2=1 := by
  rw [pow_two,Int.mul_emod,h]; decide

private theorem split_positive {a b z c : ℤ} (ha : 0<a) (hb : 0<b) (hz : 0<z) (cp : 0<c)
    (cop : IsCoprime a b) (C : Coeff c) (eq : z^2=a^4+c*b^4) :
    ∃ r s : ℤ, 0<r ∧ 0<s ∧ IsCoprime r s ∧ r+s=z ∧ r-s=a^2 ∧ 4*(r*s)=c*b^4 := by
  obtain ⟨oa,_,oz⟩:=residues_two cop C eq
  have az : a^2<z := by
    by_contra! e
    have q : z^2≤(a^2)^2 := by gcongr
    nlinarith only [q,eq,mul_pos cp (pow_pos hb 4)]
  obtain ⟨r,s,hr,hs,add,sub⟩ := halves (sq_pos_of_pos ha) az
    ((odd_int oz).trans (odd_sq (odd_int oa)).symm)
  refine ⟨r,s,hr,hs,halves_coprime (coprime_ordinate cop C eq) sub add,add,sub,?_⟩
  linear_combination (r+s+z)*add-(r-s+a^2)*sub+eq

private theorem diff_forces_first {a r s : ℤ}
    (diff : r-s=a^2) (three : (a:ZMod 3)≠0) (dv : 3∣r)
    (sq : IsSquare s) : False := by
  obtain ⟨y,hy⟩:=sq
  have eq:=congrArg (fun n:ℤ => (n:ZMod 3)) diff
  have rz := (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mpr dv
  rw [hy] at eq
  push_cast at eq
  rw [rz] at eq
  exact (show ∀ a y : ZMod 3, a≠0 → 0-y*y≠a^2 by decide) _ _ three eq

private theorem bad_sum {k a x y : ℤ} (hk : k=3 ∨ k=27) (odd : a%2=1) :
    a^2≠4*x^4+k*y^4 := by
  intro E
  have a4 : (a:ZMod 4)^2=1 := by
    have one : (a:ZMod 2)=1 := by
      have d : (2:ℤ)∣a-1 := by omega
      have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
      push_cast at zero; exact sub_eq_zero.mp zero
    apply (show ∀ t:ZMod 4, (ZMod.castHom (by decide : 2∣4) (ZMod 2)) t=1 → t^2=1 by decide) (a:ZMod 4)
    simpa using one
  have ee:=congrArg (fun n:ℤ => (n:ZMod 4)) E
  push_cast at ee
  rw [a4] at ee
  have tab : ∀ y x : ZMod 4, (1:ZMod 4)≠4*x^4+3*y^4 ∧ 1≠4*x^4+27*y^4 := by decide
  rcases hk with rfl|rfl
  · exact (tab _ _).1 ee
  · exact (tab _ _).2 ee

/-- For c=4k, the halves of z±a² yield a²=x⁴−ky⁴. The halves of
x²±a yield x²=u⁴+4kv⁴. Thus the next positive ordinate is x<z. -/
private theorem four_k_step {k a b z : ℤ} (hk : k=3 ∨ k=27) (ha : 0<a) (hb : 0<b)
    (hz : 0<z) (cop : IsCoprime a b) (eq : z^2=a^4+(4*k)*b^4) :
    ∃ u v w : ℤ, 0<u ∧ 0<v ∧ 0<w ∧ w<z ∧ IsCoprime u v ∧ w^2=u^4+(4*k)*v^4 := by
  have cp : 0<k := by rcases hk with rfl|rfl <;> decide
  have C : Coeff (4*k) := by rcases hk with rfl|rfl <;> unfold Coeff <;> norm_num
  obtain ⟨r,s,hr,hs,rs,add,sub,prod⟩:=split_positive ha hb hz (by positivity) cop C eq
  have E : r*s=k*b^4 := by
    apply (mul_left_cancel₀ (by decide : (4:ℤ)≠0))
    linear_combination prod
  rcases split_k hk hr hs rs E with good|bad
  swap
  · obtain ⟨x,y,_,_,_,R,S⟩ := bad
    exfalso
    apply diff_forces_first sub (unit_three cop C eq)
    · rw [R]; exact dvd_mul_of_dvd_left (by rcases hk with rfl|rfl <;> decide) _
    · rw [S]; exact ⟨y^2,by ring⟩
  obtain ⟨x,y,hx,hy,xy,R,S⟩ := good
  rw [one_mul] at R
  have en : a^2=x^4+(-k)*y^4 := by rw [←sub,R,S]; ring
  have N : Coeff (-k) := by rcases hk with rfl|rfl <;> unfold Coeff <;> norm_num
  obtain ⟨ox,ey,oa⟩ := residues_two xy N en
  have lt : a<x^2 := by
    by_contra! e
    have q : (x^2)^2≤a^2 := by gcongr
    nlinarith only [q,en,mul_pos cp (pow_pos hy 4)]
  obtain ⟨p,q,hp,hq,sum,diff⟩ := halves ha lt ((odd_sq (odd_int ox)).trans (odd_int oa).symm)
  have pq := halves_coprime' (coprime_ordinate xy N en) diff sum
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ey
  change y=2*v at hv
  have E' : p*q=(4*k)*v^4 := by
    rw [hv] at en
    apply (mul_left_cancel₀ (by decide : (4:ℤ)≠0))
    linear_combination (p+q+x^2)*sum-(p-q+a)*diff-en
  have less : x<z := by
    have low := Int.le_self_sq x
    have low' := Int.le_self_sq (x^2)
    rw [R] at add
    nlinarith only [add,hs,low,low']
  rcases split_four_k hk hp hq pq E' with h|h|h|h
  · obtain ⟨u,v,hu,hv,co,P,Q⟩ := h
    exact ⟨u,v,x,hu,hv,hx,less,co,by rw [←sum,P,Q]; ring⟩
  · obtain ⟨v,u,hv,hu,co,P,Q⟩ := h
    exact ⟨u,v,x,hu,hv,hx,less,co.symm,by rw [←sum,P,Q]; ring⟩
  · obtain ⟨u,v,_,_,_,P,Q⟩ := h
    exact False.elim (bad_sum (x:=u) (y:=v) hk (odd_int ox) (by rw [←sum,P,Q]))
  · obtain ⟨v,u,_,_,_,P,Q⟩ := h
    exact False.elim (bad_sum (x:=u) (y:=v) hk (odd_int ox) (by rw [←sum,P,Q]; ring))

#print axioms four_k_step

private def Descent (c : ℤ) : Prop := ∀ a b z : ℤ, 0<a → 0<b → 0<z → IsCoprime a b →
  z^2=a^4+c*b^4 → ∃ u v w : ℤ, 0<u ∧ 0<v ∧ 0<w ∧ w<z ∧ IsCoprime u v ∧ w^2=u^4+c*v^4

private theorem exclusion_of_descent {c : ℤ} (hc : 0<c) (step : Descent c) : QuarticExclusion c := by
  have empty (N : ℕ) (a b : ℤ) (ha : 0<a) (hb : 0<b) (hz : 0<N) (cop : IsCoprime a b)
      (e : (N:ℤ)^2=a^4+c*b^4) : False := by
    induction N using Nat.strong_induction_on generalizing a b with
    | h N ih =>
      obtain ⟨u,v,w,hu,hv,hw,lt,cp,eq⟩:=step a b N ha hb (by exact_mod_cast hz) cop e
      exact ih w.toNat (by omega) u v hu hv (by omega) cp (by simpa [Int.toNat_of_nonneg hw.le] using eq)
  intro u v eq
  by_contra hu
  let a := |u.num|
  let b : ℤ := u.den
  have ha : 0<a := abs_pos.mpr (Rat.num_ne_zero.mpr hu)
  have hb : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have cop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b,Int.natAbs_abs] using u.reduced)
  have d : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have un : (u.num:ℚ)=u*b := (div_eq_iff d).mp (by simpa [b] using u.num_div_den)
  have p4 : a^4=u.num^4 := by dsimp [a]; rw [show 4=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
  have square : IsSquare (a^4+c*b^4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨v*(b:ℚ)^2,?_⟩
    rw [p4]; push_cast; rw [un]
    linear_combination (b:ℚ)^4*eq
  obtain ⟨z,e⟩:=square
  have ez : |z|^2=a^4+c*b^4 := by rw [sq_abs,pow_two]; exact e.symm
  have hz : 0 < |z| := by
    apply abs_pos.mpr
    rintro rfl
    have positive := add_pos (pow_pos ha 4) (mul_pos hc (pow_pos hb 4))
    rw [e] at positive
    simp at positive
  exact empty (|z|).toNat a b ha hb (by omega) cop (by simpa only [Int.toNat_of_nonneg hz.le] using ez)

theorem exclusion_four_k (k : ℤ) (hk : k=3 ∨ k=27) : QuarticExclusion ((4*k:ℤ):ℚ) := by
  apply exclusion_of_descent (by rcases hk with rfl|rfl <;> decide)
  intro a b z ha hb hz cop eq
  exact four_k_step hk ha hb hz cop eq

theorem exclusion_twelve : QuarticExclusion 12 := by
  convert exclusion_four_k 3 (Or.inl rfl) using 1; norm_num

theorem exclusion_one_hundred_eight : QuarticExclusion 108 := by
  convert exclusion_four_k 27 (Or.inr rfl) using 1; norm_num

#print axioms exclusion_twelve
#print axioms exclusion_one_hundred_eight
#print axioms exclusion_four_k

private theorem finish_twenty_seven {p q w b : ℤ} (hp : 0<p) (hq : 0<q) (cop : IsCoprime p q)
    (add : p+q=w^2) (prod : p*q=27*b^4) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ IsCoprime u v ∧ w^2=u^4+27*v^4 := by
  rcases split_k (Or.inr rfl) hp hq cop prod with h|h
  · obtain ⟨u,v,hu,hv,cp,P,Q⟩ := h
    exact ⟨u,v,hu,hv,cp,by rw [←add,P,Q]; ring⟩
  · obtain ⟨v,u,hv,hu,cp,P,Q⟩ := h
    exact ⟨u,v,hu,hv,cp.symm,by rw [←add,P,Q]; ring⟩

private theorem sum_diff_coprime {x y : ℤ} (h : IsCoprime x y) (odd : (x+y)%2=1) :
    IsCoprime (x+y) (x-y) := by
  have c2 : IsCoprime (x+y) 2 := ⟨1,-((x+y)/2),by omega⟩
  have cy : IsCoprime (x+y) y := by simpa using h.add_mul_right_left 1
  have H := (IsCoprime.mul_sub_left_right_iff (x:=x+y) (y:=2*y) (z:=1)).mpr (c2.mul_right cy)
  rwa [show (x+y)*1-2*y=x-y by ring] at H

/-- For c=27, the two surviving splittings give a²=x⁴−108y⁴ or
a²=4x⁴−27y⁴. Recombining the next factorization gives ordinate x or 2x. -/
private theorem twenty_seven_step : Descent 27 := by
  intro a b z ha hb hz cop eq
  have C : Coeff 27 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨r,s,hr,hs,rs,add,sub,prod⟩:=split_positive ha hb hz (by decide) cop C eq
  obtain ⟨oa,eb,_⟩:=residues_two cop C eq
  obtain ⟨b',hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eb
  change b=2*b' at hb'
  have E : r*s=(4*27)*b'^4 := by
    rw [hb'] at prod
    apply (mul_left_cancel₀ (by decide : (4:ℤ)≠0))
    linear_combination prod
  have ra : IsCoprime r a := by
    apply (IsCoprime.pow_right_iff (by decide : 0<2)).mp
    rw [←sub]
    simpa using (IsCoprime.mul_sub_left_right_iff (x:=r) (y:=s) (z:=1)).mpr rs
  have lt_root (X y : ℤ) (hX : 0<X) (hy : 0<y) (H : a^2=X^2-27*y^4) : a<X := by
    by_contra! h
    have V : X^2≤a^2 := by gcongr
    nlinarith only [H,V,pow_pos hy 4]
  have block := diff_forces_first sub (unit_three cop C eq)
  rcases split_four_k (Or.inr rfl) hr hs rs E with h|h|h|h
  · obtain ⟨x,y,hx,hy,_,R,S⟩:=h
    rw [one_mul] at R
    have co : IsCoprime x a := (IsCoprime.pow_left_iff (by decide : 0<4)).mp (R ▸ ra)
    have lt : a<x^2 := by
      by_contra! h
      have V : (x^2)^2≤a^2 := by gcongr
      rw [R,S] at sub
      nlinarith only [sub,V,pow_pos hy 4]
    have oddx : x%2=1 := by
      by_contra! H
      obtain ⟨w,hw⟩ : (2:ℤ)∣x := by omega
      have de : (2:ℤ)∣a^2 := ⟨8*w^4-54*y^4,by rw [←sub,R,S,hw]; ring⟩
      have odda := odd_sq (odd_int oa)
      omega
    obtain ⟨p,q,hp,hq,asum,adiff⟩:=halves ha lt ((odd_sq oddx).trans (odd_int oa).symm)
    have pq:=halves_coprime' co adiff asum
    have e : p*q=27*y^4 := by
      rw [R,S] at sub
      apply (mul_left_cancel₀ (by decide : (4:ℤ)≠0))
      linear_combination (p+q+x^2)*asum-(p-q+a)*adiff+sub
    obtain ⟨u,v,hu,hv,uv,ee⟩:=finish_twenty_seven hp hq pq asum e
    refine ⟨u,v,x,hu,hv,hx,?_,uv,ee⟩
    rw [R] at add
    nlinarith only [add,hs,Int.le_self_sq x,Int.le_self_sq (x^2)]
  · obtain ⟨x,y,_,_,_,R,S⟩:=h
    exact False.elim (block ⟨36*x^4,by rw [R]; ring⟩ (by rw [S]; exact ⟨y^2,by ring⟩))
  · obtain ⟨x,y,hx,hy,_,R,S⟩:=h
    let X := 2*x^2
    have RR : r=X^2 := by dsimp [X]; rw [R]; ring
    have co := (IsCoprime.pow_left_iff (by decide : 0<2)).mp (RR ▸ ra)
    have en : a^2=X^2-27*y^4 := by rw [←sub,RR,S]
    have hX : 0<X := by dsimp [X]; positivity
    have lt:=lt_root X y hX hy en
    have odd : (X+a)%2=1 := by dsimp [X]; have :=odd_int oa; omega
    have pq:=sum_diff_coprime co odd
    have s2 : (X+a)+(X-a)=(2*x)^2 := by dsimp [X]; ring
    have p2 : (X+a)*(X-a)=27*y^4 := by linear_combination -en
    obtain ⟨u,v,hu,hv,uv,ee⟩:=finish_twenty_seven (by omega) (by omega) pq s2 p2
    refine ⟨u,v,2*x,hu,hv,by omega,?_,uv,ee⟩
    rw [R] at add
    nlinarith only [add,hs,Int.le_self_sq x,Int.le_self_sq (x^2)]
  · obtain ⟨x,y,_,_,_,R,S⟩:=h
    exact False.elim (block ⟨9*x^4,by rw [R]; ring⟩ (by rw [S]; exact ⟨2*y^2,by ring⟩))

theorem exclusion_twenty_seven : QuarticExclusion 27 :=
  exclusion_of_descent (c:=27) (by decide) twenty_seven_step

theorem no_affine_point (c : ℚ) (hc : c=12 ∨ c=27 ∨ c=108) (u v : ℚ) : u^4+c≠v^2 := by
  intro e
  have H : QuarticExclusion c := by
    rcases hc with rfl|rfl|rfl
    · exact exclusion_twelve
    · exact exclusion_twenty_seven
    · exact exclusion_one_hundred_eight
  rw [H u v e] at e
  have sq : IsSquare c := ⟨v,by simpa only [zero_pow (by decide : 4≠0),zero_add,pow_two] using e⟩
  rcases hc with rfl|rfl|rfl <;> norm_num at sq

theorem no_affine_point_scaled (c : ℚ) (hc : c=12 ∨ c=27 ∨ c=108)
    (s : ℚ) (hs : s≠0) (u v : ℚ) : u^4+c*s^4≠v^2 := by
  intro e
  apply no_affine_point c hc (u/s) (v/s^2)
  field_simp
  linear_combination e

open EdgeGluing

/-- Every affine point on each of the three outstanding rectangle twists has zero ordinate. -/
theorem three_unmarked_bounds (D : ℚ) (hD : D ∈ ([1,4,36] : List ℚ)) :
    NoNonzeroOrdinate (-108*D) :=
  three_quartics_iff_bounds.mp
    ⟨exclusion_twenty_seven,exclusion_one_hundred_eight,exclusion_twelve⟩ D hD

/-- Every 2,3-supported product of the four increments of a positive rational
cube rectangle has fourth-power class 9 or 27. Both classes occur. -/
theorem smooth_rectangle_classes {a b c d t : ℚ} (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4)
    (he : edge a b c d=((2:ℚ)^i.val*3^j.val)*t^4) :
    (2:ℚ)^i.val*3^j.val=9 ∨ (2:ℚ)^i.val*3^j.val=27 :=
  smooth_classes_from_three_bounds three_unmarked_bounds h ht i j he

#print axioms twenty_seven_step
#print axioms exclusion_twenty_seven
#print axioms no_affine_point
#print axioms no_affine_point_scaled
#print axioms three_unmarked_bounds
#print axioms smooth_rectangle_classes

theorem supported_grid_classes {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (supported : ∀ q, ∃ i j : Fin 4, ClassAt g q ((2:ℚ)^i.val*3^j.val)) :
    ∀ q, ClassAt g q 9 ∨ ClassAt g q 27 := by
  have endLt (i : Fin 3) : (ends i).1 < (ends i).2 := by fin_cases i <;> decide
  intro q
  obtain ⟨i,j,t,ht,E⟩ := supported q
  rcases smooth_rectangle_classes (hg _ _ _ _ (endLt q.1) (endLt q.2)) ht i j E with h9|h27
  · exact Or.inl ⟨t,ht,h9 ▸ E⟩
  · exact Or.inr ⟨t,ht,h27 ▸ E⟩

/-- The four remaining unmarked elliptic assertions have odd 2-adic product
valuation and are unnecessary for the rectangle classification. -/
theorem full_bounds_remaining :
    SmoothDescentBounds ↔ ∀ D : ℚ, D ∈ ([2,6,18,216] : List ℚ) → NoNonzeroOrdinate (-108*D) := by
  rw [remaining_full_bounds]
  constructor
  · intro h D d
    apply h D
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at d ⊢
    tauto
  · intro h D d
    by_cases a : D ∈ ([1,4,36] : List ℚ)
    · exact three_unmarked_bounds D a
    apply h D
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at d a ⊢
    tauto

#print axioms supported_grid_classes
#print axioms full_bounds_remaining

#print axioms global_control

end OMA.SemiMagicCubes.QuarticClassDescent
