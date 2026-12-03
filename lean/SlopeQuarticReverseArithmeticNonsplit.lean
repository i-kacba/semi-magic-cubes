import SlopeQuarticReverseArithmetic
import SlopeNonsplitDenominators

/-! Denominator bounds at nonsplit primes, including nonunit grid roots. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic

open SlopeQuarticReverse RowSlopeSquare ResearchClaims

variable {p : ℕ} [Fact p.Prime]

private def OrderGE (p : ℕ) (n : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ n ≤ padicValRat p x

private theorem o_mul {a b : ℤ} {x y : ℚ}
    (hx : OrderGE p a x) (hy : OrderGE p b y) : OrderGE p (a+b) (x*y) := by
  by_cases xn : x=0
  · exact Or.inl (by simp [xn])
  by_cases yn : y=0
  · exact Or.inl (by simp [yn])
  exact Or.inr (by rw [padicValRat.mul xn yn]; exact add_le_add (hx.resolve_left xn) (hy.resolve_left yn))

private theorem o_add {a : ℤ} {x y : ℚ}
    (hx : OrderGE p a x) (hy : OrderGE p a y) : OrderGE p a (x+y) := by
  rcases hx with rfl|hx
  · simpa using hy
  rcases hy with rfl|hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases hn : x+y=0
  · exact Or.inl hn
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hn))

omit [Fact p.Prime] in
private theorem o_neg {a : ℤ} {x : ℚ} (h : OrderGE p a x) : OrderGE p a (-x) := by
  unfold OrderGE at h ⊢
  simpa only [neg_eq_zero,padicValRat.neg] using h

omit [Fact p.Prime] in
private theorem o_weaken {a b : ℤ} {x : ℚ} (h : OrderGE p a x) (ha : b ≤ a) : OrderGE p b x :=
  h.imp_right (ha.trans ·)

omit [Fact p.Prime] in
private theorem o_int (x : ℤ) : OrderGE p 0 (x : ℚ) :=
  Or.inr (by rw [padicValRat.of_int]; positivity)

private theorem o_pow {a : ℤ} {x : ℚ} (h : OrderGE p a x) {n : ℕ} (hn : n ≠ 0) :
    OrderGE p ((n:ℤ)*a) (x^n) := by
  rcases h with rfl|h
  · exact Or.inl (zero_pow hn)
  · exact Or.inr (by rw [padicValRat.pow]; gcongr)

private theorem center_order {q : ℚ} {s : ℤ} (sq : 0 ≤ s) (qv : s ≤ padicValRat p q) :
    OrderGE p s (center q) := by
  have hq : OrderGE p 0 q := Or.inr (sq.trans qv)
  have hq2 : OrderGE p 0 (q^2) := by simpa using o_pow hq (n := 2) (by decide)
  have h2 := o_mul (o_int (p:=p) 2) hq2
  have h3 := o_mul (o_int (p:=p) 3) hq
  have C : OrderGE p 0 (coeff q) := by
    rw [coeff,sub_eq_add_neg]
    exact o_add (o_add (o_int (p:=p) 2) (by simpa using o_neg h3)) (by simpa using h2)
  unfold center
  simpa using o_mul (Or.inr qv : OrderGE p s q) C

private theorem mixed_order {q r : ℚ} {s t : ℤ}
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (sq : s ≤ padicValRat p q) (tr : t ≤ padicValRat p r)
    (st : s ≤ 3*t) (ts : t ≤ 3*s) : OrderGE p (s+t) (mixed q r) := by
  have a : OrderGE p (s+t) (q^4) :=
    o_weaken (o_pow (Or.inr sq) (by decide)) (by omega)
  have b : OrderGE p (s+t) (r^4) :=
    o_weaken (o_pow (Or.inr tr) (by decide)) (by omega)
  have c := o_mul (o_mul (o_int (p:=p) 2) (center_order s0 sq)) (center_order t0 tr)
  rw [mixed,sub_eq_add_neg]
  exact o_add (o_add a b) (by simpa using o_neg c)

private theorem norm_ne (q : ℚ) : normH q 1 ≠ 0 := by
  unfold normH
  nlinarith only [sq_nonneg (q-1/2)]

private theorem inert_norm_order (hi : p%3=2) {q : ℚ} (qp : 0 ≤ padicValRat p q) :
    padicValRat p (normH q 1)=0 := by
  let A := q.num
  let B : ℤ := q.den
  let S := normH A B
  have bn : (B:ℚ)≠0 := by dsimp [B]; exact_mod_cast q.den_ne_zero
  have b0 : padicValInt p B=0 := by
    rcases SlopeQuarticLocalClasses.rat_primitive p q with au|bu
    · have h := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).not.mp au)
      rw [padicValRat_def,show q.num=A from rfl,h] at qp
      dsimp [B]
      rw [padicValInt.of_nat]
      omega
    · exact padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).not.mp bu)
  have nd : ¬(p:ℤ) ∣ S := by
    intro hd
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr hd
    push_cast [S,normH] at z
    have e : (A:ZMod p)^2+(A:ZMod p)*(-(B:ZMod p))+(-(B:ZMod p))^2=0 := by
      linear_combination z
    obtain ⟨az,bz⟩ := EdgeGluing.inert_quadratic_residue hi e
    exact (SlopeQuarticLocalClasses.rat_primitive p q).elim (fun h => h az)
      (fun h => h (neg_eq_zero.mp bz))
  have sn : S≠0 := fun h => nd (h ▸ dvd_zero _)
  have rat : (A:ℚ)/(B:ℚ)=q := by simpa [A,B] using q.num_div_den
  have eq : normH q 1=(S:ℚ)/(B:ℚ)^2 := by
    rw [←rat]
    unfold normH
    push_cast [S,normH]
    field_simp [bn]
  rw [eq,padicValRat.div (by exact_mod_cast sn) (pow_ne_zero _ bn),padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero,padicValRat.pow,padicValRat.of_int,b0]
  simp

private theorem ternary_norm_order (q : ℚ) : padicValRat 3 (normH q 1) ≤ 1 := by
  have v3 : padicValRat 3 3=1 := by decide +kernel
  have v4 : padicValRat 3 4=0 := by decide +kernel
  have eq : 4*normH q 1=(2*q-1)^2+3 := by unfold normH; ring
  have val := congrArg (padicValRat 3) eq
  rw [padicValRat.mul (by norm_num) (norm_ne q),v4,zero_add] at val
  rw [val]
  by_cases z : 2*q-1=0
  · simpa [z] using v3.le
  have hn : (2*q-1)^2+3 ≠ 0 := by positivity
  have hne : padicValRat 3 ((2*q-1)^2) ≠ padicValRat 3 3 := by
    rw [padicValRat.pow,v3]
    omega
  rw [padicValRat.add_eq_min hn (pow_ne_zero _ z) (by norm_num) hne,v3]
  exact min_le_right _ _

private theorem norm_order (ns : p%3≠1) {q : ℚ} (qp : 0 ≤ padicValRat p q) :
    padicValRat p (normH q 1) ≤ if p=3 then 1 else 0 := by
  by_cases p3 : p=3
  · subst p
    simpa using ternary_norm_order q
  · have hnot : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (Fact.out : p.Prime)).mp d).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hnot
    rw [inert_norm_order (by omega : p%3=2) qp,if_neg p3]

private theorem marked_order {q r : ℚ} (ns : p%3≠1)
    (qn : q≠0) (rn : r≠0) (cq : 1-q≠0) (cr : 1-r≠0)
    (s0 : 0 ≤ padicValRat p q) (t0 : 0 ≤ padicValRat p r)
    (fits : padicValRat p q ≤ 3*padicValRat p r ∧ padicValRat p r ≤ 3*padicValRat p q)
    (c0 : padicValRat p (1-q)=0) (d0 : padicValRat p (1-r)=0) :
    -(3*padicValRat p 4 + 2*(if p=3 then 1 else 0)) ≤ padicValRat p (jMark q r) := by
  have h4 : 0 ≤ padicValRat p 4 := by exact (o_int (p:=p) 4).resolve_left (by norm_num)
  have dv (w : ℚ) (wn : w≠0) (cw : 1-w≠0) (h0 : padicValRat p (1-w)=0) :
      radSq w≠0 ∧ padicValRat p (radSq w)=padicValRat p 4+2*padicValRat p w+padicValRat p (normH w 1) := by
    rw [show radSq w=4*w^2*(1-w)^2*normH w 1 by unfold radSq normH; ring]
    have h := mul_ne_zero (show (4:ℚ)≠0 by norm_num) (pow_ne_zero 2 wn)
    refine ⟨mul_ne_zero (mul_ne_zero h (pow_ne_zero 2 cw)) (norm_ne w), ?_⟩
    rw [padicValRat.mul (mul_ne_zero h (pow_ne_zero 2 cw)) (norm_ne w),
      padicValRat.mul h (pow_ne_zero 2 cw),padicValRat.mul (by norm_num) (pow_ne_zero 2 wn),
      padicValRat.pow,padicValRat.pow,h0]
    simp
  obtain ⟨oq,vq⟩ := dv q qn cq c0
  obtain ⟨ordR,vr⟩ := dv r rn cr d0
  have hx := norm_order ns s0
  have hy := norm_order ns t0
  by_cases mn : mixed q r=0
  · simp [jMark,mn]
    split_ifs <;> omega
  have lower := (mixed_order s0 t0 le_rfl le_rfl fits.1 fits.2).resolve_left mn
  unfold jMark
  have h := mul_ne_zero (show (4:ℚ)≠0 by norm_num) oq
  rw [padicValRat.div (pow_ne_zero _ mn) (mul_ne_zero h ordR),padicValRat.mul h ordR,
    padicValRat.mul (by norm_num) oq,padicValRat.pow,vq,vr]
  omega

private theorem orders_of_common {s t e : ℤ} (a : SlopeNonsplitDenominators.Bounds s e)
    (b : SlopeNonsplitDenominators.Bounds t e) :
    (0 ≤ s ↔ 0 ≤ t) ∧ (s=0 ↔ t=0) ∧
    (0 ≤ s → s ≤ 3*t ∧ t ≤ 3*s) ∧ (s ≤ 0 → -s ≤ 3*(-t) ∧ -t ≤ 3*(-s)) := by
  obtain ⟨ap,an⟩ := a
  obtain ⟨bp,bn⟩ := b
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · have := ap hs
    have := bp ht
    omega
  · have := ap hs
    have := bn (by omega)
    omega
  · have := an (by omega)
    have := bp ht
    omega
  · have := an (by omega)
    have := bn (by omega)
    omega

private theorem pos_complement {q : ℚ} (qn : q≠0) (cq : 1-q≠0)
    (h : 0<padicValRat p q) : padicValRat p (1-q)=0 := by
  have n : -q≠0 := neg_ne_zero.mpr qn
  rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) one_ne_zero n (by simpa using h)]
  simp

/-- Nonsplit denominator bound for two actual positive rows of equal gaps. -/
theorem nonsplit_order (ns : p%3≠1) {H K q r : ℚ}
    (qp : 0<q) (q1 : q<1) (rp : 0<r) (r1 : r<1)
    (qr : HasRow H K q 1) (rr : HasRow H K r 1) :
    -(3*padicValRat p 4 + 2*(if p=3 then 1 else 0)) ≤ padicValRat p (jMark q r) := by
  have cq := (sub_pos.mpr q1).ne'
  have cr := (sub_pos.mpr r1).ne'
  obtain ⟨aq,bq⟩ := SlopeNonsplitDenominators.row_bounds (p:=p) ns qp q1 qr
  obtain ⟨ar,br⟩ := SlopeNonsplitDenominators.row_bounds (p:=p) ns rp r1 rr
  obtain ⟨same,_,pos,neg⟩ := orders_of_common aq ar
  obtain ⟨csame,czero,cpos,_⟩ := orders_of_common bq br
  by_cases p0 : 0 ≤ padicValRat p q
  · by_cases c0 : padicValRat p (1-q)=0
    · exact marked_order ns qp.ne' rp.ne' cq cr p0 (same.mp p0) (pos p0) c0 (czero.mp c0)
    · have n0 : 0 ≤ padicValRat p (1-q) := by
        rw [sub_eq_add_neg]
        apply le_trans _ (padicValRat.min_le_padicValRat_add (by rwa [← sub_eq_add_neg]))
        simp [p0]
      have oq := pos_complement (p:=p) cq (by simpa using qp.ne') (by omega : 0<padicValRat p (1-q))
      have or' := pos_complement (p:=p) cr (by simpa using rp.ne')
        (by have := czero.not.mp c0; have := csame.mp n0; omega)
      have j : jMark (1-q) (1-r)=jMark q r := by
        unfold jMark
        rw [(mixed_reflect q r).1,(mixed_reflect q r).2,(mixed_reflect r q).2]
      rw [←j]
      exact marked_order ns cq cr (by simpa using qp.ne') (by simpa using rp.ne')
        n0 (csame.mp n0) (cpos n0) oq or'
  · have cq' : 1-q⁻¹≠0 := by
      intro h
      apply cq
      have e := (sub_eq_zero.mp h).symm
      simpa using congrArg (fun x : ℚ => 1-x⁻¹) e
    have cr' : 1-r⁻¹≠0 := by
      intro h
      apply cr
      have e := (sub_eq_zero.mp h).symm
      simpa using congrArg (fun x : ℚ => 1-x⁻¹) e
    have qpos : 0<padicValRat p q⁻¹ := by rw [padicValRat.inv]; omega
    have rpos : 0<padicValRat p r⁻¹ := by rw [padicValRat.inv]; have := same.not.mp p0; omega
    have j : jMark q⁻¹ r⁻¹=jMark q r := by
      calc
        jMark q⁻¹ r⁻¹ = markH 1 q 1 r := by
          simpa [one_div] using (mark_rational (x:=1) (u:=1) qp.ne' rp.ne').symm
        _ = markH q 1 r 1 := mark_invert q 1 r 1
        _ = jMark q r := by
          simpa using (mark_rational (x:=q) (u:=r) one_ne_zero one_ne_zero)
    rw [←j]
    exact marked_order ns (inv_ne_zero qp.ne') (inv_ne_zero rp.ne') cq' cr' qpos.le rpos.le
      (by rw [padicValRat.inv,padicValRat.inv]; exact neg (by omega))
      (pos_complement (inv_ne_zero qp.ne') cq' qpos)
      (pos_complement (inv_ne_zero rp.ne') cr' rpos)

/-- The order bound applies to each pair of rows, and by transposition to columns. -/
theorem nonsplit_grid_order {g : Grid ℚ} (hg : SortedRootGrid g) (ns : p%3≠1) (i j : Fin 3) :
    -(3*padicValRat p 4 + 2*(if p=3 then 1 else 0)) ≤ padicValRat p (jMark (slope g i) (slope g j)) :=
  nonsplit_order ns (slope_range hg i).1 (slope_range hg i).2
    (slope_range hg j).1 (slope_range hg j).2 (positive_row hg i) (positive_row hg j)

#print axioms nonsplit_order
#print axioms nonsplit_grid_order

end OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic
