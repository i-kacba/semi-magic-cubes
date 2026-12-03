import SlopeExcessScale

/-! Scale information from all three primitive differences of positive rational roots. -/

namespace OMA.SemiMagicCubes.SlopeThreeParts

open RowSlopeSquare SlopeInertGapValuation SlopeExcessScale

variable {p : ℕ} [hp : Fact p.Prime]

private theorem diff_order {a b : ℚ} (a0 : a≠0) (b0 : b≠0) (ab : a≠b)
    (lt : padicValRat p a<padicValRat p b) : padicValRat p (a-b)=padicValRat p a := by
  rw [sub_eq_add_neg]
  exact padicValRat.add_eq_of_lt (by rwa [←sub_eq_add_neg,sub_ne_zero]) a0 (neg_ne_zero.mpr b0)
    (by simpa only [padicValRat.neg] using lt)

/-- The gap estimate is invariant under choosing either endpoint as the base.
This allows the nearest pair of roots to lie in any two positions. -/
theorem oriented_profile (hp3 : p≠3) {x y : ℚ} (hx : 0<x) (hy : 0<y) (hne : y≠x) :
    let a := padicValRat p x
    let d := padicValRat p (y-x)
    d+2*min a d ≤ padicValRat p (y^3-x^3) ∧
      (a≠d → padicValRat p (y^3-x^3)=d+2*min a d) := by
  dsimp only
  have xn := hx.ne'
  have yn := hy.ne'
  have dn := sub_ne_zero.mpr hne
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  have cn : y^3≠x^3 := fun e => hne (inj e)
  have ys : x+(y-x)=y := by ring
  have negStep : padicValRat p (x-y)=padicValRat p (y-x) := by rw [←neg_sub y x,padicValRat.neg]
  have negGap : padicValRat p (x^3-y^3)=padicValRat p (y^3-x^3) := by rw [←neg_sub (y^3) (x^3),padicValRat.neg]
  rcases lt_trichotomy (padicValRat p x) (padicValRat p (y-x)) with lt|eq|gt
  · have vy : padicValRat p y=padicValRat p x := by
      simpa only [ys] using (padicValRat.add_eq_of_lt (p:=p) (show x+(y-x)≠0 by rwa [ys]) xn dn lt)
    have result : padicValRat p (y^3-x^3)=padicValRat p (y-x)+2*padicValRat p x := by
      rcases lt_or_gt_of_ne hne with yx|xy
      · have rev := (gap_profile hp3 hy (sub_pos.mpr yx)).2
        rw [show gap y (x-y)=x^3-y^3 by unfold gap; ring,negGap,negStep,vy] at rev
        simpa [min_eq_left lt.le] using rev lt.ne
      · have fwd := (gap_profile hp3 hx (sub_pos.mpr xy)).2
        rw [show gap x (y-x)=y^3-x^3 by unfold gap; ring] at fwd
        simpa [min_eq_left lt.le] using fwd lt.ne
    simp [result,min_eq_left lt.le]
  · have vy := padicValRat.min_le_padicValRat_add (p:=p) (q:=x) (r:=y-x) (show x+(y-x)≠0 by rwa [ys])
    rw [ys,eq,min_self] at vy
    have lc := padicValRat.min_le_padicValRat_add (p:=p) (q:=y^3) (r:=-(x^3))
      (show y^3+ -(x^3)≠0 by simpa [←sub_eq_add_neg] using sub_ne_zero.mpr cn)
    rw [←sub_eq_add_neg,padicValRat.neg,padicValRat.pow,padicValRat.pow] at lc
    constructor <;> omega
  · have vy : padicValRat p y=padicValRat p (y-x) := by
      have yy : (y-x)+x=y := by ring
      simpa only [yy] using (padicValRat.add_eq_of_lt (p:=p) (show (y-x)+x≠0 by rwa [yy]) dn xn gt)
    have lt : padicValRat p (y^3)<padicValRat p (x^3) := by rw [padicValRat.pow,padicValRat.pow,vy]; omega
    have exactGap := diff_order (pow_ne_zero 3 yn) (pow_ne_zero 3 xn) cn lt
    rw [padicValRat.pow,vy] at exactGap
    constructor <;> omega

/-- If two cube gaps from x have the same order, a closer pair in the roots
fixes that common order modulo three. -/
theorem unequal_steps (hp3 : p≠3) {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (xy : y≠x) (xz : z≠x) (same : padicValRat p (y^3-x^3)=padicValRat p (z^3-x^3))
    (near : padicValRat p (y-x)<padicValRat p (z-x)) :
    padicValRat p (z^3-x^3)=padicValRat p (z-x)+2*padicValRat p (y-x) := by
  have f := oriented_profile hp3 hx hy xy
  have g := oriented_profile hp3 hx hz xz
  dsimp only at f g
  have eq : padicValRat p x=padicValRat p (y-x) := by
    by_contra ne
    have ff := f.2 ne
    by_cases small : padicValRat p x < padicValRat p (y-x)
    · have gg := g.2 (by omega)
      omega
    · omega
  have gg := g.2 (by omega)
  omega

/-- For two cube gaps of the same order, a positive order of the ratio of
root differences determines the common gap order modulo three. -/
theorem ratio_order (hp3 : p≠3) {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (xy : y≠x) (xz : z≠x) (same : padicValRat p (y^3-x^3)=padicValRat p (z^3-x^3))
    (pos : 0<padicValRat p ((z-x)/(y-x))) :
    padicValRat p ((z-x)/(y-x)) % 3 = padicValRat p (y^3-x^3) % 3 := by
  rw [padicValRat.div (sub_ne_zero.mpr xz) (sub_ne_zero.mpr xy)] at pos ⊢
  have h := unequal_steps hp3 hx hy hz xy xz same (by omega)
  omega

/-- At any p away from 3 where H, K and K−H have equal order, each
positive order among q, 1−q and 1/q must match the common order modulo 3. -/
theorem row_orders (hp3 : p≠3) {H K q : ℚ} (hq : 0<q) (hq1 : q<1)
    (row : HasRow H K q 1) (hk : padicValRat p H=padicValRat p K)
    (ck : padicValRat p (K-H)=padicValRat p K) :
    ∀ t ∈ [q,1-q,1/q], 0<padicValRat p t → padicValRat p t % 3=padicValRat p K % 3 := by
  obtain ⟨x,d,hx,hd,b,c⟩ := row
  rw [one_mul] at c
  let y := x+q*d
  let z := x+d
  have xy : x<y := lt_add_of_pos_right _ (mul_pos hq hd)
  have yz : y<z := by dsimp [y,z]; linarith only [mul_lt_mul_of_pos_right hq1 hd]
  have xz := xy.trans yz
  have H' : y^3-x^3=H := by dsimp [y]; linarith only [b]
  have K' : z^3-x^3=K := by dsimp [z]; linarith only [c]
  have C' : z^3-y^3=K-H := by linarith only [H',K']
  have rq : (y-x)/(z-x)=q := by apply (div_eq_iff (sub_ne_zero.mpr xz.ne')).mpr; dsimp [y,z]; ring
  have rc : (y-z)/(x-z)=1-q := by apply (div_eq_iff (sub_ne_zero.mpr xz.ne)).mpr; dsimp [y,z]; ring
  have ri : (z-x)/(y-x)=1/q := by dsimp [y,z]; field_simp; ring
  intro t ht pos
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · have h := ratio_order hp3 hx (hx.trans xz) (hx.trans xy) xz.ne' xy.ne'
      (by rw [K',H',hk]) (by rwa [rq])
    simpa only [rq,K'] using h
  · have rev (a b : ℚ) : padicValRat p (a-b)=padicValRat p (b-a) := by
      rw [←neg_sub b a,padicValRat.neg]
    have a := (rev (x^3) (z^3)).trans (congrArg _ K')
    have b' := (rev (y^3) (z^3)).trans (congrArg _ C')
    have h := ratio_order hp3 (hx.trans xz) hx (hx.trans xy) xz.ne yz.ne
      (a.trans (b'.trans ck).symm) (by rwa [rc])
    simpa only [rc,a] using h
  · have h := ratio_order hp3 hx (hx.trans xy) (hx.trans xz) xy.ne' xz.ne'
      (by rw [H',K',hk]) (by rwa [ri])
    simpa only [ri,H',hk] using h

/-- Comparison between two rows can use different pairs of endpoints. The
common scale cancels from the conclusion. -/
theorem pair_orders {H K q r : ℚ} (hq : 0<q) (hq1 : q<1) (hr : 0<r) (hr1 : r<1)
    (a : HasRow H K q 1) (b : HasRow H K r 1) (hk : padicValRat p H=padicValRat p K)
    (ck : padicValRat p (K-H)=padicValRat p K) (hp3 : p≠3)
    {u v : ℚ} (hu : u ∈ [q,1-q,1/q]) (hv : v ∈ [r,1-r,1/r])
    (pu : 0<padicValRat p u) (pv : 0<padicValRat p v) :
    padicValRat p u % 3=padicValRat p v % 3 :=
  (row_orders hp3 hq hq1 a hk ck u hu pu).trans (row_orders hp3 hr hr1 b hk ck v hv pv).symm

/-- In the primitive parts m, n−m, n of q=m/n, every positive exponent
agrees modulo three with the common order of the cube gaps. -/
theorem part_orders (hp3 : p≠3) {H K q : ℚ} (hq : 0<q) (hq1 : q<1)
    (row : HasRow H K q 1) (hk : padicValRat p H=padicValRat p K)
    (ck : padicValRat p (K-H)=padicValRat p K) {N : ℕ}
    (part : N ∈ [q.num.natAbs, q.den-q.num.natAbs, q.den]) (pos : 0<N.factorization p) :
    (N.factorization p : ℤ) % 3=padicValRat p K % 3 := by
  have num (x : ℚ) (xn : x≠0) : (x.num.natAbs.factorization p : ℤ)=max (padicValRat p x) 0 := by
    rw [←Rat.den_inv_of_ne_zero xn,den_order,padicValRat.inv,neg_neg]
  have castnum (x : ℚ) (xp : 0<x) : (x.num.natAbs:ℚ)=x*x.den := by
    rw [Rat.mul_den_eq_num]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (Int.natAbs_of_nonneg (Rat.num_pos.mpr xp).le)
  have cq := sub_pos.mpr hq1
  have den : (1-q).den=q.den := by simpa only [Int.cast_one] using Rat.intCast_sub_den 1 q
  have sum : (1-q).num.natAbs+q.num.natAbs=q.den := by
    exact_mod_cast (show ((1-q).num.natAbs:ℚ)+q.num.natAbs=q.den by
      rw [castnum _ cq,castnum _ hq,den]; ring)
  have factor : ∃ t ∈ [q,1-q,1/q], (N.factorization p : ℤ)=max (padicValRat p t) 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl|rfl|rfl
    · exact ⟨q,by simp,num q hq.ne'⟩
    · exact ⟨1-q,by simp,by rw [show q.den-q.num.natAbs=(1-q).num.natAbs by omega]; exact num _ cq.ne'⟩
    · exact ⟨1/q,by simp,by rw [one_div,padicValRat.inv,den_order]⟩
  obtain ⟨t,mem,eq⟩ := factor
  have pt : 0<padicValRat p t := by omega
  rw [eq,max_eq_left pt.le]
  exact row_orders hp3 hq hq1 row hk ck t mem pt

#print axioms part_orders
#print axioms pair_orders
#print axioms ratio_order
#print axioms row_orders
#print axioms diff_order
#print axioms oriented_profile
#print axioms unequal_steps

end OMA.SemiMagicCubes.SlopeThreeParts
