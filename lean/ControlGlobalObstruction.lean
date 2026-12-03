import CommonBaseProducts

/-! A square-class descent on the opposite-corner product of the rectangle
with offsets 0,47,53,100. The Mordell–Weil computation is stated separately. -/

namespace OMA.SemiMagicCubes.ControlGlobalObstruction

private theorem prime_coprime {p : ℕ} (hp : p.Prime) {f : ℤ}
    (unit : (f : ZMod p) ≠ 0) : IsCoprime f (p : ℤ) := by
  apply IsCoprime.symm
  apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
  simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd] using unit

private theorem norm_unit {p : ℕ} [Fact p.Prime] {u v f : ℤ} (cp : IsCoprime u v)
    (F : u^2+u*v+v^2 = 3*f)
    (test : ∀ a b : ZMod p, a^2+a*b+b^2=0 → a=0 ∧ b=0) :
    (f : ZMod p) ≠ 0 := by
  intro hf
  have E : (u : ZMod p)^2 + (u : ZMod p)*v + (v : ZMod p)^2 = 3*(f : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) F
  obtain ⟨hu,hv⟩ := test _ _ (by simpa [hf] using E)
  have cp' : IsCoprime (u : ZMod p) (v : ZMod p) := cp.intCast
  rw [hu,hv] at cp'
  exact not_isCoprime_zero_zero cp'

/-- The factor left after dividing the primitive norm by 3 is a square.
The only fixed primes to check are 3, 47 and 53. -/
theorem norm_square {u v : ℤ} (hv : 0 < v) (cp : IsCoprime u v)
    (cong : (3 : ℤ) ∣ u-v)
    (sq : IsSquare ((u^2+u*v+v^2)*((v-u)*(2500*v^3-9*u^3)))) :
    ∃ k : ℤ, u^2+u*v+v^2 = 3*k^2 := by
  obtain ⟨s,hs⟩ := cong
  have us : u = v+3*s := by linarith
  let f := v^2+3*v*s+3*s^2
  have F : u^2+u*v+v^2 = 3*f := by rw [us]; dsimp [f]; ring
  have pos : 0 < f := by nlinarith only [F, sq_nonneg (2*u+v), sq_pos_of_pos hv]
  have vs : IsCoprime v s := by
    obtain ⟨a,b,e⟩ := cp
    refine ⟨a+b,3*a,?_⟩
    rw [us] at e
    linear_combination e
  have fs : IsCoprime f s := by
    rw [show f = v^2+s*(3*v+3*s) by dsimp [f]; ring]
    exact vs.pow_left.add_mul_left_left _
  have fv : IsCoprime f v := by
    have h : IsCoprime (u^2+u*v+v^2) v := by
      rw [show u^2+u*v+v^2 = u^2+v*(u+v) by ring]
      exact cp.pow_left.add_mul_left_left _
    rw [F] at h
    exact h.of_mul_left_right
  have f3 : IsCoprime f 3 := by
    apply prime_coprime Nat.prime_three
    intro he
    have hthree : (3 : ZMod 3) = 0 := by decide
    have v0 : (v : ZMod 3)=0 := by simpa [f,hthree] using he
    have u0 : (u : ZMod 3)=0 := by rw [us]; push_cast; simp [v0,hthree]
    have hcp : IsCoprime (u : ZMod 3) (v : ZMod 3) := cp.intCast
    rw [u0,v0] at hcp
    exact not_isCoprime_zero_zero hcp
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  have f47 : IsCoprime f 47 := prime_coprime (show Nat.Prime 47 by decide)
    (norm_unit cp F (by decide +kernel))
  have f53 : IsCoprime f 53 := prime_coprime (show Nat.Prime 53 by decide)
    (norm_unit cp F (by decide +kernel))
  have d1 : IsCoprime f (v-u) := by
    rw [show v-u = -(3*s) by linarith]
    exact (f3.mul_right fs).neg_right
  have d2 : IsCoprime f (2500*v^3-9*u^3) := by
    rw [show 2500*v^3-9*u^3 = (47*53)*v^3+f*(-27*(u-v)) by
      linear_combination -9*(u-v)*F]
    exact ((f47.mul_right f53).mul_right fv.pow_right).add_mul_left_right _
  obtain ⟨z,hz⟩ := sq
  have he : f*(3*((v-u)*(2500*v^3-9*u^3)))=z^2 := by
    rw [F] at hz
    linear_combination hz
  obtain ⟨k,hk|hk⟩ := Int.sq_of_isCoprime (f3.mul_right (d1.mul_right d2)) he
  · exact ⟨k,by rw [F,hk]⟩
  · nlinarith [sq_nonneg k]


private theorem reduced (r : ℚ) : IsCoprime r.num (r.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)

/-- The opposite-corner ratio inherits the same numerator and denominator modulo 3. -/
theorem diagonal_mod_three {t r : ℚ} (ht : (3 : ℕ) ∣ t.den)
    (mark : r^3*(t+47)*(t+53) = t*(t+100)) :
    (3 : ℤ) ∣ r.num-(r.den : ℤ) := by
  let a := t.num
  let b : ℤ := t.den
  let u := r.num
  let v : ℤ := r.den
  have E : u^3*(a+47*b)*(a+53*b)=v^3*a*(a+100*b) := by
    have e : (u : ℚ)^3*((a : ℚ)+47*b)*((a : ℚ)+53*b) =
        (v : ℚ)^3*a*((a : ℚ)+100*b) := by
      have ha : (a : ℚ) = t*(b : ℚ) := by simp [a,b]
      have hu : (u : ℚ) = r*(v : ℚ) := by simp [u,v]
      rw [ha,hu]
      linear_combination (v : ℚ)^3*(b : ℚ)^2*mark
    exact_mod_cast e
  have cz : (b : ZMod 3)=0 := by
    change ((t.den : ℤ) : ZMod 3) = 0
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact ht
  have cp : IsCoprime (a : ZMod 3) (b : ZMod 3) := (reduced t).intCast
  have au : (a : ZMod 3) ≠ 0 := by
    intro ha
    rw [ha,cz] at cp
    exact not_isCoprime_zero_zero cp
  have e3 : (u : ZMod 3)^3*((a : ZMod 3)+47*b)*((a : ZMod 3)+53*b) =
        (v : ZMod 3)^3*a*((a : ZMod 3)+100*b) := by simpa using congrArg (fun n : ℤ => (n : ZMod 3)) E
  simp only [cz, mul_zero, add_zero] at e3
  have cube : (u : ZMod 3)^3=(v : ZMod 3)^3 :=
    mul_right_cancel₀ au (mul_right_cancel₀ au e3)
  have inj : Function.Injective (fun x : ZMod 3 => x^3) := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  change ((u-v : ℤ) : ZMod 3) = 0
  rw [Int.cast_sub,inj cube,sub_self]

private theorem ratio_lt_one {t r : ℚ} (ht : 0 < t)
    (mark : r^3*(t+47)*(t+53) = t*(t+100)) : r < 1 := by
  by_contra! deny
  have hcube : 1 ≤ r^3 := one_le_pow₀ deny
  have := mul_le_mul_of_nonneg_right hcube (show 0 ≤ (t+47)*(t+53) by positivity)
  linarith only [mark, show (t+47)*(t+53)=t*(t+100)+2491 by ring, this,
    show r^3*((t+47)*(t+53))=r^3*(t+47)*(t+53) by ring]

/-- The diagonal product ratio lies on this one quadratic twist, for either sign of the roots. -/
theorem forced_twist {t r : ℚ} (cong : (3 : ℤ) ∣ r.num-(r.den : ℤ))
    (mark : r^3*(t+47)*(t+53) = t*(t+100)) :
    ∃ w : ℚ, w^2 = 3*(1-r)*(2500-9*r^3) := by
  have sextic : (1-r^3)*(2500-9*r^3) = ((t+50)*(1-r^3))^2 := by
    linear_combination (1-r^3)*mark
  let u := r.num
  let v : ℤ := r.den
  have vu : 0 < v := by change 0 < (r.den : ℤ); exact_mod_cast r.den_pos
  have qv : (v : ℚ) ≠ 0 := by exact_mod_cast vu.ne'
  have qr : r = (u : ℚ)/v := by simpa [u,v] using r.num_div_den.symm
  have normprod : IsSquare ((u^2+u*v+v^2)*((v-u)*(2500*v^3-9*u^3))) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(t+50)*((v : ℚ)^3-(u : ℚ)^3), ?_⟩
    push_cast
    rw [qr] at sextic
    field_simp [qv] at sextic
    linear_combination sextic
  obtain ⟨k,hk⟩ := norm_square vu (reduced r) cong normprod
  have kpos : k ≠ 0 := by
    intro e
    change u^2+u*v+v^2 = 3*k^2 at hk
    nlinarith only [sq_nonneg (2*u+v), sq_pos_of_pos vu, hk, show k^2=0 by rw [e]; norm_num]
  have c : r^2+r+1 = 3*((k : ℚ)/v)^2 := by
    have hq : (u : ℚ)^2 + (u : ℚ)*v + (v : ℚ)^2 = 3*(k : ℚ)^2 := by
      exact_mod_cast hk
    rw [qr]; field_simp [qv]; linear_combination hq
  let z := (k : ℚ)/v
  have z0 : z ≠ 0 := div_ne_zero (by exact_mod_cast kpos) qv
  refine ⟨(t+50)*(1-r^3)/z, ?_⟩
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 z0)).mpr
  change r^2+r+1 = 3*z^2 at c
  linear_combination -sextic + (1-r)*(2500-9*r^3)*c

/-- An affine point on an integral short model. -/
def OnMordellWeilCurve (x y : ℚ) : Prop := y^2 = x^3-607500*x+1524217500

private theorem twist_map {r w : ℚ} (hr : r ≠ 1) (hw : w^2=3*(1-r)*(2500-9*r^3)) :
    OnMordellWeilCurve (7473*(1/(1-r))+27) (7473*w*(1/(1-r))^2) := by
  unfold OnMordellWeilCurve
  field_simp [sub_ne_zero_of_ne (Ne.symm hr)]
  linear_combination 7473^2*hw

theorem point_of_twist {r w : ℚ} (hr0 : 0 < r) (hr : r < 1)
    (hw : w^2=3*(1-r)*(2500-9*r^3)) :
    ∃ x y : ℚ, 7500 < x ∧ OnMordellWeilCurve x y := by
  let U := 1/(1-r)
  refine ⟨7473*U+27,7473*w*U^2,?_,?_⟩
  · dsimp [U]
    have := one_div_lt_one_div_of_lt (by linarith : 0 < 1-r) (show 1-r < 1 by linarith)
    linarith
  · exact twist_map hr.ne hw


open CommonBaseDenominator

def cornerOffsets : List ℕ := [0,47,53,100]

def corners : Set ℚ := {q | ∃ d ∈ cornerOffsets, q=(d : ℚ)}

private abbrev localProducts (a b : ZMod 9) : Prop :=
  ∀ i j : Fin cornerOffsets.length, ∃ z : ZMod 9,
    (a+b*cornerOffsets[i])*(a+b*cornerOffsets[j])^2 = z^3

private theorem three_of_residues {t : ℚ} (loc : localProducts t.num t.den) : 3 ∣ t.den := by
  have test : ∀ a b : ZMod 9, localProducts a b → 3*b=0 := by decide +kernel
  have d : 9 ∣ 3*t.den := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact test _ _ loc)
  omega

/-- Four distinct offsets modulo 9 cannot lie in one translate of the cubic residues
when the denominator is a unit. -/
theorem corner_denominator {t : ℚ} (h : AtBase cornerOffsets t) : 3 ∣ t.den := by
  have loc : localProducts t.num t.den := by
    intro i j
    obtain ⟨k,e⟩ := triple_cube h (List.get_mem cornerOffsets i)
      (List.get_mem cornerOffsets j) (List.get_mem cornerOffsets j)
    refine ⟨k,?_⟩
    have e' := congrArg (fun z : ℤ => (z : ZMod 9)) e
    push_cast at e'
    linear_combination e'
  exact three_of_residues loc

theorem point_of_base {t : ℚ} (h : AtBase cornerOffsets t) :
    ∃ x y : ℚ, 7500 < x ∧ OnMordellWeilCurve x y := by
  have pos (d : ℕ) (hd : d ∈ cornerOffsets) : ∃ r : ℚ, 0 < r ∧ r^3=(t+d)/t := by
    obtain ⟨r,e⟩ := h.2 d hd
    refine ⟨r,?_,e⟩
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [e, zero_pow (by decide : 3 ≠ 0)]
    exact div_pos (add_pos_of_pos_of_nonneg h.1 (Nat.cast_nonneg _)) h.1
  obtain ⟨b,hb,eb⟩ := pos 47 (by decide)
  obtain ⟨c,hc,ec⟩ := pos 53 (by decide)
  obtain ⟨d,hd,ed⟩ := pos 100 (by decide)
  norm_num at eb ec ed
  let r := d/(b*c)
  have hr : 0 < r := div_pos hd (mul_pos hb hc)
  have e : r^3*(t+47)*(t+53)=t*(t+100) := by
    dsimp [r]
    rw [div_pow,mul_pow,eb,ec,ed]
    field_simp [h.1.ne', ne_of_gt (show 0<t+47 by linarith [h.1]),
      ne_of_gt (show 0<t+53 by linarith [h.1])]
  obtain ⟨w,hw⟩ := forced_twist (diagonal_mod_three (corner_denominator h) e) e
  exact point_of_twist hr (ratio_lt_one h.1 e) hw

theorem rectangle_forces_point (h : ShapeTranslate.Realizable corners) :
    ∃ x y : ℚ, 7500 < x ∧ OnMordellWeilCurve x y := by
  have hz : (0 : ℚ) ∈ corners := ⟨0, by decide, rfl⟩
  obtain ⟨t,ht,hh⟩ := (ShapeTranslate.realizable_iff hz).mp h
  apply point_of_base (t := t)
  refine ⟨ht,?_⟩
  intro d hd
  obtain ⟨r,_,he⟩ := hh _ ⟨d,hd,rfl⟩
  exact ⟨r,he⟩

/-- A translated and positively rescaled copy of the four offsets forces the same
point. The realized anchor supplies positivity even for negative translations. -/
theorem pattern_forces_point {D : Set ℚ} (h : ShapeTranslate.Realizable D)
    {o k : ℚ} (hk : 0 < k) (cells : ∀ d ∈ corners, o+k*d ∈ D) :
    ∃ x y : ℚ, 7500 < x ∧ OnMordellWeilCurve x y := by
  obtain ⟨a,L,_,hL,hw⟩ := h
  have zo : (0 : ℚ) ∈ corners := ⟨0,by decide,rfl⟩
  obtain ⟨r,hr,er⟩ := hw o (by simpa using cells 0 zo)
  apply rectangle_forces_point
  refine ⟨a+L*o,L*k,by rw [← er]; positivity,mul_pos hL hk,?_⟩
  intro d hd
  obtain ⟨x,hx,ex⟩ := hw _ (cells d hd)
  exact ⟨x,hx,by linear_combination ex⟩

/-- Every realization of the 36-quotient control restricts to the rectangle translated by 39. -/
theorem control_forces_point (h : ShapeTranslate.Realizable shape) :
    ∃ x y : ℚ, 7500 < x ∧ OnMordellWeilCurve x y := by
  apply pattern_forces_point h (o := 39) (k := 1) (by norm_num)
  rintro _ ⟨d,hd,rfl⟩
  refine ⟨39+d,?_,by push_cast; ring⟩
  simp [cornerOffsets] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

/-- The outstanding arithmetic input in Lean is exactly the absence of an affine point
in the indicated interval on one fixed elliptic curve. -/
theorem excluded_of_curve (hE : ∀ x y : ℚ, 7500 < x → ¬ OnMordellWeilCurve x y) :
    ¬ ShapeTranslate.Realizable corners ∧ ¬ ShapeTranslate.Realizable shape := by
  constructor
  · intro h
    obtain ⟨x,y,hx,he⟩ := rectangle_forces_point h
    exact hE x y hx he
  · intro h
    obtain ⟨x,y,hx,he⟩ := control_forces_point h
    exact hE x y hx he

private theorem unequal_gaps (hE : ∀ x y : ℚ, 7500 < x → ¬ OnMordellWeilCurve x y)
    {a b c d : ℚ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (rectangle : a^3+d^3=b^3+c^3) :
    53*(b^3-a^3) ≠ 47*(c^3-a^3) := by
  intro e
  apply (excluded_of_curve hE).1
  let L := (b^3-a^3)/47
  have pos : 0 < b^3-a^3 := sub_pos.mpr
    ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) hab)
  refine ⟨a^3,L,pow_pos ha _,by dsimp [L]; positivity,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  simp [cornerOffsets] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨a,ha,by simp⟩
  · exact ⟨b,ha.trans hab,by dsimp [L]; norm_num⟩
  · exact ⟨c,hc,by dsimp [L]; linarith only [e]⟩
  · exact ⟨d,hd,by dsimp [L]; linarith only [e,rectangle]⟩

/-- At every choice of two rows and two columns of a sorted root grid, the
horizontal cube gap divided by the vertical cube gap avoids both orientations. -/
theorem grid_excludes_ratios (hE : ∀ x y : ℚ, 7500 < x → ¬ OnMordellWeilCurve x y)
    {g : ResearchClaims.Grid ℚ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (g i l^3-g i j^3)/(g k j^3-g i j^3) ≠ 47/53 ∧
    (g i l^3-g i j^3)/(g k j^3-g i j^3) ≠ 53/47 := by
  have h := hg.2.2.1 i hjl
  have v := hg.2.2.2.1 j hik
  have gap := sub_pos.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) v)
  have rect : g i j^3+g k l^3=g i l^3+g k j^3 := by
    linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 i l,hg.2.2.2.2 k j,hg.2.2.2.2 k l]
  constructor
  · intro e
    apply unequal_gaps hE (hg.2.1 i j) h (hg.2.1 k j) (hg.2.1 k l) rect
    linarith only [(div_eq_iff gap.ne').mp e]
  · intro e
    apply unequal_gaps hE (hg.2.1 i j) v (hg.2.1 i l) (hg.2.1 k l) (rect.trans (add_comm ..))
    linarith only [(div_eq_iff gap.ne').mp e]

private theorem signed_denominator {t L : ℚ} (hL : L ≠ 0)
    (roots : ∀ i ∈ cornerOffsets, FourRectangles.Cube (L*(t+i))) : 3 ∣ t.den := by
  apply three_of_residues
  intro i j
  let m := cornerOffsets[i]
  let n := cornerOffsets[j]
  obtain ⟨x,hx⟩ := roots m (List.get_mem cornerOffsets i)
  obtain ⟨y,hy⟩ := roots n (List.get_mem cornerOffsets j)
  have e (k : ℕ) : (t.num : ℚ) + (t.den : ℚ)*k = (t.den : ℚ)*(t+k) := by
    rw [← t.mul_den_eq_num]
    ring
  have intprod : ∃ k : ℤ,
      (t.num+(t.den : ℤ)*m)*(t.num+(t.den : ℤ)*n)^2 = k^3 := by
    apply OMA.WitnessSearch.int_cube_of_rat_cube (r := (t.den : ℚ)/L*x*y^2)
    push_cast
    rw [e,e]
    calc
      _ = (t.den : ℚ)^3*((t+m)*(t+n)^2) := by ring
      _ = ((t.den : ℚ)/L)^3*x^3*(y^3)^2 := by rw [hx,hy]; field_simp [hL]
      _ = _ := by ring
  obtain ⟨k,hk⟩ := intprod
  refine ⟨k,?_⟩
  have eq := congrArg (fun z : ℤ => (z : ZMod 9)) hk
  push_cast at eq
  exact eq

/-- A nonzero rational scale for four signed cubes already gives an affine point.
Zero cells are excluded by the modulo-nine denominator argument. -/
theorem signed_rectangle_forces_point {t L : ℚ} (hL : L ≠ 0)
    (roots : ∀ i ∈ cornerOffsets, FourRectangles.Cube (L*(t+i))) :
    ∃ x y : ℚ, OnMordellWeilCurve x y := by
  have td := signed_denominator hL roots
  obtain ⟨a,ea⟩ := roots 0 (by decide)
  obtain ⟨b,eb⟩ := roots 47 (by decide)
  obtain ⟨c,ec⟩ := roots 53 (by decide)
  obtain ⟨d,ed⟩ := roots 100 (by decide)
  norm_num at ea eb ec ed
  have nonzero (k : ℕ) : t+(k : ℚ) ≠ 0 := by
    intro e
    have e' : t = -(k : ℚ) := by linarith
    simp [e'] at td
  let r := a*d/(b*c)
  have mark : r^3*(t+47)*(t+53)=t*(t+100) := by
    dsimp [r]
    rw [div_pow,mul_pow,mul_pow,ea,eb,ec,ed]
    have h47 : t+47 ≠ 0 := by exact_mod_cast nonzero 47
    have h53 : t+53 ≠ 0 := by exact_mod_cast nonzero 53
    field_simp [hL,h47,h53]
  have hr : r ≠ 1 := by rintro e; rw [e] at mark; nlinarith
  obtain ⟨w,hw⟩ := forced_twist (diagonal_mod_three td mark) mark
  exact ⟨_,_,twist_map hr hw⟩

/-- With the computed Mordell–Weil input, the projective four-cube curve has
only the diagonal rational point. -/
theorem signed_scale_zero_of_curve (hE : ∀ x y : ℚ, ¬ OnMordellWeilCurve x y)
    {a L : ℚ} (h : ∀ i ∈ cornerOffsets, FourRectangles.Cube (a+L*i)) : L = 0 := by
  by_contra hl
  have roots (i : ℕ) (hi : i ∈ cornerOffsets) : FourRectangles.Cube (L*(a/L+i)) := by
    rw [show L*(a/L+i)=a+L*i by field_simp]
    exact h i hi
  obtain ⟨x,y,e⟩ := signed_rectangle_forces_point hl roots
  exact hE x y e

/-- Homogeneous projective form in the order of the four normalized offsets. -/
theorem four_cubes_iff_diagonal (hE : ∀ x y : ℚ, ¬ OnMordellWeilCurve x y)
    (u v w z : ℚ) :
    (53*(v^3-u^3)=47*(w^3-u^3) ∧ 100*(v^3-u^3)=47*(z^3-u^3)) ↔
      u=v ∧ v=w ∧ w=z := by
  constructor
  · rintro ⟨e,f⟩
    let L := (v^3-u^3)/47
    have hl := signed_scale_zero_of_curve (a := u^3) (L := L) hE (by
      intro i hi
      simp only [cornerOffsets, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨u,by simp⟩
      · refine ⟨v,?_⟩; dsimp [L]; ring
      · refine ⟨w,?_⟩; dsimp [L]; linarith only [e]
      · refine ⟨z,?_⟩; dsimp [L]; linarith only [f])
    dsimp [L] at hl
    have inj := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
    exact ⟨inj (by linarith),inj (by linarith),inj (by linarith)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp

private def count (p : ℕ) [NeZero p] : ℕ := 1 +
  (Finset.univ.filter (fun t : ZMod p × ZMod p =>
    t.2^2=t.1^3-607500*t.1+1524217500)).card

theorem reduction_counts : count 7 = 5 ∧ count 11 = 16 := by decide +kernel

#print axioms four_cubes_iff_diagonal
#print axioms signed_rectangle_forces_point
#print axioms signed_scale_zero_of_curve
#print axioms norm_square
#print axioms diagonal_mod_three
#print axioms forced_twist
#print axioms point_of_twist
#print axioms corner_denominator
#print axioms point_of_base
#print axioms rectangle_forces_point
#print axioms pattern_forces_point
#print axioms grid_excludes_ratios
#print axioms control_forces_point
#print axioms excluded_of_curve
#print axioms reduction_counts

end OMA.SemiMagicCubes.ControlGlobalObstruction
