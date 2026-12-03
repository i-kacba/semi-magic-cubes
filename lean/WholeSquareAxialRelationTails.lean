import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Ordered ratios of incomplete elliptic integrals on physical gap triples. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRelationTails

open Set MeasureTheory

def base (a t : ℝ) : ℝ := 1 + (a-1)*t^3
noncomputable def factor (a t : ℝ) : ℝ := (base a t) ^ (-(2/3:ℝ))
noncomputable def density (a b t : ℝ) : ℝ := factor a t * factor b t
noncomputable def band (a b s t : ℝ) : ℝ := ∫ x in s..t, density a b x
noncomputable abbrev mass (a b : ℝ) := band a b 0

private theorem base_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc 0 1) : 0 < base a t := by
  rcases ht with ⟨hl,hu⟩
  have hp : t^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ hl hu 3
  by_cases h : t=0
  · simp [base,h]
  · have := mul_pos ha (pow_pos (lt_of_le_of_ne hl (Ne.symm h)) 3)
    unfold base
    nlinarith only [hp,this]

private theorem density_pos {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Icc 0 1) :
    0 < density a b t :=
  mul_pos (Real.rpow_pos_of_pos (base_pos ha ht) _) (Real.rpow_pos_of_pos (base_pos hb ht) _)

private theorem densCont {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ContinuousOn (density a b) (Icc 0 1) := by
  have hc (z : ℝ) : Continuous (base z) := by unfold base; fun_prop
  exact ((hc a).continuousOn.rpow_const (fun t ht => Or.inl (base_pos ha ht).ne')).mul
    ((hc b).continuousOn.rpow_const (fun t ht => Or.inl (base_pos hb ht).ne'))

private theorem factor_ratio {a c x : ℝ} (ha : 0<a) (hc : 0<c) (hx : x ∈ Icc 0 1) :
    factor c x / factor a x = (base a x / base c x) ^ (2/3:ℝ) := by
  rw [Real.div_rpow (base_pos ha hx).le (base_pos hc hx).le]
  simp only [factor,Real.rpow_neg (base_pos ha hx).le,Real.rpow_neg (base_pos hc hx).le]
  simp only [div_eq_mul_inv,inv_inv,mul_comm]

private theorem tilt {a b c x y : ℝ} (ha : 0<a) (hb : 0<b) (hc : a<c)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (xy : x<y) :
    density c b y / density a b y < density c b x / density a b x := by
  have cancel (t : ℝ) (ht : t ∈ Icc 0 1) :
      density c b t / density a b t = factor c t / factor a t :=
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos (base_pos hb ht) _).ne'
  rw [cancel _ hy,cancel _ hx,factor_ratio ha (ha.trans hc) hy,factor_ratio ha (ha.trans hc) hx]
  apply Real.rpow_lt_rpow (div_nonneg (base_pos ha hy).le (base_pos (ha.trans hc) hy).le) _ (by norm_num)
  apply (div_lt_div_iff₀ (base_pos (ha.trans hc) hy) (base_pos (ha.trans hc) hx)).mpr
  have h := mul_pos (sub_pos.mpr hc)
    (sub_pos.mpr ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) xy))
  unfold base
  nlinarith only [h]

private theorem subIcc {s u : ℝ} (hs : 0≤s) (hu : u≤1) : Icc s u ⊆ Icc (0:ℝ) 1 :=
  fun _ h => ⟨hs.trans h.1,h.2.trans hu⟩

theorem band_pos {a b s u : ℝ} (ha : 0<a) (hb : 0<b) (hs : 0≤s) (hu : s<u) (hu' : u≤1) :
    0 < band a b s u := by
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => 0) (g:=density a b) hu continuousOn_const ((densCont ha hb).mono (subIcc hs hu'))
    (fun x hx => (density_pos ha hb ⟨hs.trans hx.1.le,hx.2.trans hu'⟩).le)
    ⟨s,⟨le_rfl,hu.le⟩,density_pos ha hb ⟨hs,hu.le.trans hu'⟩⟩
  simpa [band] using e

/-- Increasing the first endpoint strictly increases every normalized positive tail. -/
theorem band_ratio_left {a b c s u v : ℝ} (ha : 0<a) (hb : 0<b) (hc : a<c)
    (hs : 0≤s) (su : s<u) (huv : u<v) (hv : v≤1) :
    band a b s u / band a b s v < band c b s u / band c b s v := by
  have hu : 0<u := hs.trans_lt su
  let f := density a b
  let g := density c b
  let k := g u / f u
  have U : u ∈ Icc (0:ℝ) 1 := ⟨hu.le,huv.le.trans hv⟩
  have V : v ∈ Icc (0:ℝ) 1 := ⟨hu.le.trans huv.le,hv⟩
  have cmpL {x : ℝ} (hx : x ∈ Icc 0 1) (lt : x<u) : k*f x < g x :=
    (lt_div_iff₀ (density_pos ha hb hx)).mp (tilt ha hb hc hx U lt)
  have cmpR {x : ℝ} (hx : x ∈ Icc 0 1) (lt : u<x) : g x < k*f x :=
    (div_lt_iff₀ (density_pos ha hb hx)).mp (tilt ha hb hc U hx lt)
  have eqU : k*f u=g u := div_mul_cancel₀ _ (density_pos ha hb U).ne'
  have cf := densCont ha hb
  have cg := densCont (ha.trans hc) hb
  have ck : ContinuousOn (fun t => k*f t) (Icc 0 1) := continuousOn_const.mul cf
  have lo := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => k*f t) (g:=g) su (ck.mono (subIcc hs U.2)) (cg.mono (subIcc hs U.2))
    (fun x hx => by
      rcases lt_or_eq_of_le hx.2 with h|rfl
      · exact (cmpL ⟨hs.trans hx.1.le,h.le.trans U.2⟩ h).le
      · exact eqU.le)
    ⟨s,⟨le_rfl,su.le⟩,cmpL ⟨hs,su.le.trans U.2⟩ su⟩
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=g) (g:=fun t => k*f t) huv (cg.mono (subIcc U.1 hv)) (ck.mono (subIcc U.1 hv))
    (fun x hx => (cmpR ⟨U.1.trans hx.1.le,hx.2.trans hv⟩ hx.1).le)
    ⟨v,⟨huv.le,le_rfl⟩,cmpR V huv⟩
  rw [intervalIntegral.integral_const_mul] at lo hi
  have split (p : ℝ → ℝ) (hp : ContinuousOn p (Icc 0 1)) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hp.mono (subIcc hs U.2)).intervalIntegrable_of_Icc su.le (μ:=volume))
      ((hp.mono (subIcc U.1 hv)).intervalIntegrable_of_Icc huv.le (μ:=volume))
  have inter : 0 < ∫ t in u..v, f t := by
    have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ => 0) (g:=f) huv continuousOn_const (cf.mono (subIcc U.1 hv))
      (fun x hx => (density_pos ha hb ⟨U.1.trans hx.1.le,hx.2.trans hv⟩).le)
      ⟨v,⟨huv.le,le_rfl⟩,density_pos ha hb V⟩
    simpa using e
  apply (div_lt_div_iff₀ (band_pos ha hb hs (su.trans huv) hv)
    (band_pos (ha.trans hc) hb hs (su.trans huv) hv)).mpr
  change (∫ t in s..u, f t)*(∫ t in s..v, g t) < (∫ t in s..u, g t)*(∫ t in s..v, f t)
  rw [← split f cf, ← split g cg]
  have fpos : 0 < ∫ t in s..u, f t := band_pos ha hb hs su U.2
  have h₁ := mul_lt_mul_of_pos_left hi fpos
  have h₂ := mul_lt_mul_of_pos_right lo inter
  nlinarith only [h₁,h₂]

/-- Increasing the first endpoint strictly increases every normalized positive tail. -/
theorem mass_ratio_left {a b c u v : ℝ} (ha : 0<a) (hb : 0<b) (hc : a<c)
    (hu : 0<u) (huv : u<v) (hv : v≤1) :
    mass a b u / mass a b v < mass c b u / mass c b v :=
  band_ratio_left ha hb hc le_rfl hu huv hv

theorem mass_ratio_right {a b c u v : ℝ} (ha : 0<a) (hb : 0<b) (hc : b<c)
    (hu : 0<u) (huv : u<v) (hv : v≤1) :
    mass a b u / mass a b v < mass a c u / mass a c v := by
  simpa only [mass,band,density,mul_comm (factor b _),mul_comm (factor c _)] using
    mass_ratio_left hb ha hc hu huv hv

/-- Strict comparison for all ratios of marks in increasing compact coordinates. -/
def TailOrder (f g : ℝ → ℝ) : Prop :=
  ∀ {u v}, 0 < u → u < v → v ≤ 1 → f u / f v < g u / g v

theorem ordered_gaps {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    TailOrder (mass a b) (mass a c) ∧ TailOrder (mass a c) (mass b c) ∧
    TailOrder (mass a b) (mass b c) := by
  have L : TailOrder (mass a b) (mass a c) := fun hu huv hv =>
    mass_ratio_right ha (ha.trans hab) hbc hu huv hv
  have R : TailOrder (mass a c) (mass b c) := fun hu huv hv =>
    mass_ratio_left ha ((ha.trans hab).trans hbc) hab hu huv hv
  exact ⟨L,R,fun hu huv hv => (L hu huv hv).trans (R hu huv hv)⟩

private theorem weighted_lt {m n x X y Y : ℝ} (hm : 0≤m) (hn : 0≤n) (nz : 0<m ∨ 0<n)
    (hx : x<X) (hy : y<Y) : m*x+n*y < m*X+n*Y := by
  rcases nz with h|h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hn)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le hm) (mul_lt_mul_of_pos_left hy h)

private theorem normalize {e m n x y z : ℝ} (hz : z ≠ 0) (h : e*z=m*x+n*y) :
    e = m*(x/z)+n*(y/z) := by field_simp; linarith only [h]

/-- A fixed zero-winding relation isolated at either end cannot recur between ordered gaps.
The compact coordinates satisfy u₂<u₁<u₀ for physical offsets C₀<C₁<C₂. -/
theorem endpoint_types {f g : ℝ → ℝ} (ord : TailOrder f g)
    (fp : ∀ t ∈ Ioc (0:ℝ) 1, 0<f t) (gp : ∀ t ∈ Ioc (0:ℝ) 1, 0<g t)
    {u v w e m n : ℝ} (hu : 0<u) (uv : u<v) (vw : v<w) (hw : w≤1)
    (hm : 0≤m) (hn : 0≤n) (nz : 0<m ∨ 0<n) :
    ¬ (e*f w=m*f v+n*f u ∧ e*g w=m*g v+n*g u) ∧
    ¬ (e*f u=m*f v+n*f w ∧ e*g u=m*g v+n*g w) := by
  have U : u ∈ Ioc (0:ℝ) 1 := ⟨hu,(uv.trans vw).le.trans hw⟩
  have V : v ∈ Ioc (0:ℝ) 1 := ⟨hu.trans uv,vw.le.trans hw⟩
  have W : w ∈ Ioc (0:ℝ) 1 := ⟨hu.trans (uv.trans vw),hw⟩
  constructor
  · rintro ⟨ef,eg⟩
    have h := weighted_lt hm hn nz (ord V.1 vw hw) (ord hu (uv.trans vw) hw)
    linarith only [h,normalize (fp _ W).ne' ef,normalize (gp _ W).ne' eg]
  · rintro ⟨ef,eg⟩
    have invCmp {t : ℝ} (ut : u<t) (ht : t ∈ Ioc (0:ℝ) 1) :
        g t/g u < f t/f u := by
      have h := (div_lt_div_iff₀ (fp _ ht) (gp _ ht)).mp (ord hu ut ht.2)
      apply (div_lt_div_iff₀ (gp _ U) (fp _ U)).mpr
      linarith only [h]
    have h := weighted_lt hm hn nz (invCmp uv V) (invCmp (uv.trans vw) W)
    linarith only [h,normalize (fp _ U).ne' ef,normalize (gp _ U).ne' eg]

/-- Strict arc bounds rule out winding when both total coefficient weights are at most three. -/
theorem no_winding {T x y z e m n : ℝ} (ht : 0<T)
    (px : 0<x) (py : 0<y) (pz : 0<z) (ux : 3*x<T) (uy : 3*y<T) (uz : 3*z<T)
    (he : 0<e) (hm : 0≤m) (hn : 0≤n) (ce : e≤3) (cmn : m+n≤3) {k : ℤ}
    (h : e*x-(m*y+n*z)=(k:ℝ)*T) : k=0 := by
  have upper : e*x < T := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ce px.le) ux
  have yz : m*y+n*z ≤ (m+n)*max y z := by
    rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hm)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)
  have lower : m*y+n*z < T := by
    apply lt_of_le_of_lt (yz.trans (mul_le_mul_of_nonneg_right cmn (py.le.trans (le_max_left _ _))))
    rcases le_total y z with h|h
    · simpa [max_eq_right h] using uz
    · simpa [max_eq_left h] using uy
  by_contra hnz
  rcases lt_or_gt_of_ne hnz with hneg|hpos
  · have hk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    linarith only [h,mul_le_mul_of_nonneg_right hk ht.le,lower,mul_pos he px]
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
    linarith only [h,mul_le_mul_of_nonneg_right hk ht.le,upper,mul_nonneg hm py.le,mul_nonneg hn pz.le]

noncomputable def root (a t : ℝ) : ℝ := (base a t)^(1/3:ℝ)/t

theorem root_cube {a t : ℝ} (ha : 0<a) (ht : t ∈ Ioc (0:ℝ) 1) :
    root a t ^ 3 = 1/t^3 + a-1 := by
  have hp := base_pos ha ⟨ht.1.le,ht.2⟩
  rw [root,div_pow,← Real.rpow_mul_natCast hp.le]
  norm_num
  unfold base
  field_simp [ht.1.ne']
  ring

/-- The pullback of the invariant differential -dx/y² is the compact density dt. -/
theorem invariant_differential {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (root a) (-(density a b t)*(root b t)^2) t := by
  have A := base_pos ha ⟨ht.1.le,ht.2⟩
  have B := base_pos hb ⟨ht.1.le,ht.2⟩
  have der : HasDerivAt (base a) (0+(a-1)*(3*t^2)) t := by
    exact (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_pow 3 t).const_mul (a-1))
  have der' := ((der.rpow_const (p:=(1/3:ℝ)) (Or.inl A.ne')).div (hasDerivAt_id t) ht.1.ne')
  change HasDerivAt (root a) _ t at der'
  convert der' using 1
  have ap : base a t ^ (1/3:ℝ) = base a t ^ (-(2/3:ℝ)) * base a t := by
    rw [← Real.rpow_add_one A.ne']; norm_num
  unfold density factor root
  rw [div_pow,← Real.rpow_mul_natCast B.le,Real.rpow_neg B.le,ap]
  norm_num
  field_simp [ht.1.ne', (Real.rpow_pos_of_pos B (2/3:ℝ)).ne']
  unfold base
  ring

theorem band_as_difference {a b s t : ℝ} (ha : 0<a) (hb : 0<b)
    (hs : 0≤s) (hst : s≤t) (ht : t≤1) :
    band a b s t = mass a b t - mass a b s := by
  have hc := densCont ha hb
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (subIcc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs (μ:=volume))
    ((hc.mono (subIcc hs ht)).intervalIntegrable_of_Icc hst (μ:=volume))
  change (∫ x in s..t, density a b x) = _-_
  exact eq_sub_of_add_eq' h

theorem ordered_truncated_gaps {a b c s u v : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hs : 0≤s) (su : s<u) (uv : u<v) (hv : v≤1) :
    let r := fun i j => (mass i j u - mass i j s)/(mass i j v-mass i j s)
    r a b < r a c ∧ r a c < r b c ∧ r a b < r b c := by
  dsimp only
  have B := ha.trans hab
  have C := B.trans hbc
  simp only [← band_as_difference ha B hs su.le (uv.le.trans hv),
    ← band_as_difference ha C hs su.le (uv.le.trans hv),← band_as_difference B C hs su.le (uv.le.trans hv),
    ← band_as_difference ha B hs (su.trans uv).le hv,← band_as_difference ha C hs (su.trans uv).le hv,
    ← band_as_difference B C hs (su.trans uv).le hv]
  have h₁ := band_ratio_left B ha hbc hs su uv hv
  have h₂ := band_ratio_left ha C hab hs su uv hv
  simp only [band,density,mul_comm (factor b _),mul_comm (factor c _)] at h₁
  exact ⟨h₁,h₂,h₁.trans h₂⟩

private theorem middle_eq {x y z a b c : ℝ} (h : a*z+c*x=b*y) (hxz : x<z) :
    a = b*((y-x)/(z-x))+(b-a-c)*(x/(z-x)) := by
  field_simp [(sub_pos.mpr hxz).ne']; linarith only [h]

/-- A fixed middle-isolated type is also excluded on two gaps when its coefficient
is at least the sum of the two outer coefficients. Equality includes 2P₁=P₀+P₂. -/
theorem middle_types {x y z X Y Z a b c : ℝ}
    (pz : 0<z) (pZ : 0<Z) (xz : x<z) (XZ : X<Z)
    (ratio : x/z<X/Z) (bandratio : (y-x)/(z-x)<(Y-X)/(Z-X))
    (mid : 0<b) (weights : a+c≤b) :
    ¬ (a*z+c*x=b*y ∧ a*Z+c*X=b*Y) := by
  rintro ⟨e,E⟩
  have odds : x/(z-x)<X/(Z-X) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr xz) (sub_pos.mpr XZ)).mpr
    nlinarith only [(div_lt_div_iff₀ pz pZ).mp ratio]
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left bandratio mid)
    (mul_le_mul_of_nonneg_left odds.le (show 0≤b-a-c by linarith only [weights]))
  linarith only [h,middle_eq e xz,middle_eq E XZ]

/-- Among middle-isolated relations of weight at most three on either side, the
only type that can repeat in two gaps is P₀+2P₂=2P₁. -/
theorem small_middle_repeat {x y z X Y Z : ℝ} (px : 0<x) (py : 0<y) (yz : y<z)
    (pZ : 0<Z) (xz : x<z) (XZ : X<Z) (ratio : x/z<X/Z)
    (bandratio : (y-x)/(z-x)<(Y-X)/(Z-X)) {a b c : ℕ}
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (cap : a+c≤3) (inner : b≤3)
    (e : (a:ℝ)*z+c*x=b*y) (E : (a:ℝ)*Z+c*X=b*Y) :
    a=1 ∧ b=2 ∧ c=2 := by
  have ab : a<b := by
    by_contra! h
    have r : (b:ℝ)≤a := by exact_mod_cast h
    have ap : 0<(a:ℝ) := by exact_mod_cast pa
    have cp : 0<(c:ℝ) := by exact_mod_cast pc
    linarith only [mul_le_mul_of_nonneg_right r py.le,mul_lt_mul_of_pos_left yz ap,
      mul_pos cp px,e]
  have ba : b<a+c := by
    by_contra! h
    have br : 0<(b:ℝ) := by exact_mod_cast pb
    exact middle_types (py.trans yz) pZ xz XZ ratio bandratio br (by exact_mod_cast h) ⟨e,E⟩
  omega

theorem repeated_type_divisibility {G : Type*} [AddCommGroup G] {P Q R : G}
    (h : P+2 • R=2 • Q) : P=2 • (Q-R) := by
  calc P = (P+2 • R)-2 • R := by abel
       _ = 2 • (Q-R) := by rw [h]; abel

#print axioms small_middle_repeat
#print axioms repeated_type_divisibility
#print axioms band_ratio_left
#print axioms ordered_truncated_gaps
#print axioms middle_types

#print axioms root_cube
#print axioms invariant_differential

#print axioms ordered_gaps
#print axioms endpoint_types
#print axioms no_winding

#print axioms mass_ratio_left
#print axioms mass_ratio_right

end OMA.SemiMagicCubes.WholeSquareAxialRelationTails
