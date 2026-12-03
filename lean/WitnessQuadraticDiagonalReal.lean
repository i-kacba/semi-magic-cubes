import WitnessQuadraticDiagonal
import WitnessMovingDiagonalSectionsCertified
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! Rational interval certificates for positive real section points. -/

namespace OMA.WitnessQuadraticDiagonal

open OMA.WitnessMovingDiagonalSections

def Contact.parabolaR (h : Contact) (x : ℝ) : ℝ := h.p.2+h.slope*x+h.bend*x^2
def Cubic.evalR (g : Cubic) (x : ℝ) : ℝ := ((g.a*x+g.b)*x+g.c)*x+g.d
def quotientR (t k : ℝ) : ℝ :=
  (k^3+72*k^2+270*k+216)*t^3-3*k^3*t^2-(21*k^3+72*k^2+54*k)*t-k^3

theorem contact_factor_real (h : Contact) (hp : curve h.k h.p=0) (hq : curve h.k h.q=0)
    (hn : h.p.2≠0) (hd : h.span≠0) (x : ℝ) :
    h.parabolaR x^3-quotientR (h.p.1+x) h.k=x^2*(x-h.span)*h.cubic.evalR x := by
  have hg := double_contact h hp hn h.span
  have ht : h.p.1+h.span=h.q.1 := by unfold Contact.span; ring
  rw [second_contact h hd,ht] at hg
  change curve h.k h.q=h.span^2*h.quartic h.span at hg
  rw [hq] at hg
  have hz := (mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero 2 hd)
  have hs : 3*h.p.2^2*h.slope=derivative h.k h.p.1 := by
    unfold Contact.slope
    field_simp [hn]
  have hpr := congrArg (fun a : ℚ => (a:ℝ)) hp
  have hsr := congrArg (fun a : ℚ => (a:ℝ)) hs
  have hzr := congrArg (fun a : ℚ => (a:ℝ)) hz
  unfold curve quotient at hpr
  unfold derivative f₃ f₂ f₁ at hsr
  unfold Contact.parabolaR quotientR Cubic.evalR Contact.cubic
  dsimp
  unfold Contact.quartic at hzr
  simp only [Contact.r₀,Contact.r₁,Contact.r₂,Contact.r₃,Contact.r₄,f₃,f₂] at hzr ⊢
  push_cast at hpr hsr hzr ⊢
  linear_combination hpr+x*hsr+x^2*hzr

structure Box where
  lo : ℚ
  hi : ℚ

def Box.contains (I : Box) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)
def Box.point (c : ℚ) : Box := ⟨c,c⟩
def Box.add (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def Box.scale (I : Box) (c : ℚ) : Box :=
  if 0≤c then ⟨c*I.lo,c*I.hi⟩ else ⟨c*I.hi,c*I.lo⟩
def Box.sq (I : Box) : Box := ⟨I.lo^2,I.hi^2⟩

theorem box_point (c : ℚ) : (Box.point c).contains (c:ℝ) := ⟨le_rfl,le_rfl⟩

theorem box_add {I J : Box} {x y : ℝ} (hx : I.contains x) (hy : J.contains y) :
    (I.add J).contains (x+y) := by
  unfold Box.contains Box.add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem box_scale {I : Box} {x : ℝ} (hx : I.contains x) (c : ℚ) :
    (I.scale c).contains ((c:ℝ)*x) := by
  unfold Box.scale
  by_cases hc : 0≤c
  · rw [if_pos hc]
    have h : 0≤(c:ℝ) := by exact_mod_cast hc
    unfold Box.contains
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hx.1 h,mul_le_mul_of_nonneg_left hx.2 h⟩
  · rw [if_neg hc]
    have h : (c:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    unfold Box.contains
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hx.2 h,mul_le_mul_of_nonpos_left hx.1 h⟩

theorem box_sq {I : Box} {x : ℝ} (hx : I.contains x) (hlo : 0≤I.lo) :
    I.sq.contains (x^2) := by
  have h : 0≤(I.lo:ℝ) := by exact_mod_cast hlo
  unfold Box.sq Box.contains
  push_cast
  exact ⟨pow_le_pow_left₀ h hx.1 2,pow_le_pow_left₀ (h.trans hx.1) hx.2 2⟩

structure Affine where
  constant : ℚ
  t : ℚ
  b : ℚ
  z : ℚ

def Affine.eval (f : Affine) (t b z : ℝ) : ℝ := f.constant+f.t*t+f.b*b+f.z*z
def Affine.bound (f : Affine) (I J K : Box) : Box :=
  (((Box.point f.constant).add (I.scale f.t)).add (J.scale f.b)).add (K.scale f.z)

theorem affine_bound (f : Affine) {I J K : Box} {t b z : ℝ}
    (ht : I.contains t) (hb : J.contains b) (hz : K.contains z) :
    (f.bound I J K).contains (f.eval t b z) :=
  box_add (box_add (box_add (box_point f.constant) (box_scale ht f.t)) (box_scale hb f.b))
    (box_scale hz f.z)

def roots (q k : ℚ) : Fin 9 → Affine :=
  let μ := q^2
  let r := 3*μ/(2*k)
  let c := (2*μ^3+1)/(2*k)
  let s := (2+μ^3)/(2*k)
  let e := 3*μ^2/(2*k)
  ![⟨1/2,-1/2,0,0⟩,⟨μ/2,0,-1/2,0⟩,⟨μ/2,0,1/2,0⟩,⟨1/2,1/2,0,0⟩,
    ⟨0,r,-c,0⟩,⟨0,s,-e,0⟩,⟨0,r,c,0⟩,⟨0,s,e,0⟩,⟨0,0,0,1/(2*k)⟩]

def shiftBox (h : Contact) (I : Box) : Box := I.add (Box.point (-h.p.1))
def parabolaBox (h : Contact) (I : Box) : Box :=
  let X := shiftBox h I
  ((Box.point h.p.2).add (X.scale h.slope)).add (X.sq.scale h.bend)

theorem parabola_bound (h : Contact) {I : Box} {t : ℝ} (ht : I.contains t)
    (hx : 0≤(shiftBox h I).lo) :
    (parabolaBox h I).contains (h.parabolaR (t-h.p.1)) := by
  have hs : (shiftBox h I).contains (t-h.p.1) := by
    simpa [sub_eq_add_neg,shiftBox] using box_add ht (box_point (-h.p.1))
  exact box_add (box_add (box_point h.p.2) (box_scale hs h.slope)) (box_scale (box_sq hs hx) h.bend)

noncomputable def realDisc (q : ℚ) (t : ℝ) : ℝ := (3*t^2-(ratioGap q:ℝ))/(3*(q:ℝ)^2)

theorem root_box {q : ℚ} (hq : 0<q) {I J : Box} {t : ℝ}
    (ht : I.contains t) (hlo : 0≤I.lo) (hb : 0<J.lo)
    (hjl : J.lo≤J.hi) (hd₁ : J.lo^2≤liftDisc q I.lo)
    (hd₂ : liftDisc q I.hi≤J.hi^2) :
    ∃ b : ℝ, J.contains b ∧ b^2=realDisc q t := by
  have hloR : 0≤(I.lo:ℝ) := by exact_mod_cast hlo
  have hbR : 0<(J.lo:ℝ) := by exact_mod_cast hb
  have hjlR : (J.lo:ℝ)≤(J.hi:ℝ) := by exact_mod_cast hjl
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hden : 0<3*(q:ℝ)^2 := mul_pos (by norm_num) (pow_pos hqR 2)
  have h1 : (J.lo:ℝ)^2≤realDisc q (I.lo:ℝ) := by
    unfold realDisc
    unfold liftDisc at hd₁
    exact_mod_cast hd₁
  have h2 : realDisc q (I.hi:ℝ)≤(J.hi:ℝ)^2 := by
    unfold realDisc
    unfold liftDisc at hd₂
    exact_mod_cast hd₂
  have hm₁ : realDisc q (I.lo:ℝ)≤realDisc q t := by
    unfold realDisc
    have e := pow_le_pow_left₀ hloR ht.1 2
    apply (div_le_div_iff_of_pos_right hden).mpr
    linarith
  have hm₂ : realDisc q t≤realDisc q (I.hi:ℝ) := by
    unfold realDisc
    have e := pow_le_pow_left₀ (hloR.trans ht.1) ht.2 2
    apply (div_le_div_iff_of_pos_right hden).mpr
    linarith
  have h0 := (sq_nonneg (J.lo:ℝ)).trans (h1.trans hm₁)
  let b := Real.sqrt (realDisc q t)
  have hsq : b^2=realDisc q t := Real.sq_sqrt h0
  have hbp : 0≤b := Real.sqrt_nonneg _
  refine ⟨b,⟨?_,?_⟩,hsq⟩
  · by_contra! hbad
    have e := pow_lt_pow_left₀ hbad hbp (by decide : 2≠0)
    linarith [h1.trans hm₁]
  · by_contra! hbad
    have e := pow_lt_pow_left₀ hbad ((le_of_lt hbR).trans hjlR) (by decide : 2≠0)
    linarith [hm₂.trans h2]

theorem real_residual (h : Contact) {I : Box} (hI : I.lo<I.hi)
    (hl : h.cubic.eval (I.lo-h.p.1)<0) (hr : 0<h.cubic.eval (I.hi-h.p.1)) :
    ∃ t : ℝ, I.contains t ∧ h.cubic.evalR (t-h.p.1)=0 := by
  let f (t : ℝ) := h.cubic.evalR (t-h.p.1)
  have hf : Continuous f := by unfold f Cubic.evalR; fun_prop
  have hle : (I.lo:ℝ)≤(I.hi:ℝ) := by exact_mod_cast hI.le
  have hleft : f (I.lo:ℝ)≤0 := by
    unfold f Cubic.evalR
    unfold Cubic.eval at hl
    exact_mod_cast hl.le
  have hright : 0≤f (I.hi:ℝ) := by
    unfold f Cubic.evalR
    unfold Cubic.eval at hr
    exact_mod_cast hr.le
  exact intermediate_value_Icc hle hf.continuousOn ⟨hleft,hright⟩

def rootBounds (h : Contact) (q : ℚ) (I J : Box) (i : Fin 9) : Box :=
  (roots q h.k i).bound I J (parabolaBox h I)

theorem separated_roots (h : Contact) (q : ℚ) {I J : Box} {t b : ℝ}
    (ht : I.contains t) (hb : J.contains b) (hx : 0≤(shiftBox h I).lo)
    (hp : ∀ i, 0<(rootBounds h q I J i).lo)
    (hs : ∀ i j, i≠j → (rootBounds h q I J i).hi<(rootBounds h q I J j).lo ∨
                         (rootBounds h q I J j).hi<(rootBounds h q I J i).lo) :
    let f := fun i => (roots q h.k i).eval t b (h.parabolaR (t-h.p.1))
    (∀ i, 0<f i) ∧ Function.Injective f := by
  intro f
  have hm (i : Fin 9) : (rootBounds h q I J i).contains (f i) :=
    affine_bound _ ht hb (parabola_bound h ht hx)
  refine ⟨fun i => (show 0<((rootBounds h q I J i).lo:ℝ) by exact_mod_cast hp i).trans_le (hm i).1,?_⟩
  intro i j he
  by_contra hne
  rcases hs i j hne with hil | hjl
  · have hh : ((rootBounds h q I J i).hi:ℝ)<(rootBounds h q I J j).lo := by exact_mod_cast hil
    exact (ne_of_lt (((hm i).2.trans_lt hh).trans_le (hm j).1)) he
  · have hh : ((rootBounds h q I J j).hi:ℝ)<(rootBounds h q I J i).lo := by exact_mod_cast hjl
    exact (ne_of_lt (((hm j).2.trans_lt hh).trans_le (hm i).1)) he.symm

end OMA.WitnessQuadraticDiagonal

#print axioms OMA.WitnessQuadraticDiagonal.contact_factor_real
#print axioms OMA.WitnessQuadraticDiagonal.affine_bound
#print axioms OMA.WitnessQuadraticDiagonal.parabola_bound
#print axioms OMA.WitnessQuadraticDiagonal.root_box
#print axioms OMA.WitnessQuadraticDiagonal.real_residual
#print axioms OMA.WitnessQuadraticDiagonal.separated_roots
