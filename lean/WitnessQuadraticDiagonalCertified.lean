import WitnessQuadraticDiagonalResidue
import WitnessQuadraticDiagonalReal

/-! The exact eight positive-window Hermite sections selected by the real survey. -/

namespace OMA.WitnessQuadraticDiagonal

open OMA.WitnessMovingDiagonalSections
open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)

structure Trial where
  q : ℚ
  i : ℕ
  j : ℕ
  modulus : ℕ
  t : Box
  b : Box

def Trial.section (e : Trial) : Contact := contact e.q e.i e.j

def trials : List Trial :=
  [⟨9/8,3,1,13,⟨205055/337629,361594/595375⟩,⟨5780472273/40000000000,72255903421/500000000000⟩⟩,
   ⟨9/8,4,0,5,⟨85043/119092,1356944/1900229⟩,⟨181898251291/500000000000,36379650259/100000000000⟩⟩,
   ⟨8/7,3,1,17,⟨658003/925168,722711/1016149⟩,⟨67934415527/250000000000,271737662111/1000000000000⟩⟩,
   ⟨8/7,4,0,17,⟨641012/726839,636247/721436⟩,⟨26553858773/50000000000,66384646933/125000000000⟩⟩,
   ⟨7/6,3,1,5,⟨282008/325581,280733/324109⟩,⟨84512555027/200000000000,422562775151/1000000000000⟩⟩,
   ⟨7/6,4,3,23,⟨354053/426340,339041/408263⟩,⟨183052841017/500000000000,91526420511/250000000000⟩⟩,
   ⟨7/6,4,5,19,⟨414165/549251,453596/601543⟩,⟨26546549779/125000000000,1327327489/6250000000⟩⟩,
   ⟨6/5,4,5,19,⟨583453/587112,559375/562883⟩,⟨475496649451/1000000000000,29718540591/62500000000⟩⟩]

def Trial.CurveChecks (e : Trial) : Prop :=
  let h := e.section
  curve h.k h.p=0 ∧ curve h.k h.q=0 ∧ h.p.2≠0 ∧ h.q.2≠0 ∧ h.span≠0 ∧ h.bend≠0

def Trial.WindowChecks (e : Trial) : Prop :=
  let h := e.section
  let I := e.t
  let J := e.b
  0<e.q ∧ 0<h.k ∧ 0<I.lo ∧ I.lo<I.hi ∧ I.hi<1 ∧
    h.p.1<I.lo ∧ (h.q.1<I.lo ∨ I.hi<h.q.1) ∧
    0<J.lo ∧ J.lo≤J.hi ∧ J.lo^2≤liftDisc e.q I.lo ∧ liftDisc e.q I.hi≤J.hi^2 ∧
    h.cubic.eval (I.lo-h.p.1)<0 ∧ 0<h.cubic.eval (I.hi-h.p.1) ∧
    (∀ i, 0<(rootBounds h e.q I J i).lo) ∧
    (∀ i j, i≠j → (rootBounds h e.q I J i).hi<(rootBounds h e.q I J j).lo ∨
                         (rootBounds h e.q I J j).hi<(rootBounds h e.q I J i).lo)

def Trial.ResidueChecks (e : Trial) : Prop :=
  1<e.modulus ∧ rejects e.section.cubic.cleared e.modulus=true ∧
    liftStatus e.q (some e.section.p)≠6 ∧ liftStatus e.q (some e.section.q)≠6

instance (e : Trial) : Decidable e.CurveChecks := by unfold Trial.CurveChecks; infer_instance
instance (e : Trial) : Decidable e.WindowChecks := by unfold Trial.WindowChecks; infer_instance
instance (e : Trial) : Decidable e.ResidueChecks := by unfold Trial.ResidueChecks; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem all_checked :
    trials.length=8 ∧
    trials.all (fun e => decide (e.CurveChecks ∧ e.WindowChecks ∧ e.ResidueChecks))=true := by
  decide +kernel

theorem trial_checks {e : Trial} (he : e ∈ trials) :
    e.CurveChecks ∧ e.WindowChecks ∧ e.ResidueChecks :=
  of_decide_eq_true (List.all_eq_true.mp all_checked.2 e he)

theorem real_window {e : Trial} (he : e ∈ trials) :
    let h := e.section
    ∃ t b : ℝ, e.t.contains t ∧ e.b.contains b ∧ h.cubic.evalR (t-h.p.1)=0 ∧
      b^2=realDisc e.q t ∧ (h.parabolaR (t-h.p.1))^3=quotientR t h.k ∧
      (∀ i, 0<(roots e.q h.k i).eval t b (h.parabolaR (t-h.p.1))) ∧
      Function.Injective (fun i => (roots e.q h.k i).eval t b (h.parabolaR (t-h.p.1))) := by
  intro h
  obtain ⟨⟨hp,hq,hn,_,hd,_⟩,⟨hqpos,_,hlo,hi,_,hx,_,hblo,hbhi,h₁,h₂,hl,hr,hpos,hsep⟩,_⟩ :=
    trial_checks he
  obtain ⟨t,ht,htRoot⟩ := real_residual h hi hl hr
  obtain ⟨b,hb,hbRoot⟩ := root_box hqpos ht hlo.le hblo hbhi h₁ h₂
  have hx₀ : 0≤(shiftBox h e.t).lo := by
    change 0≤e.t.lo+ -h.p.1
    linarith
  have e₀ := contact_factor_real h hp hq hn hd (t-h.p.1)
  have et : (h.p.1:ℝ)+(t-h.p.1)=t := by ring
  rw [et,htRoot,mul_zero] at e₀
  exact ⟨t,b,ht,hb,htRoot,hbRoot,sub_eq_zero.mp e₀,separated_roots h e.q ht hb hx₀ hpos hsep⟩

theorem only_marked_rational {e : Trial} (he : e ∈ trials) {t : ℚ}
    (hz : (e.section.parabola (t-e.section.p.1))^3=quotient t e.section.k) :
    t=e.section.p.1 ∨ t=e.section.q.1 := by
  let h := e.section
  obtain ⟨⟨hp,hq,hn,_,hd,_⟩,_,⟨hm,hm₀,_,_⟩⟩ := trial_checks he
  by_contra hh
  have h₁ : t-h.p.1≠0 := sub_ne_zero.mpr (fun ep => hh (Or.inl ep))
  have h₂ : t-h.p.1≠h.span := by
    unfold Contact.span
    intro eq
    exact hh (Or.inr (by linarith))
  have et : h.p.1+(t-h.p.1)=t := by ring
  have hz' : h.parabola (t-h.p.1)^3=quotient (h.p.1+(t-h.p.1)) h.k := by rw [et]; exact hz
  exact residue_excludes hm hm₀ (residual_required h hp hq hn hd h₁ h₂ hz')

theorem no_distinct_rational_lift {e : Trial} (he : e ∈ trials) {t b : ℚ}
    (ht : 0<t) (ht₁ : t<1) (hk : 0<ratioGap e.q) (hw : ratioGap e.q<3*t^2)
    (hb : 0≤b) (hdisc : b^2=liftDisc e.q t)
    (hz : (e.section.parabola (t-e.section.p.1))^3=quotient t e.section.k)
    (hpos : (liftRoots e.q (t,e.section.parabola (t-e.section.p.1)) b).all
      (fun r => decide (0<r))=true)
    (hd : (liftRoots e.q (t,e.section.parabola (t-e.section.p.1)) b).Nodup) : False := by
  let h := e.section
  let z := h.parabola (t-h.p.1)
  have hs : sqrt? (liftDisc e.q t)=some b := by rw [←hdisc,sqrt_of_square hb]
  have hwin : 0<t ∧ t<1 ∧ 0<ratioGap e.q ∧ ratioGap e.q<3*t^2 := ⟨ht,ht₁,hk,hw⟩
  have hcase : liftStatus e.q (some (t,z))=6 := by
    rw [liftStatus,if_neg ht.ne',if_neg (fun h => h hwin),hs]
    simp [z,h,hpos,hd]
  obtain ⟨⟨_,_,_,_,hspan,_⟩,_,_,_,hp,hq⟩ := trial_checks he
  rcases only_marked_rational he hz with ep | eq
  · have ez : z=h.p.2 := by dsimp [z,h]; rw [ep,sub_self,first_contact]
    exact hp (by simpa only [ep,ez] using hcase)
  · have ez : z=h.q.2 := by dsimp [z,h]; rw [eq]; exact second_contact h hspan
    exact hq (by simpa only [eq,ez] using hcase)

end OMA.WitnessQuadraticDiagonal

#print axioms OMA.WitnessQuadraticDiagonal.all_checked
#print axioms OMA.WitnessQuadraticDiagonal.trial_checks
#print axioms OMA.WitnessQuadraticDiagonal.real_window
#print axioms OMA.WitnessQuadraticDiagonal.only_marked_rational
#print axioms OMA.WitnessQuadraticDiagonal.no_distinct_rational_lift
