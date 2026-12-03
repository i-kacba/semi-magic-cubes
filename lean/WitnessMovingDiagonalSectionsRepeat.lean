import WitnessMovingDiagonalSections

/-! Quotient chords through a rational family with a repeated row. -/

namespace OMA.WitnessMovingDiagonalSections

abbrev Point := ℚ × ℚ

def f₃ (k : ℚ) : ℚ := k^3+72*k^2+270*k+216
def f₂ (k : ℚ) : ℚ := -3*k^3
def f₁ (k : ℚ) : ℚ := -(21*k^3+72*k^2+54*k)
def derivative (k t : ℚ) : ℚ := 3*f₃ k*t^2+2*f₂ k*t+f₁ k
def curve (k : ℚ) (p : Point) : ℚ := p.2^3-quotient p.1 k
def shift (p d : Point) (u : ℚ) : Point := (p.1+u*d.1,p.2+u*d.2)
def tangent (k : ℚ) (p : Point) : Point := (3*p.2^2,derivative k p.1)
def direction (p q : Point) : Point := (q.1-p.1,q.2-p.2)
def leading (k : ℚ) (d : Point) : ℚ := d.2^3-f₃ k*d.1^3
def linear (k : ℚ) (p d : Point) : ℚ := 3*p.2^2*d.2-derivative k p.1*d.1
def quadratic (k : ℚ) (p d : Point) : ℚ := 3*p.2*d.2^2-(3*f₃ k*p.1+f₂ k)*d.1^2

theorem line_polynomial (k : ℚ) (p d : Point) (u : ℚ) :
    curve k (shift p d u)-curve k p =
      u*linear k p d+u^2*quadratic k p d+u^3*leading k d := by
  unfold curve quotient shift linear quadratic leading derivative f₃ f₂ f₁
  ring

theorem tangent_factor (k : ℚ) (p : Point) (u : ℚ) :
    curve k (shift p (tangent k p) u)-curve k p =
      u^2*(quadratic k p (tangent k p)+u*leading k (tangent k p)) := by
  rw [line_polynomial]
  have e : linear k p (tangent k p)=0 := by unfold linear tangent; ring
  rw [e]
  ring

theorem secant_factor {k : ℚ} {p q : Point} (h : curve k p=curve k q) (u : ℚ) :
    curve k (shift p (direction p q) u)-curve k p =
      u*(u-1)*(leading k (direction p q)*u-linear k p (direction p q)) := by
  have atOne : shift p (direction p q) 1=q := by
    rcases p with ⟨px,py⟩
    rcases q with ⟨qx,qy⟩
    simp [shift,direction]
  have e := line_polynomial k p (direction p q) 1
  rw [atOne,h,sub_self] at e
  norm_num at e
  rw [line_polynomial]
  linear_combination -u^2*e

def residual (k : ℚ) (p q : Point) : Option Point :=
  let d := if p=q then tangent k p else direction p q
  if leading k d=0 then none else
    let u := if p=q then -(quadratic k p d)/leading k d else linear k p d/leading k d
    some (shift p d u)

theorem tangent_covered {k u : ℚ} {p : Point} (hu : u≠0)
    (hn : leading k (tangent k p)≠0)
    (h : curve k (shift p (tangent k p) u)=curve k p) :
    residual k p p=some (shift p (tangent k p) u) := by
  have e := sub_eq_zero.mpr h
  rw [tangent_factor] at e
  have hr := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hu)
  have hp : u=-(quadratic k p (tangent k p))/leading k (tangent k p) := by
    apply (eq_div_iff hn).mpr
    linear_combination hr
  simp [residual,hn,←hp]

theorem secant_covered {k u : ℚ} {p q : Point} (hpq : p≠q) (hu : u≠0) (hu₁ : u≠1)
    (hn : leading k (direction p q)≠0) (h : curve k p=curve k q)
    (hr : curve k (shift p (direction p q) u)=curve k p) :
    residual k p q=some (shift p (direction p q) u) := by
  have e := sub_eq_zero.mpr hr
  rw [secant_factor h] at e
  have hroot := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hu₁))
  have eq : u=linear k p (direction p q)/leading k (direction p q) := by
    apply (eq_div_iff hn).mpr
    linear_combination hroot
  simp [residual,hpq,hn,←eq]

theorem repeated_axis_factor (t k : ℚ) :
    ((k+6)*t-k)^3-quotient t k =
      6*k*(k+3)*t*(4*(k+1)-(3*t+1)^2) := by
  unfold quotient
  ring

def ratioGap (q : ℚ) : ℚ := q^6-1
def repeatedT (q : ℚ) : ℚ := (2*q^3-1)/3
def signT (q : ℚ) : ℚ := (-2*q^3-1)/3
def onAxis (q t : ℚ) : Point := (t,(ratioGap q+6)*t-ratioGap q)
def repeatMark (q : ℚ) : Point := onAxis q (repeatedT q)

def starts (q : ℚ) : List Point := [(0,-ratioGap q),repeatMark q,onAxis q (signT q)]

theorem starts_on_curve (q : ℚ) : ∀ p ∈ starts q, curve (ratioGap q) p=0 := by
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl | rfl | rfl)
  · exact sub_eq_zero.mpr (quotient_degenerations 0 (ratioGap q)).2.symm
  · unfold repeatMark onAxis curve
    dsimp
    rw [repeated_axis_factor]
    unfold ratioGap repeatedT
    ring
  · unfold onAxis curve
    dsimp
    rw [repeated_axis_factor]
    unfold ratioGap signT
    ring

theorem repeat_seed_lift {q : ℚ} (hq : q≠0) (hk : ratioGap q≠0) :
    let t := repeatedT q
    let μ := q^2
    let b := (2-q^3)/(3*q)
    let k := ratioGap q
    3*t^2-3*μ*b^2=k ∧
      (3*μ*t-(2*μ^3+1)*b)/(2*k)=(μ+b)/2 ∧
      ((2+μ^3)*t-3*μ^2*b)/(2*k)=(1+t)/2 ∧
      ((k+6)*t-k)/(2*k)=((2+μ^3)*t+3*μ^2*b)/(2*k) := by
  have hkk : q^6-1≠0 := hk
  dsimp [ratioGap,repeatedT]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hq,hkk] <;> ring

def tangents (q : ℚ) : List (Option Point) :=
  (starts q).map (fun p => residual (ratioGap q) p p)

def operations (q : ℚ) : List (Option Point) :=
  tangents q ++ (tangents q).map (fun r => r.bind (residual (ratioGap q) (repeatMark q)))

theorem operations_exact {q : ℚ} {p : Point} :
    some p ∈ operations q ↔
      (∃ s ∈ starts q, residual (ratioGap q) s s=some p) ∨
      (∃ s ∈ starts q, ∃ t,
        residual (ratioGap q) s s=some t ∧ residual (ratioGap q) (repeatMark q) t=some p) := by
  simp only [operations,tangents,List.mem_append,List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨r,⟨s,hs,rfl⟩,hr⟩
    cases he : residual (ratioGap q) s s with
    | none => simp [he] at hr
    | some t => exact ⟨s,hs,t,he,by simpa [he] using hr⟩
  · rintro ⟨s,hs,t,he,hr⟩
    exact ⟨some t,⟨s,hs,he⟩,hr⟩

end OMA.WitnessMovingDiagonalSections

#print axioms OMA.WitnessMovingDiagonalSections.line_polynomial
#print axioms OMA.WitnessMovingDiagonalSections.tangent_factor
#print axioms OMA.WitnessMovingDiagonalSections.secant_factor
#print axioms OMA.WitnessMovingDiagonalSections.tangent_covered
#print axioms OMA.WitnessMovingDiagonalSections.secant_covered
#print axioms OMA.WitnessMovingDiagonalSections.repeated_axis_factor
#print axioms OMA.WitnessMovingDiagonalSections.starts_on_curve
#print axioms OMA.WitnessMovingDiagonalSections.repeat_seed_lift
#print axioms OMA.WitnessMovingDiagonalSections.operations_exact
