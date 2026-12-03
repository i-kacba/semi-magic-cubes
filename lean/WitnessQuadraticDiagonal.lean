import WitnessMovingDiagonalSectionsRepeat

/-! Parabolas with a prescribed double contact and a second marked point. -/

namespace OMA.WitnessQuadraticDiagonal

open OMA.WitnessMovingDiagonalSections

structure Contact where
  k : ℚ
  p : Point
  q : Point

def Contact.span (h : Contact) : ℚ := h.q.1-h.p.1
def Contact.slope (h : Contact) : ℚ := derivative h.k h.p.1/(3*h.p.2^2)
def Contact.bend (h : Contact) : ℚ :=
  (h.q.2-h.p.2-h.slope*h.span)/h.span^2

def Contact.parabola (h : Contact) (x : ℚ) : ℚ := h.p.2+h.slope*x+h.bend*x^2

structure Cubic where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def Cubic.eval (g : Cubic) (x : ℚ) : ℚ := ((g.a*x+g.b)*x+g.c)*x+g.d

def Contact.r₀ (h : Contact) : ℚ :=
  3*h.p.2^2*h.bend+3*h.p.2*h.slope^2-(3*f₃ h.k*h.p.1+f₂ h.k)
def Contact.r₁ (h : Contact) : ℚ := 6*h.p.2*h.slope*h.bend+h.slope^3-f₃ h.k
def Contact.r₂ (h : Contact) : ℚ := 3*h.p.2*h.bend^2+3*h.slope^2*h.bend
def Contact.r₃ (h : Contact) : ℚ := 3*h.slope*h.bend^2
def Contact.r₄ (h : Contact) : ℚ := h.bend^3

def Contact.quartic (h : Contact) (x : ℚ) : ℚ :=
  (((h.r₄*x+h.r₃)*x+h.r₂)*x+h.r₁)*x+h.r₀

def Contact.cubic (h : Contact) : Cubic :=
  let a := h.r₄
  let b := h.r₃+h.span*a
  let c := h.r₂+h.span*b
  let d := h.r₁+h.span*c
  ⟨a,b,c,d⟩

theorem first_contact (h : Contact) : h.parabola 0=h.p.2 := by simp [Contact.parabola]

theorem second_contact (h : Contact) (hd : h.span≠0) : h.parabola h.span=h.q.2 := by
  unfold Contact.parabola Contact.bend
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  ring

theorem double_contact (h : Contact) (hp : curve h.k h.p=0) (hn : h.p.2≠0) (x : ℚ) :
    h.parabola x^3-quotient (h.p.1+x) h.k=x^2*h.quartic x := by
  have hd : 3*h.p.2^2*h.slope=derivative h.k h.p.1 := by
    unfold Contact.slope
    field_simp [hn]
  unfold curve quotient at hp
  unfold derivative f₃ f₂ f₁ at hd
  unfold Contact.parabola Contact.quartic Contact.r₀ Contact.r₁ Contact.r₂ Contact.r₃ Contact.r₄
  unfold quotient f₃ f₂
  linear_combination hp+x*hd

theorem contact_factor (h : Contact) (hp : curve h.k h.p=0) (hq : curve h.k h.q=0)
    (hn : h.p.2≠0) (hd : h.span≠0) (x : ℚ) :
    h.parabola x^3-quotient (h.p.1+x) h.k=x^2*(x-h.span)*h.cubic.eval x := by
  have he := double_contact h hp hn h.span
  have ht : h.p.1+h.span=h.q.1 := by unfold Contact.span; ring
  rw [second_contact h hd,ht] at he
  change curve h.k h.q=h.span^2*h.quartic h.span at he
  rw [hq] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 hd)
  rw [double_contact h hp hn x]
  unfold Contact.quartic at hz ⊢
  unfold Contact.cubic Cubic.eval
  linear_combination x^2*hz

theorem residual_required (h : Contact) (hp : curve h.k h.p=0) (hq : curve h.k h.q=0)
    (hn : h.p.2≠0) (hd : h.span≠0) {x : ℚ} (hx : x≠0) (hxq : x≠h.span)
    (hz : h.parabola x^3=quotient (h.p.1+x) h.k) : h.cubic.eval x=0 := by
  have he := contact_factor h hp hq hn hd x
  rw [hz,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 hx) (sub_ne_zero.mpr hxq))

def marks (q : ℚ) : List Point := starts q ++ (tangents q).filterMap id

def contact (q : ℚ) (i j : ℕ) : Contact :=
  ⟨ratioGap q,(marks q)[i]!,(marks q)[j]!⟩

end OMA.WitnessQuadraticDiagonal

#print axioms OMA.WitnessQuadraticDiagonal.first_contact
#print axioms OMA.WitnessQuadraticDiagonal.second_contact
#print axioms OMA.WitnessQuadraticDiagonal.double_contact
#print axioms OMA.WitnessQuadraticDiagonal.contact_factor
#print axioms OMA.WitnessQuadraticDiagonal.residual_required
