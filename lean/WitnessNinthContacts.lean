import WitnessCommonProduct

/-! Exact residual intersections for cubic contacts on a ninth-root sextic. -/

namespace OMA.WitnessNinthContacts

open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)

structure Cubic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ

def Cubic.eval (p : Cubic) (x : ℚ) : ℚ := p.c0+p.c1*x+p.c2*x^2+p.c3*x^3

structure Quartic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ

def Quartic.eval (m : Quartic) (x : ℚ) : ℚ := m.c0+m.c1*x+m.c2*x^2+m.c3*x^3+x^4

structure Quadratic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ

def Quadratic.eval (q : Quadratic) (x : ℚ) : ℚ := q.c0+q.c1*x+q.c2*x^2

def sextic (D E x : ℚ) : ℚ := x^6+(4*E-2*D)*x^3+D^2

def factor (a b c d : ℚ) : Quartic :=
  ⟨a*b*c*d,-(a*b*c+a*b*d+a*c*d+b*c*d),a*b+a*c+a*d+b*c+b*d+c*d,-(a+b+c+d)⟩

theorem factor_eval (a b c d x : ℚ) :
    (factor a b c d).eval x=(x-a)*(x-b)*(x-c)*(x-d) := by
  unfold factor Quartic.eval
  ring

def residual (p : Cubic) (m : Quartic) : Quadratic :=
  let a := 1-p.c3^2
  let b := -2*p.c3*p.c2-a*m.c3
  ⟨-(2*p.c3*p.c1+p.c2^2)-a*m.c2-b*m.c3,b,a⟩

def lowCoefficients (D E : ℚ) (p : Cubic) (m : Quartic) : Prop :=
  let q := residual p m
  D^2-p.c0^2=m.c0*q.c0 ∧
  -2*p.c0*p.c1=m.c1*q.c0+m.c0*q.c1 ∧
  -(2*p.c0*p.c2+p.c1^2)=m.c2*q.c0+m.c1*q.c1+m.c0*q.c2 ∧
  4*E-2*D-(2*p.c0*p.c3+2*p.c1*p.c2)=m.c3*q.c0+m.c2*q.c1+m.c1*q.c2

instance (D E) (p : Cubic) (m : Quartic) : Decidable (lowCoefficients D E p m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem contact_identity {D E : ℚ} {p : Cubic} {m : Quartic}
    (h : lowCoefficients D E p m) (x : ℚ) :
    sextic D E x-(p.eval x)^2=m.eval x*(residual p m).eval x := by
  obtain ⟨e0,e1,e2,e3⟩ := h
  unfold sextic Cubic.eval Quartic.eval Quadratic.eval
  dsimp only [residual] at *
  linear_combination e0+x*e1+x^2*e2+x^3*e3

def nonzero (q : Quadratic) : Prop := q.c2≠0 ∨ q.c1≠0 ∨ q.c0≠0
instance (q : Quadratic) : Decidable (nonzero q) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def roots (q : Quadratic) : List ℚ :=
  if q.c2=0 then
    if q.c1=0 then [] else [-q.c0/q.c1]
  else
    match sqrt? (q.c1^2-4*q.c2*q.c0) with
    | none => []
    | some r => [(r-q.c1)/(2*q.c2),(-r-q.c1)/(2*q.c2)]

theorem roots_cover {q : Quadratic} {x : ℚ} (hn : nonzero q) (hx : q.eval x=0) :
    x ∈ roots q := by
  by_cases ha : q.c2=0
  · rw [roots,if_pos ha]
    by_cases hb : q.c1=0
    · have hc : q.c0=0 := by simpa [Quadratic.eval,ha,hb] using hx
      simp [nonzero,ha,hb,hc] at hn
    · rw [if_neg hb]
      apply List.mem_singleton.mpr
      apply (eq_div_iff hb).mpr
      unfold Quadratic.eval at hx
      rw [ha] at hx
      linear_combination hx
  · rw [roots,if_neg ha]
    let w := 2*q.c2*x+q.c1
    have d : w^2=q.c1^2-4*q.c2*q.c0 := by
      unfold w Quadratic.eval at *
      linear_combination 4*q.c2*hx
    have den : (2:ℚ)*q.c2≠0 := mul_ne_zero (by decide) ha
    have sol : x=(w-q.c1)/(2*q.c2) := by
      apply (eq_div_iff den).mpr
      unfold w
      ring
    rcases le_total 0 w with pos | neg
    · rw [←d,sqrt_of_square pos]
      exact List.mem_cons.mpr (Or.inl sol)
    · have d' : (-w)^2=q.c1^2-4*q.c2*q.c0 := by rw [neg_sq,d]
      rw [←d',sqrt_of_square (neg_nonneg.mpr neg)]
      apply List.mem_cons.mpr
      exact Or.inr (List.mem_singleton.mpr (by simpa using sol))

theorem all_other_roots {D E a b c d : ℚ} {p : Cubic} {x : ℚ}
    (h : lowCoefficients D E p (factor a b c d))
    (nz : nonzero (residual p (factor a b c d)))
    (ha : x≠a) (hb : x≠b) (hc : x≠c) (hd : x≠d)
    (touch : sextic D E x=(p.eval x)^2) :
    x ∈ roots (residual p (factor a b c d)) := by
  apply roots_cover nz
  have eq := contact_identity h x
  rw [touch,sub_self,factor_eval] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
      (sub_ne_zero.mpr hc)) (sub_ne_zero.mpr hd))

end OMA.WitnessNinthContacts

#print axioms OMA.WitnessNinthContacts.factor_eval
#print axioms OMA.WitnessNinthContacts.contact_identity
#print axioms OMA.WitnessNinthContacts.roots_cover
#print axioms OMA.WitnessNinthContacts.all_other_roots

