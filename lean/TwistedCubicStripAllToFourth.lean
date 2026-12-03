import TwistedCubicStripSymmetry

/-! A direct elimination of the strip pattern in which all three rows
choose the fourth conjugate pair. -/
namespace OMA.SemiMagicCubes.TwistedCubicStripAllToFourth

open TwistedCubicProp3 TwistedCubicStripSymmetry ComplexConjugate

private def shift (a : ℂ) : ℂ := a-conj a

private def residual (a b c d t : ℂ) : ℂ :=
  (t-conj a)*(t-conj b)*(t-conj c)*(t-conj d) -
  (t-a)*(t-b)*(t-c)*(t-d) -
  (shift a*(t-b)*(t-c)*(t-d) + shift b*(t-a)*(t-c)*(t-d) +
    shift c*(t-a)*(t-b)*(t-d) + shift d*(t-a)*(t-b)*(t-c))

private def q₂ (a b c d : ℂ) : ℂ :=
  shift a*shift b+shift a*shift c+shift a*shift d+
    shift b*shift c+shift b*shift d+shift c*shift d

private def q₁ (a b c d : ℂ) : ℂ :=
  -(shift a*shift b*(c+d) + shift a*shift c*(b+d) + shift a*shift d*(b+c) +
    shift b*shift c*(a+d) + shift b*shift d*(a+c) + shift c*shift d*(a+b)) +
    (shift a*shift b*shift c + shift a*shift b*shift d +
      shift a*shift c*shift d + shift b*shift c*shift d)

private theorem quadratic (a b c d t : ℂ) :
    residual a b c d t=q₂ a b c d*t^2+q₁ a b c d*t+residual a b c d 0 := by
  unfold residual q₂ q₁ shift
  ring

private theorem leading_re (a b c d : ℂ) :
    (q₂ a b c d).re = -4*(a.im*b.im+a.im*c.im+a.im*d.im+
      b.im*c.im+b.im*d.im+c.im*d.im) := by
  simp only [q₂,shift,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem linear_im (a b c d : ℂ) :
    (q₁ a b c d).im = 4*(a.im*b.im*c.im+a.im*b.im*d.im+
      a.im*c.im*d.im+b.im*c.im*d.im) := by
  simp only [q₁,shift,Complex.add_im,Complex.neg_im,Complex.mul_im,Complex.mul_re,
    Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem lead_im (a b c d : ℂ) : (q₂ a b c d).im=0 := by
  simp only [q₂,shift,Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,sub_self,zero_mul,mul_zero,zero_add]

private theorem residual_at_first (a b c v : ℂ) :
    residual a b c (conj v) a = -shift a*rowE a b c v := by
  simp [residual,shift,rowE]
  ring

private theorem residual_swap (a b c d t : ℂ) :
    residual a b c d t=residual b a c d t := by unfold residual; ring

private theorem residual_cycle (a b c d t : ℂ) :
    residual a b c d t=residual c a b d t := by unfold residual; ring

private theorem vanish_two {A B C a b : ℂ} (ab : a≠b)
    (ha : A*a^2+B*a+C=0) (hb : A*b^2+B*b+C=0) : A*(a+b)+B=0 := by
  have fab : (a-b)*(A*(a+b)+B)=0 := by linear_combination ha-hb
  exact (mul_eq_zero.mp fab).resolve_left (sub_ne_zero.mpr ab)

private theorem vanish {A B C a b c : ℂ} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ha : A*a^2+B*a+C=0) (hb : A*b^2+B*b+C=0) (hc : A*c^2+B*c+C=0) :
    A=0 ∧ B=0 := by
  have eab := vanish_two ab ha hb
  have eac := vanish_two ac ha hc
  have fbc : A*(b-c)=0 := by linear_combination eab-eac
  have az := (mul_eq_zero.mp fbc).resolve_right (sub_ne_zero.mpr bc)
  exact ⟨az,by simpa [az] using eab⟩

private theorem nonzero_moments (r s t v : ℝ) (rp : 0<r) (sp : 0<s) (tp : 0<t)
    (h₂ : r*s+r*t+s*t-v*(r+s+t)=0)
    (h₃ : r*s*t-v*(r*s+r*t+s*t)=0) : False := by
  have e : (r*s)^2+(r*t)^2+(s*t)^2+r*s*t*(r+s+t)=0 := by
    linear_combination (r*s+r*t+s*t)*h₂-(r+s+t)*h₃
  have pos : 0<(r*s)^2+(r*t)^2+(s*t)^2+r*s*t*(r+s+t) := by positivity
  exact pos.ne' e

/-- All three active indices choosing the fourth pair gives contradictory
second and third elementary symmetric moments of the signed ordinates. -/
theorem no_all_choose_fourth {w : Fin 4 → ℂ} (hA : Adm w) : ¬ Sys w 3 3 3 := by
  rintro ⟨ha,hb,hc⟩
  let a := w 0
  let b := w 1
  let c := w 2
  let v := w 3
  have ha' : rowE a b c v=0 := ha
  have hb' : rowE b a c v=0 := hb
  have hc' : rowE c a b v=0 := hc
  have ra : residual a b c (conj v) a=0 := by rw [residual_at_first,ha',mul_zero]
  have rb : residual a b c (conj v) b=0 := by rw [residual_swap,residual_at_first,hb',mul_zero]
  have rc : residual a b c (conj v) c=0 := by rw [residual_cycle,residual_at_first,hc',mul_zero]
  rw [quadratic] at ra rb rc
  obtain ⟨e₂,e₃⟩ := vanish (hA.2.ne (by decide : (0:Fin 4)≠1))
    (hA.2.ne (by decide : (0:Fin 4)≠2)) (hA.2.ne (by decide : (1:Fin 4)≠2)) ra rb rc
  have lift₂ := leading_re a b c (conj v)
  have lift₃ := linear_im a b c (conj v)
  rw [e₂,Complex.zero_re,Complex.conj_im] at lift₂
  rw [e₃,Complex.zero_im,Complex.conj_im] at lift₃
  exact nonzero_moments a.im b.im c.im v.im (hA.1 0) (hA.1 1) (hA.1 2)
    (by linear_combination lift₂/4) (by linear_combination -lift₃/4)

/-- If two rows choose the same pair, its ordinate is fixed by the
other three. This is the imaginary part of the linear coefficient of
the residual quadratic with its two known roots. -/
theorem two_choose_same {a b c v : ℂ} (ab : a≠b)
    (ha : rowE a b c v=0) (hb : rowE b a c v=0) :
    (a.im^2+a.im*b.im+b.im^2)*(v.im-c.im)=a.im*b.im*(a.im+b.im) := by
  have ra : residual a b c (conj v) a=0 := by rw [residual_at_first,ha,mul_zero]
  have rb : residual a b c (conj v) b=0 := by rw [residual_swap,residual_at_first,hb,mul_zero]
  rw [quadratic] at ra rb
  have eq := congrArg Complex.im (vanish_two ab ra rb)
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.zero_im,
    lead_im, leading_re, linear_im, Complex.conj_im] at eq
  linear_combination eq/4

theorem reduce_strip_five {w : Fin 4 → ℂ} {p : Pattern}
    (ad : Adm w) (vp : valid p) (h : ∀ i, i≠3 → Row w i (p i)) :
    ∃ q : Fin 7, q≠1 ∧ q≠6 ∧ ∃ v : Fin 4 → ℂ,
      Adm v ∧ ∀ i, i≠3 → Row v i (representative q i) := by
  obtain ⟨q,hq,v,va,vh⟩ := reduce_strip_six ad vp h
  refine ⟨q,hq,?_,v,va,vh⟩
  rintro rfl
  exact no_all_choose_fourth va ⟨vh 0 (by decide),vh 1 (by decide),vh 2 (by decide)⟩

#print axioms quadratic
#print axioms no_all_choose_fourth
#print axioms two_choose_same
#print axioms reduce_strip_five

end OMA.SemiMagicCubes.TwistedCubicStripAllToFourth
