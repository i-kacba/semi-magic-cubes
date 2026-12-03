import ThirdRowDenominator

/-! The three affine genus-two quotient charts of the fixed-gap cube row. -/

namespace OMA.SemiMagicCubes.Scale133GenusTwo

open FourRectangles ThreeRationalTranslates

abbrev H : ℚ := 152551
abbrev K : ℚ := 8727992

def On (a b c u y : ℚ) : Prop :=
  y^2 = u^6+(4*c-2*a-2*b)*u^3+(a-b)^2

def ordinate (a b s u : ℚ) := 2*s+a+b-u^3

def start (a b u y : ℚ) := (y+u^3-a-b)/2

def Fiber (a b c s u : ℚ) : Prop := (s+a)*(s+b)=u^3*(s+c)

theorem fiber_iff (a b c s u : ℚ) :
    Fiber a b c s u ↔ s^2+(a+b-u^3)*s+a*b-c*u^3=0 := by
  unfold Fiber; constructor <;> intro e <;> linear_combination e

theorem on_iff_fiber (a b c u y : ℚ) : On a b c u y ↔ Fiber a b c (start a b u y) u := by
  unfold On Fiber start
  constructor <;> intro e
  · linear_combination e/4
  · linear_combination 4*e

@[simp] theorem start_ordinate (a b s u : ℚ) : start a b u (ordinate a b s u)=s := by
  dsimp [start,ordinate]; ring

@[simp] theorem ordinate_start (a b u y : ℚ) : ordinate a b (start a b u y) u=y := by
  dsimp [start,ordinate]; ring

/-- Valid for every ordered choice of the three offsets. -/
theorem quotient_map {a b c s x z w : ℚ} (xp : 0 < x) (zp : 0 < z) (wp : 0 < w)
    (ex : x^3=s+a) (ez : z^3=s+b) (ew : w^3=s+c) :
    0 < x*z/w ∧ On a b c (x*z/w) (ordinate a b s (x*z/w)) := by
  refine ⟨by positivity, (on_iff_fiber ..).mpr ?_⟩
  rw [start_ordinate]
  unfold Fiber
  rw [←ex,←ez,←ew,div_pow,mul_pow,div_mul_cancel₀ _ (pow_ne_zero _ wp.ne')]

/-- At a positive affine quotient point the two numerator cells suffice for lifting.
The omitted root is their product divided by u. -/
theorem lift_iff {a b c u y : ℚ} (hu : 0 < u) (f : On a b c u y) :
    let s := start a b u y
    (∃ x z w : ℚ, 0 < x ∧ 0 < z ∧ 0 < w ∧ x^3=s+a ∧ z^3=s+b ∧ w^3=s+c ∧ x*z/w=u) ↔
      (∃ x : ℚ, 0 < x ∧ x^3=s+a) ∧ (∃ z : ℚ, 0 < z ∧ z^3=s+b) := by
  dsimp only
  constructor
  · rintro ⟨x,z,w,hx,hz,_,ex,ez,_,_⟩
    exact ⟨⟨x,hx,ex⟩,⟨z,hz,ez⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨z,hz,ez⟩⟩
    refine ⟨x,z,x*z/u,hx,hz,by positivity,ex,ez,?_,?_⟩
    · have eq := (on_iff_fiber ..).mp f
      unfold Fiber at eq
      rw [div_pow,mul_pow,ex,ez,eq]
      field_simp [hu.ne']
    · field_simp [hx.ne',hz.ne',hu.ne']

/-- Two quotient conditions with a common numerator cell recover its unique cube root. -/
theorem recover_shared {A B C u v : ℚ} (pa : 0 < A) (pb : 0 < B) (pc : 0 < C)
    (e : A*B=u^3*C) (f : A*C=v^3*B) :
    (A/(u*v))^3 = A := by
  have prod : (u*v)^3=A^2 := by
    apply mul_right_cancel₀ (mul_ne_zero pb.ne' pc.ne')
    rw [mul_pow]
    linear_combination -(v^3*B)*e-(A*B)*f
  rw [div_pow,prod]
  field_simp [pa.ne']

def H₁ (u y : ℚ) := On 0 H K u y
def H₂ (u y : ℚ) := On 0 K H u y
def H₃ (u y : ℚ) := On H K 0 u y

def Mark (a b c s u y : ℚ) := 0 < u ∧ On a b c u y ∧ start a b u y=s

theorem mark_iff (a b c s u y : ℚ) : Mark a b c s u y ↔
    0 < u ∧ Fiber a b c s u ∧ y=ordinate a b s u := by
  constructor
  · rintro ⟨hu,on,eq⟩
    exact ⟨hu,eq ▸ (on_iff_fiber ..).mp on,eq ▸ (ordinate_start a b u y).symm⟩
  · rintro ⟨hu,eq,rfl⟩
    exact ⟨hu,(on_iff_fiber ..).mpr (by simpa using eq),start_ordinate ..⟩

/-- All three marked quotient points over one positive rational base lift
automatically. No independent cube or square test is needed. -/
theorem joint_iff {s : ℚ} (hs : 0 < s) : s ∈ starts H K ↔
    (∃ u y, Mark 0 H K s u y) ∧ (∃ v y, Mark 0 K H s v y) ∧ (∃ w y, Mark H K 0 s w y) := by
  constructor
  · rintro ⟨_,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    have ap : 0 < a := by by_contra! h; nlinarith only [ha,hs,(show Odd 3 by decide).pow_nonpos h]
    have bp : 0 < b := by by_contra! h; nlinarith only [hb,hs,(show Odd 3 by decide).pow_nonpos h]
    have cp : 0 < c := by by_contra! h; nlinarith only [hc,hs,(show Odd 3 by decide).pow_nonpos h]
    have ha' : a^3=s+0 := by simpa using ha
    obtain ⟨p,o⟩ := quotient_map ap bp cp ha' hb hc
    obtain ⟨p',o'⟩ := quotient_map ap cp bp ha' hc hb
    obtain ⟨p'',o''⟩ := quotient_map bp cp ap hb hc ha'
    exact ⟨⟨_,_,p,o,start_ordinate ..⟩,⟨_,_,p',o',start_ordinate ..⟩,⟨_,_,p'',o'',start_ordinate ..⟩⟩
  · rintro ⟨⟨u,y,h₁⟩,⟨v,z,h₂⟩,⟨w,t,h₃⟩⟩
    have e := ((mark_iff ..).mp h₁).2.1
    have f := ((mark_iff ..).mp h₂).2.1
    have g := ((mark_iff ..).mp h₃).2.1
    simp only [Fiber,add_zero] at e f g
    have b : 0 < s+H := by linarith
    have c : 0 < s+K := by linarith
    refine ⟨hs,⟨_,recover_shared hs b c e f⟩,⟨_,recover_shared b hs c (by simpa [mul_comm] using e) g⟩,
      ⟨_,recover_shared c hs b (by simpa [mul_comm] using f) (by simpa [mul_comm] using g)⟩⟩

theorem compatible_iff_quotients {T : ℚ} : ThirdRowDenominator.Compatible T ↔
    0 < T ∧ (∃ u y, Mark 0 H K (133*T) u y) ∧ (∃ v y, Mark 0 K H (133*T) v y) ∧
      (∃ w y, Mark H K 0 (133*T) w y) := by
  have raw := PrimitiveRowFibers.scaled_row (show Nat.Coprime 1147 65624 by decide)
    (T:=T) (s:=(133:ℚ)) (by norm_num)
  norm_num at raw
  have raw' : 133*T ∈ starts H K ↔ ThirdRowDenominator.Compatible T := raw
  constructor
  · intro h
    exact ⟨h.1.1,(joint_iff (s:=133*T) (by have := h.1.1; positivity)).mp (raw'.mpr h)⟩
  · rintro ⟨hp,h⟩
    exact raw'.mp ((joint_iff (s:=133*T) (by positivity)).mpr h)

#print axioms fiber_iff
#print axioms quotient_map
#print axioms lift_iff
#print axioms recover_shared
#print axioms joint_iff
#print axioms compatible_iff_quotients

end OMA.SemiMagicCubes.Scale133GenusTwo
