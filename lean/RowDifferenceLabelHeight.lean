import RowLabelDenominatorsHeight

/-! Primitive adjacent differences and the diagonal cubic satisfied by their exclusive parts. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row

open RowThreeSplitFiniteness

/-- Write the successive gaps in the roots as hq and ht, with q,t coprime. -/
structure Differences (r : Row) where
  h : ℕ
  q : ℕ
  t : ℕ
  hp : 0<h
  qp : 0<q
  tp : 0<t
  cop : q.Coprime t
  b_eq : r.b = r.a + q*h
  c_eq : r.c = r.b + t*h

def differences (r : Row) : r.Differences := by
  let x := r.b-r.a
  let y := r.c-r.b
  let h := x.gcd y
  have xp : 0<x := Nat.sub_pos_of_lt r.ab
  have yp : 0<y := Nat.sub_pos_of_lt r.bc
  have xh : x/h*h=x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have yh : y/h*h=y := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  exact ⟨h,x/h,y/h,Nat.gcd_pos_of_pos_left _ xp,Nat.div_gcd_pos_of_pos_left _ xp,
    Nat.div_gcd_pos_of_pos_right _ yp,Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ xp),
    by rw [xh]; dsimp [x]; have := r.ab; omega,
    by rw [yh]; dsimp [y]; have := r.bc; omega⟩

namespace Differences

variable {r : Row} (s : r.Differences)

def v := s.q+s.t
def E := r.K*s.q-r.H*s.v

def step : Fin 3 → ℕ := ![s.q,s.t,s.v]

def gap (r : Row) : Fin 3 → ℕ := ![r.H,r.K-r.H,r.K]

theorem vp : 0<s.v := by dsimp [v]; have := s.qp; omega

theorem step_pos (i : Fin 3) : 0<s.step i := by
  fin_cases i <;> first | exact s.qp | exact s.tp | exact s.vp

theorem c_eq_a : r.c=r.a+s.v*s.h := by
  rw [s.c_eq,s.b_eq]; dsimp [v]; ring

private theorem line (i : Fin 3) :
    r.label i.castSucc*(s.step i:ℚ)+3*r.H*(s.v:ℚ)=3*r.K*(s.q:ℚ) := by
  apply mul_right_cancel₀ (show (s.h:ℚ)≠0 by exact_mod_cast s.hp.ne')
  have b : (r.b:ℚ)=r.a+(s.q:ℚ)*s.h := by exact_mod_cast s.b_eq
  have c : (r.c:ℚ)=r.b+(s.t:ℚ)*s.h := by exact_mod_cast s.c_eq
  have l := r.label_line i.castSucc
  have f : rowForm i.castSucc r.a r.b r.c = (s.step i:ℚ)*s.h := by
    fin_cases i
    · change (r.b:ℚ)-r.a=(s.q:ℚ)*s.h
      rw [b]; ring
    · change (r.c:ℚ)-r.b=(s.t:ℚ)*s.h
      rw [c]; ring
    · change (r.c:ℚ)-r.a=(s.v:ℚ)*s.h
      rw [c,b]; dsimp [v]; push_cast; ring
  rw [f,c,b] at l
  dsimp [v]; push_cast
  linear_combination l

theorem E_eq : s.E+r.H*s.v = r.K*s.q := by
  have eq := s.line 0
  have pos := mul_pos (r.label_pos (0:Fin 3).castSucc)
    (show (0:ℚ)<s.step 0 by exact_mod_cast s.step_pos 0)
  have lt : 3*(r.H:ℚ)*s.v<3*r.K*(s.q:ℚ) := by linarith only [eq,pos]
  have lt' : r.H*s.v<r.K*s.q := by exact_mod_cast (show (r.H:ℚ)*s.v<r.K*(s.q:ℚ) by linarith)
  exact Nat.sub_add_cancel lt'.le

theorem E_pos : 0<s.E := by
  have eq := s.line 0
  have e : (s.E:ℚ)+r.H*(s.v:ℚ)=r.K*(s.q:ℚ) := by exact_mod_cast s.E_eq
  have pos := mul_pos (r.label_pos (0:Fin 3).castSucc)
    (show (0:ℚ)<s.step 0 by exact_mod_cast s.step_pos 0)
  exact_mod_cast (show (0:ℚ)<s.E by linarith)

theorem label_eq_div (i : Fin 3) : r.label i.castSucc=(3*(s.E:ℚ))/(s.step i:ℚ) := by
  apply (eq_div_iff (show (s.step i:ℚ)≠0 by exact_mod_cast (s.step_pos i).ne')).mpr
  have e : (s.E:ℚ)+r.H*(s.v:ℚ)=r.K*(s.q:ℚ) := by exact_mod_cast s.E_eq
  linarith only [s.line i,e]

/-- The factor left after removing the full exclusive cube from a primitive difference. -/
def twist (i : Fin 3) := (s.step i).gcd (3*s.E)

theorem step_eq_twist (i : Fin 3) : s.step i = s.twist i*(r.rootDen i.castSucc)^3 := by
  have den := r.label_den i.castSucc
  rw [s.label_eq_div,show 3*(s.E:ℚ)/(s.step i:ℚ)=mkRat (3*s.E:ℕ) (s.step i) by simp [Rat.mkRat_eq_div],
    Rat.den_mkRat,if_neg (s.step_pos i).ne',Int.natAbs_natCast] at den
  change _ = _ * (r.rootDen i.castSucc)^3
  rw [←den,Nat.mul_comm]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm

theorem twist_dvd (i : Fin 3) : s.twist i ∣ 3*gap r i := by
  let u := s.twist i
  have us : u∣s.step i := Nat.gcd_dvd_left ..
  have ue : u∣3*s.E := Nat.gcd_dvd_right ..
  have e := s.E_eq
  have qv : s.q.Coprime s.v := by simpa [v] using s.cop
  fin_cases i
  · have uv := qv.coprime_dvd_left us
    apply uv.dvd_of_dvd_mul_right
    have d : u∣3*(r.K*s.q) := by exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right us _) _
    rw [←e,Nat.mul_add] at d
    change u∣(3*r.H)*s.v
    simpa [Nat.mul_assoc] using (Nat.dvd_add_iff_right ue).mpr d
  · have uq := s.cop.symm.coprime_dvd_left us
    apply uq.dvd_of_dvd_mul_right
    change u∣(3*(r.K-r.H))*s.q
    have h : (3*(r.K-r.H))*s.q=3*s.E+(3*r.H)*s.t := by
      have hk := Nat.sub_add_cancel r.gaps.2.le
      dsimp [v] at e
      linear_combination 3*s.q*hk-3*e
    rw [h]
    exact dvd_add ue (dvd_mul_of_dvd_right us _)
  · have uq := qv.symm.coprime_dvd_left us
    apply uq.dvd_of_dvd_mul_right
    change u∣(3*r.K)*s.q
    rw [Nat.mul_assoc,←e,Nat.mul_add]
    exact dvd_add ue (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right us _) _)

/-- The three exclusive cubes solve a diagonal cubic with controlled coefficients. -/
theorem diagonal_twist (r : Row) : ∃ u v z : ℕ, 0<u ∧ 0<v ∧ 0<z ∧
    u∣3*r.H ∧ v∣3*(r.K-r.H) ∧ z∣3*r.K ∧
    u*(r.rootDen 0)^3+v*(r.rootDen 1)^3=z*(r.rootDen 2)^3 := by
  let s := r.differences
  refine ⟨s.twist 0,s.twist 1,s.twist 2,?_,?_,?_,s.twist_dvd 0,s.twist_dvd 1,s.twist_dvd 2,?_⟩
  · exact Nat.gcd_pos_of_pos_left _ (s.step_pos 0)
  · exact Nat.gcd_pos_of_pos_left _ (s.step_pos 1)
  · exact Nat.gcd_pos_of_pos_left _ (s.step_pos 2)
  · exact (congrArg₂ (·+·) (s.step_eq_twist 0) (s.step_eq_twist 1)).symm.trans (s.step_eq_twist 2)

#print axioms label_eq_div
#print axioms step_eq_twist
#print axioms twist_dvd
#print axioms diagonal_twist

end Differences
end OMA.SemiMagicCubes.RowLabelDenominators.Row
