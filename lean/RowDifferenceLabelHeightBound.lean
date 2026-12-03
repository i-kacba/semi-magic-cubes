import RowDifferenceLabelHeight

/-! Quadratic height estimate on the three lines through the diagonal point. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences

variable {r : Row} (s : r.Differences)

/-- Normalized quadratic after cancelling the diagonal root. The left coefficient
is positive. The right side displays the factor needed for the real estimate. -/
theorem residual {m y g : ℕ} (ag : m*g=r.a) (hg : y*g=s.h) :
    let B := m+s.q*y
    let C := m+s.v*y
    s.E*(C^2+C*m+m^2)=r.K*s.q*s.t*y*(m+B+C) := by
  let B := m+s.q*y
  let C := m+s.v*y
  have gp : 0 < g := Nat.pos_of_mul_pos_left (ag ▸ r.ha)
  have yp : 0 < y := Nat.pos_of_mul_pos_right (hg ▸ s.hp)
  have bg : B*g=r.b := by dsimp [B]; rw [Nat.add_mul,Nat.mul_assoc,ag,hg,s.b_eq]
  have cg : C*g=r.c := by dsimp [C]; rw [Nat.add_mul,Nat.mul_assoc,ag,hg,s.c_eq_a]
  have homogeneous : r.K*B^3+r.H*m^3=r.H*C^3+r.K*m^3 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos gp 3)
    simp only [Nat.add_mul,Nat.mul_assoc,←mul_pow,bg,cg,ag]
    linear_combination r.K*r.hb-r.H*r.hc
  have gap : r.K*s.q*(B^2+B*m+m^2)=r.H*s.v*(C^2+C*m+m^2) := by
    apply Nat.eq_of_mul_eq_mul_right yp
    dsimp [C,B] at homogeneous ⊢
    linear_combination homogeneous
  change s.E*(C^2+C*m+m^2)=r.K*s.q*s.t*y*(m+B+C)
  have e := s.E_eq
  dsimp [v,B,C] at gap e ⊢
  linear_combination ( (m+(s.q+s.t)*y)^2+(m+(s.q+s.t)*y)*m+m^2)*e+gap

/-- Rational-root divisibility in the quadratic for a/h, stated for its reduced denominator. -/
theorem residual_den_dvd {m y g : ℕ} (ag : m*g=r.a) (hg : y*g=s.h)
    (cop : m.Coprime y) : y∣3*s.E := by
  have eq := s.residual ag hg
  have dv : y∣s.E*((m+s.v*y)^2+(m+s.v*y)*m+m^2) := by
    rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have split : s.E*((m+s.v*y)^2+(m+s.v*y)*m+m^2) =
      (3*s.E)*m^2+y*(s.E*s.v*(3*m+s.v*y)) := by ring
  rw [split] at dv
  exact (cop.symm.pow_right 2).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr dv)

/-- The positive quadratic branch bounds E times the largest normalized root. -/
theorem residual_arch {m y g : ℕ} (ag : m*g=r.a) (hg : y*g=s.h) :
    s.E*(m+s.v*y) ≤ 2*r.K*s.q*s.t*y := by
  let B := m+s.q*y
  let C := m+s.v*y
  let S := C^2+C*m+m^2
  have eq : s.E*S=r.K*s.q*s.t*y*(m+B+C) := s.residual ag hg
  have mp : 0 < m := Nat.pos_of_mul_pos_right (ag ▸ r.ha)
  have cp : 0 < C := by dsimp [C]; omega
  have sp : 0 < S := by dsimp [S]; positivity
  have bc : B ≤ C := Nat.add_le_add_left (Nat.mul_le_mul_right y (Nat.le_add_right ..)) m
  have upper : (m+B+C)*C ≤ 2*S := by
    dsimp [S]
    nlinarith only [Nat.mul_le_mul_right C bc,Nat.zero_le (C*m),Nat.zero_le (m^2)]
  apply Nat.le_of_mul_le_mul_right (c:=S) _ sp
  calc
    (s.E*C)*S = (s.E*S)*C := by ring
    _ = r.K*s.q*s.t*y*((m+B+C)*C) := by rw [eq]; ring
    _ ≤ r.K*s.q*s.t*y*(2*S) := Nat.mul_le_mul_left _ upper
    _ = _ := by ring

/-- The common root factor contributes only a cube divisor of both fixed gaps. -/
theorem common_cube (s : r.Differences) : (r.a.gcd s.h)^3∣r.H.gcd r.K := by
  let g := r.a.gcd s.h
  have ga : g∣r.a := Nat.gcd_dvd_left ..
  have gh : g∣s.h := Nat.gcd_dvd_right ..
  have gb : g∣r.b := s.b_eq ▸ dvd_add ga (dvd_mul_of_dvd_right gh _)
  have gc : g∣r.c := s.c_eq_a ▸ dvd_add ga (dvd_mul_of_dvd_right gh _)
  have cop := ((r.cop.coprime_dvd_left ga).pow_left 3).pow_right 3
  apply Nat.dvd_gcd
  · apply cop.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd ga 3)).mpr
    rw [←r.hb]; exact pow_dvd_pow_of_dvd gb 3
  · apply cop.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd ga 3)).mpr
    rw [←r.hc]; exact pow_dvd_pow_of_dvd gc 3

theorem primitive_height : r.w < 6*r.K*s.q*s.t := by
  let g := r.a.gcd s.h
  let m := r.a/g
  let y := s.h/g
  have ga : g∣r.a := Nat.gcd_dvd_left ..
  have gh : g∣s.h := Nat.gcd_dvd_right ..
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ r.ha
  have ag : m*g=r.a := Nat.div_mul_cancel ga
  have hg : y*g=s.h := Nat.div_mul_cancel gh
  have cop : m.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have yd := s.residual_den_dvd ag hg cop
  have yb := Nat.le_of_dvd (mul_pos (by decide : 0 < 3) s.E_pos) yd
  have upper := s.residual_arch ag hg
  have c_bound : m+s.v*y ≤ 6*r.K*s.q*s.t := by
    apply Nat.le_of_mul_le_mul_left (c:=s.E) _ s.E_pos
    exact upper.trans ((Nat.mul_le_mul_left _ yb).trans_eq (by ring))
  have gd : g ∣ r.a.gcd r.b := Nat.dvd_gcd ga (s.b_eq ▸ dvd_add ga (dvd_mul_of_dvd_right gh _))
  have bg : (m+s.q*y)*g=r.b := by rw [Nat.add_mul,Nat.mul_assoc,ag,hg,s.b_eq]
  have proj : ((r.a:ℚ)/r.b).den=r.b/(r.a.gcd r.b) := by
    rw [show (r.a:ℚ)/r.b=mkRat (r.a:ℤ) r.b by simp [Rat.mkRat_eq_div],Rat.den_mkRat,
      if_neg (r.ha.trans r.ab).ne',Int.natAbs_natCast,Nat.gcd_comm]
  have usable := r.projection_compare.1
  rw [proj] at usable
  have bw := Nat.mul_lt_mul_of_pos_right usable (Nat.gcd_pos_of_pos_left r.b r.ha)
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right ..)] at bw
  have gbound := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ r.ha) gd
  have wb : r.w < m+s.q*y := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left r.w gbound).trans_lt (bw.trans_eq bg.symm))
  exact wb.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right y (Nat.le_add_right s.q s.t)) m).trans c_bound)

private theorem step_le (i : Fin 3) : s.step i ≤ 3*gap r i*(r.label i.castSucc).den := by
  have pos : 0 < gap r i := by
    fin_cases i <;> first | exact r.gaps.1 | exact Nat.sub_pos_of_lt r.gaps.2 | exact r.gaps.1.trans r.gaps.2
  rw [s.step_eq_twist,r.label_den]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) (s.twist_dvd i))

/-- Uniform slope bound for all three difference forms, including the middle one. -/
theorem slope_bound (i : Fin 3) : s.v ≤ 9*r.K*(r.label i.castSucc).den := by
  have b := s.step_le i
  have e := s.E_eq
  have hk := Nat.sub_add_cancel r.gaps.2.le
  fin_cases i
  · change s.v ≤ 9*r.K*(r.label 0).den
    change s.q ≤ 3*r.H*(r.label 0).den at b
    apply Nat.le_of_mul_le_mul_left (c:=r.H) _ r.gaps.1
    calc
      _ ≤ r.K*s.q := by omega
      _ ≤ r.K*(3*r.H*(r.label 0).den) := Nat.mul_le_mul_left _ b
      _ ≤ _ := by nlinarith only [Nat.zero_le (r.H*r.K*(r.label 0).den)]
  · change s.v ≤ 9*r.K*(r.label 1).den
    change s.t ≤ 3*(r.K-r.H)*(r.label 1).den at b
    have f : r.label 1=3*(s.E:ℚ)/(s.t:ℚ) := s.label_eq_div 1
    have rat := r.label_le 1
    rw [f,div_le_iff₀ (by exact_mod_cast s.tp)] at rat
    have eb : s.E ≤ 2*r.K*s.t := by exact_mod_cast (show (s.E:ℚ) ≤ 2*r.K*(s.t:ℚ) by linarith)
    have hh : r.K*s.q ≤ 2*r.K*s.t+r.H*s.v := by rw [←e]; omega
    have slope : (r.K-r.H)*s.v ≤ 3*r.K*s.t := by
      dsimp [v] at hh ⊢
      nlinarith only [hh,show (r.K-r.H+r.H)*(s.q+s.t)=r.K*(s.q+s.t) by rw [hk]]
    apply Nat.le_of_mul_le_mul_left (c:=r.K-r.H) _ (Nat.sub_pos_of_lt r.gaps.2)
    exact slope.trans ((Nat.mul_le_mul_left _ b).trans_eq (by ring))
  · change s.v ≤ 9*r.K*(r.label 2).den
    change s.v ≤ 3*r.K*(r.label 2).den at b
    exact b.trans (by nlinarith only [Nat.zero_le (r.K*(r.label 2).den)])

theorem difference_height (r : Row) (i : Fin 3) : r.w < 486*r.K^3*(r.rootDen i.castSucc)^6 := by
  let s := r.differences
  have v := s.slope_bound i
  rw [r.label_den] at v
  have q : s.q ≤ s.v := by dsimp [Differences.v]; omega
  have t : s.t ≤ s.v := by dsimp [Differences.v]; omega
  calc
    _ < _ := s.primitive_height
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left (6*r.K) (q.trans v)) (t.trans v)
    _ = _ := by ring

/-- A linear bound from even one difference would force an absolute height.
This is a conditional implication for an individual row. -/
theorem absolute_of_linear (r : Row) {M : ℕ} {i : Fin 3}
    (linear : r.w ≤ M*(r.rootDen i.castSucc)^3) :
    r.rootDen 3 ≤ 9*r.K*M ∧ r.w < 2187*r.K^4*(9*r.K*M)^9 := by
  let s := r.differences
  let C := 9*r.K*M
  have st : s.step i ≤ s.v := by
    fin_cases i <;> change _ ≤ s.q+s.t <;> first | exact le_rfl | exact Nat.le_add_left .. | exact Nat.le_add_right ..
  have tw := s.step_eq_twist i
  have up : 0 < s.twist i := Nat.gcd_pos_of_pos_left _ (s.step_pos i)
  have low : (r.rootDen i.castSucc)^3 ≤ s.v :=
    (Nat.le_mul_of_pos_left _ up).trans (tw ▸ st)
  have bound (j : Fin 3) : r.w ≤ C*(r.rootDen j.castSucc)^3 := by
    have slope := s.slope_bound j
    rw [r.label_den] at slope
    exact linear.trans ((Nat.mul_le_mul_left M (low.trans slope)).trans_eq (by dsimp [C]; ring))
  have p := Nat.le_of_dvd r.hw r.product_dvd
  rw [Fin.prod_univ_four] at p
  let b := r.rootDen 0*r.rootDen 1*r.rootDen 2
  have u : (b*r.rootDen 3)^3 ≤ (C*b)^3 := by
    calc
      _ ≤ r.w^3 := Nat.pow_le_pow_left p _
      _ = r.w*r.w*r.w := by ring
      _ ≤ (C*(r.rootDen 0)^3)*(C*(r.rootDen 1)^3)*(C*(r.rootDen 2)^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (bound 0) (bound 1)) (bound 2)
      _ = _ := by dsimp [b]; ring
  have bp : 0 < b := mul_pos (mul_pos (r.rootDen_pos 0) (r.rootDen_pos 1)) (r.rootDen_pos 2)
  have gc := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp u
  rw [Nat.mul_comm C b] at gc
  have b3 : r.rootDen 3 ≤ C := Nat.le_of_mul_le_mul_left gc bp
  exact ⟨b3,(r.relative_height 3).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b3 _))⟩

#print axioms absolute_of_linear
#print axioms residual
#print axioms residual_den_dvd
#print axioms residual_arch
#print axioms common_cube
#print axioms primitive_height
#print axioms slope_bound
#print axioms difference_height

end OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences
