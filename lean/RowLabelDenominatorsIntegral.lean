import RowLabelDenominators
import RowThreeSplitFinitenessHeight

/-! Bounded lines and heights from one label, with arbitrary denominator support. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row

open RowThreeSplitLines RowThreeSplitFiniteness Polynomial

theorem gaps (r : Row) : 0<r.H ∧ r.H<r.K := by
  have b := Nat.pow_lt_pow_left r.ab (by decide : 3≠0)
  have c := Nat.pow_lt_pow_left r.bc (by decide : 3≠0)
  rw [r.hb] at b c
  rw [r.hc] at c
  constructor
  · by_contra! h
    have e : r.H=0 := by omega
    simp [e] at b
  · exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left c)

private theorem other_bound (r : Row) (i : Fin 4) : r.other i≤2*(r.K*r.w^3) := by
  let d := r.c-r.a
  let s := r.a+r.b+r.c
  have f0 : r.L 0≤d := by dsimp [L,form,d]; have := r.bc; omega
  have f1 : r.L 1≤d := by dsimp [L,form,d]; have := r.ab; omega
  have f2 : r.L 2=d := rfl
  have ds : d≤ s := by dsimp [d,s]; omega
  have upper : r.other i≤d*d*s := by
    fin_cases i
    · exact Nat.mul_le_mul (Nat.mul_le_mul f1 f2.le) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul f0 f2.le) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul f0 f1) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul f0 f1) (f2.le.trans ds)
  apply upper.trans
  have cd : r.c=r.a+d := by dsimp [d]; have := r.ab.trans r.bc; omega
  have sb : s≤3*r.a+2*d := by dsimp [s]; have := r.bc; omega
  have hd : r.K*r.w^3=d*(3*r.a^2+3*r.a*d+d^2) := by
    have h := r.hc
    rw [cd] at h
    nlinarith only [h]
  rw [hd]
  exact (Nat.mul_le_mul_left (d*d) sb).trans (by nlinarith only [Nat.zero_le (r.a^2*d), Nat.zero_le (r.a*d^2)])

theorem label_le (r : Row) (i : Fin 4) : r.label i ≤ 6*(r.K:ℚ) := by
  rw [r.label_eq,div_le_iff₀ (by exact_mod_cast pow_pos r.hw 3)]
  exact_mod_cast (show 3*r.other i ≤ 6*r.K*r.w^3 by nlinarith only [r.other_bound i])

theorem label_line (r : Row) (i : Fin 4) : r.label i*rowForm i r.a r.b r.c+
    3*r.H*((r.c:ℚ)-r.a)=3*r.K*((r.b:ℚ)-r.a) := by
  have det := row_determinant r.ab.le r.bc.le r.hb r.hc i
  change r.L i*r.other i+r.w^3*(r.c-r.a)*r.H=r.w^3*(r.b-r.a)*r.K at det
  have eq := congrArg (fun x : ℕ => (x:ℚ)) det
  push_cast [Nat.cast_sub r.ab.le,Nat.cast_sub (r.ab.trans r.bc).le] at eq
  have f : (r.L i:ℚ)=rowForm i r.a r.b r.c := by
    fin_cases i <;> simp [L,form,rowForm,Nat.cast_sub r.ab.le,Nat.cast_sub r.bc.le,Nat.cast_sub (r.ab.trans r.bc).le]
  rw [←f,r.label_eq]
  field_simp [show (r.w:ℚ)≠0 by exact_mod_cast r.hw.ne']
  linear_combination eq

/-- Finite_lines' integer conclusion follows from integrality of just this label. -/
theorem integral_line (r : Row) {i : Fin 4} (integral : (r.label i).den=1) :
    ∃ n : ℕ, 0<n ∧ n≤6*r.K ∧ (r.label i)=(n:ℚ) ∧
      n*r.L i+3*r.H*(r.c-r.a)=3*r.K*(r.b-r.a) := by
  have lab : r.label i=((3*r.other i:ℕ):ℚ)/(r.w^3:ℕ) := by simp [label,Rat.mkRat_eq_div]
  have wp := pow_pos r.hw 3
  have dvd := (Rat.den_div_natCast_eq_one_iff _ _ wp.ne').mp (lab ▸ integral)
  obtain ⟨n,e⟩ := dvd
  have pos := mul_pos (by decide : 0<3) (r.other_pos i)
  have np : 0<n := by
    by_contra! h
    have z : n=0 := by omega
    rw [z,mul_zero] at e
    omega
  have nb : n≤6*r.K := by
    apply Nat.le_of_mul_le_mul_left (c:=r.w^3) _ wp
    rw [←e]
    nlinarith only [r.other_bound i]
  refine ⟨n,np,nb,?_,?_⟩
  · rw [lab,e]
    push_cast; field_simp [show (r.w:ℚ)≠0 by exact_mod_cast r.hw.ne']
  · apply Nat.eq_of_mul_eq_mul_left wp
    have d := row_determinant r.ab.le r.bc.le r.hb r.hc i
    change r.L i*r.other i+r.w^3*(r.c-r.a)*r.H=r.w^3*(r.b-r.a)*r.K at d
    linear_combination 3*d-r.L i*e

/-- Projective denominators dominate the common root denominator strictly.
If g=gcd(a,b), then g³ divides the first gap H. -/
theorem projection_compare (r : Row) :
    r.w < ((r.a:ℚ)/r.b).den ∧ (r.a.gcd r.b)^3∣r.H := by
  let g := r.a.gcd r.b
  let m := r.a/g
  let d := r.b/g
  have ga : g∣r.a := Nat.gcd_dvd_left .. 
  have gb : g∣r.b := Nat.gcd_dvd_right ..
  have ma : m*g=r.a := Nat.div_mul_cancel ga
  have db : d*g=r.b := Nat.div_mul_cancel gb
  have md : m<d := Nat.lt_of_mul_lt_mul_right (show m*g<d*g by rw [ma,db]; exact r.ab)
  have m3 := Nat.pow_lt_pow_left md (by decide : 3≠0)
  have mp : 0< m := Nat.div_gcd_pos_of_pos_left _ r.ha
  have eq : (d^3-m^3)*g^3=r.H*r.w^3 := by
    rw [Nat.sub_mul,←mul_pow,←mul_pow,db,ma,r.hb]; omega
  have cop := ((r.cop.coprime_dvd_left ga).pow_left 3).pow_right 3
  have wd : r.w^3∣d^3-m^3 := cop.symm.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left ..)
  have gd : g^3∣r.H := cop.dvd_of_dvd_mul_right (by rw [←eq]; exact dvd_mul_left ..)
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt m3) wd
  have lt : r.w<d := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by have := pow_pos mp 3; omega)
  have de : ((r.a:ℚ)/r.b).den=d := by
    rw [show (r.a:ℚ)/r.b=mkRat (r.a:ℤ) r.b by simp [Rat.mkRat_eq_div],Rat.den_mkRat,
      if_neg (r.ha.trans r.ab).ne',Int.natAbs_natCast,Nat.gcd_comm]
  exact ⟨de ▸ lt,gd⟩

private def polynomial (H K A B G : ℤ) : Cubic ℤ :=
  ⟨(K-H)*G^3+H*A^3,3*H*A^2*B,3*H*A*B^2,H*B^3-K*G^3⟩

private theorem leading_bound (P : Cubic ℤ) : P.toPoly.leadingCoeff.natAbs ≤
    max (max P.d.natAbs P.c.natAbs) (max P.b.natAbs P.a.natAbs) := by
  by_cases a : P.a=0
  · by_cases b : P.b=0
    · by_cases c : P.c=0
      · rw [Cubic.leadingCoeff_of_c_eq_zero a b c]; omega
      · rw [Cubic.leadingCoeff_of_c_ne_zero a b c]; omega
    · rw [Cubic.leadingCoeff_of_b_ne_zero a b]; omega
  · rw [Cubic.leadingCoeff_of_a_ne_zero a]; omega

/-- A rational projective ratio on a row line has denominator dividing the
actual leading coefficient of its integer cubic, including degree drops. -/
private theorem leading_dvd (r : Row) {A B G : ℤ} (gp : 0<G)
    (line : (G:ℚ)*r.c=A*(r.a:ℚ)+B*(r.b:ℚ)) :
    let P := polynomial r.H r.K A B G
    ((r.a:ℚ)/r.b).den ∣ P.toPoly.leadingCoeff.natAbs ∧ 0<P.toPoly.leadingCoeff.natAbs := by
  let P := polynomial r.H r.K A B G
  have hp := r.gaps.1
  have kp := r.gaps.2
  have h : 0<(r.H:ℤ) := by exact_mod_cast hp
  have k : (r.H:ℤ)<r.K := by exact_mod_cast kp
  have nz : P.toPoly≠0 := by
    by_cases aa : A=0
    · apply Cubic.ne_zero_of_a_ne_zero
      simp [P,polynomial,aa,(sub_pos.mpr k).ne',gp.ne']
    by_cases bb : B=0
    · apply Cubic.ne_zero_of_d_ne_zero
      simp [P,polynomial,bb,(hp.trans kp).ne',gp.ne']
    · apply Cubic.ne_zero_of_b_ne_zero
      simp [P,polynomial,hp.ne',aa,bb]
  have hb : (r.b:ℚ)^3=r.a^3+(r.H:ℚ)*r.w^3 := by exact_mod_cast r.hb
  have hc : (r.c:ℚ)^3=r.a^3+(r.K:ℚ)*r.w^3 := by exact_mod_cast r.hc
  have cubic : ((r.K:ℚ)-r.H)*r.a^3-r.K*(r.b:ℚ)^3+r.H*(r.c:ℚ)^3=0 := by
    linear_combination (r.H:ℚ)*hc-(r.K:ℚ)*hb
  have bp : (r.b:ℚ)≠0 := by exact_mod_cast (r.ha.trans r.ab).ne'
  have root : aeval ((r.a:ℚ)/r.b) P.toPoly=0 := by
    have three : aeval ((r.a:ℚ)/r.b) (3:ℤ[X])=(3:ℚ) := map_ofNat _ _
    simp [P,polynomial,Cubic.toPoly,three]
    field_simp [bp]
    linear_combination (G:ℚ)^3*cubic-(r.H:ℚ)*((G:ℚ)^2*r.c^2+G*(r.c:ℚ)*(A*(r.a:ℚ)+B*(r.b:ℚ))+
      (A*(r.a:ℚ)+B*(r.b:ℚ))^2)*line
  have d := den_dvd_of_is_root root
  have da := Int.natAbs_dvd_natAbs.mpr d
  rw [Rat.isFractionRingDen] at da
  exact ⟨da,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)⟩

/-- Height bound for any integer equation of a projective line through the row.
The coefficients are allowed to come from clearing a fractional label. -/
theorem projection_on_line (r : Row) {A B G : ℤ} (gp : 0<G)
    (line : (G:ℚ)*r.c=A*(r.a:ℚ)+B*(r.b:ℚ)) :
    ((r.a:ℚ)/r.b).den ≤ max (max ((r.H:ℤ)*B^3-r.K*G^3).natAbs (3*(r.H:ℤ)*A*B^2).natAbs)
      (max (3*(r.H:ℤ)*A^2*B).natAbs (((r.K:ℤ)-r.H)*G^3+r.H*A^3).natAbs) := by
  obtain ⟨d,pos⟩ := r.leading_dvd gp line
  exact (Nat.le_of_dvd pos d).trans (leading_bound _)

/-- Uniform height for a row admitting one integral label. -/
theorem integral_height (r : Row) {i : Fin 4} (integ : (r.label i).den=1) :
    r.w < 2187*r.K^4 ∧ r.b ≤ r.H*(2187*r.K^4) := by
  obtain ⟨n,np,nb,_,law⟩ := r.integral_line integ
  have lq := cast_line i r.ab.le r.bc.le law
  have line := (rowLine_iff i r.a r.b r.c r.H r.K n).mp lq
  let A := coeffA i (r.H:ℤ) r.K n
  let B := coeffB i (r.K:ℤ) n
  let G := coeffG i (r.H:ℤ) n
  have aa : (A:ℚ)=coeffA i (r.H:ℚ) r.K n := by fin_cases i <;> simp [A,coeffA]
  have bb : (B:ℚ)=coeffB i (r.K:ℚ) n := by fin_cases i <;> simp [B,coeffB]
  have gg : (G:ℚ)=coeffG i (r.H:ℚ) n := by fin_cases i <;> simp [G,coeffG]
  rw [←aa,←bb,←gg] at line
  have gp : 0<G := by have := r.gaps.1; fin_cases i <;> simp [G,coeffG] <;> omega
  have lim : ((r.a:ℚ)/r.b).den ≤ slopeHeight i r.H r.K n := r.projection_on_line gp line
  have unif := lim.trans (slopeHeight_le r.gaps.2 nb i)
  obtain ⟨wd,gd⟩ := r.projection_compare
  refine ⟨wd.trans_le unif,?_⟩
  have g : r.a.gcd r.b ≤ r.H := Nat.le_of_dvd r.gaps.1 ((dvd_pow_self _ (by decide : 3≠0)).trans gd)
  have eq : ((r.a:ℚ)/r.b).den*(r.a.gcd r.b)=r.b := by
    rw [show (r.a:ℚ)/r.b=mkRat (r.a:ℤ) r.b by simp [Rat.mkRat_eq_div],Rat.den_mkRat,
      if_neg (r.ha.trans r.ab).ne',Int.natAbs_natCast,Nat.gcd_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  calc
    _ = _ := eq.symm
    _ ≤ _ := (Nat.mul_le_mul unif g).trans_eq (Nat.mul_comm ..)

/-- The normalized start lies on the same unique positive branch used previously,
now for every integral label regardless of the total split-prime count. -/
theorem integral_onLine (r : Row) {i : Fin 4} (integ : (r.label i).den=1) :
    ∃ n : ℕ, 0<n ∧ n≤6*r.K ∧ onLine r.H r.K n i (((r.a:ℚ)/r.w)^3) := by
  obtain ⟨n,np,nb,_,law⟩ := r.integral_line integ
  refine ⟨n,np,nb,normalize (a:=(r.a:ℚ)) (b:=r.b) (c:=r.c) (w:=r.w)
    (by exact_mod_cast r.ha) (by exact_mod_cast r.ab) (by exact_mod_cast r.bc)
    (by exact_mod_cast r.hb) (by exact_mod_cast r.hc) ?_ (cast_line i r.ab.le r.bc.le law)⟩
  field_simp [show (r.w:ℚ)≠0 by exact_mod_cast r.hw.ne']

#print axioms label_le
#print axioms label_line
#print axioms projection_on_line
#print axioms integral_line
#print axioms projection_compare
#print axioms integral_onLine
#print axioms integral_height

end OMA.SemiMagicCubes.RowLabelDenominators.Row
