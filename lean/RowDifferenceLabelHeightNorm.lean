import RowDifferenceLabelHeight

/-! The fourth exclusive part divides the Eisenstein norm of the two differences. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences

variable {r : Row} (s : r.Differences)

def norm := s.q^2+s.q*s.t+s.t^2

/-- Each twist coefficient is completely determined by its reduced difference and fixed gap. -/
theorem twist_eq_gcd (i : Fin 3) : s.twist i=(s.step i).gcd (3*gap r i) := by
  apply Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..) (s.twist_dvd i))
  let u := (s.step i).gcd (3*gap r i)
  have st : u∣s.step i := Nat.gcd_dvd_left ..
  have gg : u∣3*gap r i := Nat.gcd_dvd_right ..
  apply Nat.dvd_gcd st
  have e := s.E_eq
  have total : 3*s.E+(3*r.H)*s.v=(3*r.K)*s.q := by linear_combination 3*e
  fin_cases i
  · apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left gg s.v)).mpr
    change u∣3*s.E+(3*r.H)*s.v
    rw [total]
    exact dvd_mul_of_dvd_right st _
  · have eq : 3*s.E+(3*r.H)*s.t=(3*(r.K-r.H))*s.q := by
      have hk := Nat.sub_add_cancel r.gaps.2.le
      dsimp [v] at e
      linear_combination 3*e-3*s.q*hk
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right st (3*r.H))).mpr
    change u∣3*s.E+(3*r.H)*s.t
    rw [eq]
    exact dvd_mul_of_dvd_left gg _
  · apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right st (3*r.H))).mpr
    change u∣3*s.E+(3*r.H)*s.v
    rw [total]
    exact dvd_mul_of_dvd_left gg _

/-- Full divisibility at all split primes where the three residues are distinct. -/
theorem fourth_cube_dvd_norm : (r.rootDen 3)^3 ∣ s.norm := by
  let d := (r.rootDen 3)^3
  have bh : r.L 0=s.q*s.h := by change r.b-r.a=_; rw [s.b_eq,Nat.add_sub_cancel_left]
  have cop : (r.rootDen 3).Coprime (r.L 0) := by
    by_contra no
    obtain ⟨p,hp,pd,pl⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have only := ((r.prime_dvd_rootDen_iff hp 3).mp pd).2.2
    exact only.2 0 (by decide) pl
  have qcop : d.Coprime (s.q*s.h) := bh ▸ cop.pow_left 3
  have hcop := qcop.coprime_dvd_right (show s.h ∣ s.q*s.h by exact dvd_mul_left ..)
  have fact : (r.a^2+r.a*r.b+r.b^2)*(s.q*s.h)=r.H*r.w^3 := by
    have eq := r.hb
    rw [s.b_eq] at eq ⊢
    linear_combination eq
  have qd : d∣r.a^2+r.a*r.b+r.b^2 := by
    apply qcop.dvd_of_dvd_mul_right
    rw [fact]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (r.rootDen_dvd 3) 3) _
  let S := r.a+r.b+r.c
  have sd : d∣S := r.root_cube_dvd_form 3
  have eq : s.norm*s.h^2+3*(r.a+r.b)*S=S*S+3*(r.a^2+r.a*r.b+r.b^2) := by
    dsimp [S,norm]
    rw [s.c_eq,s.b_eq]
    ring
  apply (hcop.pow_right 2).dvd_of_dvd_mul_right
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right sd (3*(r.a+r.b)))).mpr
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_left sd _) (dvd_mul_of_dvd_right qd _)

/-- The overlap of the two factors in the local bounds is confined to a fixed resultant. -/
theorem gcd_E_norm_dvd : s.E.gcd s.norm ∣ r.H^2 + r.K*(r.K-r.H) := by
  let u := s.E.gcd s.norm
  let R := r.H^2+r.K*(r.K-r.H)
  have ue : u∣s.E := Nat.gcd_dvd_left ..
  have un : u∣s.norm := Nat.gcd_dvd_right ..
  have qn : s.q.Coprime s.norm := by
    dsimp [norm]
    rw [show s.q^2+s.q*s.t+s.t^2=s.t^2+(s.q+s.t)*s.q by ring,
      Nat.coprime_add_mul_right_right]
    exact s.cop.pow_right 2
  have uq : u.Coprime s.q := qn.symm.coprime_dvd_left un
  apply (uq.pow_right 2).dvd_of_dvd_mul_right
  let X := r.K*s.q
  let Y := r.H*s.v
  have e : s.E+Y=X := s.E_eq
  have hk := Nat.sub_add_cancel r.gaps.2.le
  have identity : R*s.q^2+s.E*(r.H*s.q) = r.H^2*s.norm+s.E*(X+Y) := by
    dsimp [R,X,Y,norm]
    dsimp [X,Y,v] at e
    dsimp [v]
    linear_combination (r.K*s.q+r.H*s.t)*(-e)+r.K*s.q^2*hk
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ue (r.H*s.q))).mpr
  change u∣R*s.q^2+s.E*(r.H*s.q)
  rw [identity]
  exact dvd_add (dvd_mul_of_dvd_right un _) (dvd_mul_of_dvd_left ue _)

/-- A simultaneous restriction on the same coefficients as the diagonal cubic.
The fourth exclusive cube divides this explicit degree-six form. -/
theorem fourth_cube_dvd_sextic :
    (r.rootDen 3)^3 ∣ (s.twist 0)^2*(r.rootDen 0)^6+
      s.twist 0*s.twist 1*(r.rootDen 0)^3*(r.rootDen 1)^3+
      (s.twist 1)^2*(r.rootDen 1)^6 := by
  have eq0 : s.q=s.twist 0*(r.rootDen 0)^3 := s.step_eq_twist 0
  have eq1 : s.t=s.twist 1*(r.rootDen 1)^3 := s.step_eq_twist 1
  have eq : s.norm=(s.twist 0)^2*(r.rootDen 0)^6+
      s.twist 0*s.twist 1*(r.rootDen 0)^3*(r.rootDen 1)^3+
      (s.twist 1)^2*(r.rootDen 1)^6 := by
    unfold norm
    rw [eq0,eq1]
    ring
  exact eq ▸ s.fourth_cube_dvd_norm

#print axioms fourth_cube_dvd_sextic
#print axioms twist_eq_gcd
#print axioms fourth_cube_dvd_norm
#print axioms gcd_E_norm_dvd

end OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences
