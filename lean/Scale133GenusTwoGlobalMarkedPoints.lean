import Scale133GenusTwoGlobalQuadrics

/-! The two previously marked sextic points on the first elliptic quotient. -/

namespace OMA.SemiMagicCubes.Scale133Global.Marked

open Scale133Local

noncomputable section

abbrev tau := AdjoinRoot.root defining
def num (i : Bool) : ℕ := if i then 20470 else 660
def den (i : Bool) : ℕ := if i then 1857 else 103
def u (i : Bool) : F := (num i:F)/(den i:F)
def h (i : Bool) : F := if i then 1689756230382193/6403769793 else 196620816673/1092727

theorem marked_values (i : Bool) :
    u i=algebraMap ℚ F (if i then Scale133GenusTwo.otherU 0 else Scale133GenusTwo.knownU 0) ∧
    h i=algebraMap ℚ F (if i then Scale133GenusTwo.otherY 0 else Scale133GenusTwo.knownY 0) := by
  cases i <;> norm_num [u,num,den,h,Scale133GenusTwo.knownU,Scale133GenusTwo.otherU,
    Scale133GenusTwo.knownY,Scale133GenusTwo.otherY]

theorem pole (i : Bool) : u i+tau≠0 := by
  intro e
  have t : tau= -u i := by linear_combination e
  have c := radicand
  change tau^3=(152551:F) at c
  rw [t] at c
  cases i <;> norm_num [u,num,den] at c

def X (i : Bool) := k F*tau*u i/(u i+tau)^2
def Y (i : Bool) := k F*h i/(u i+tau)^3

theorem on_curve (i : Bool) : (Y i)^2=rhs (k F) (X i) := by
  have e : (h i)^2=(u i)^6+(k F+2)*tau^3*(u i)^3+tau^6 := by
    rw [show tau^6=(tau^3)^2 by ring,radicand]
    cases i <;> norm_num [h,u,num,den,k,N,D]
  have q := Scale133GenusTwo.elliptic_image (pole i) e
  change (Y i)^2=(X i)^3+(3*X i-k F)^2 at q
  unfold rhs
  linear_combination q

def point (i : Bool) : G := .some (X i) (Y i)
  ((E.equation_iff_nonsingular_of_Δ_ne_zero good_model).mp <|
    (E.equation_iff ..).mpr (by simpa [E,curve,rhs,sub_eq_add_neg,add_assoc] using on_curve i))

theorem cleared (i : Bool) :
    delta (point i)*(ι (num i+den i*tau))^2 =
    ι (k F)*ι tau*(num i:L)*(den i:L)-θ*(ι (num i+den i*tau))^2 := by
  have dn : (den i:F)≠0 := by cases i <;> norm_num [den]
  have e : X i*(num i+den i*tau)^2=k F*tau*(num i:F)*(den i:F) := by
    have d : (num i:F)+den i*tau=(u i+tau)*den i := by unfold u; field_simp [dn]
    rw [d,mul_pow,X]
    field_simp [pole i]
    unfold u
    field_simp [dn]
  have eq := congrArg ι e
  simp only [map_mul,map_natCast,map_pow] at eq
  change (ι (X i)-θ)*_=_
  linear_combination eq

#print axioms tau
#print axioms num
#print axioms den
#print axioms u
#print axioms h
#print axioms marked_values
#print axioms pole
#print axioms X
#print axioms Y
#print axioms on_curve
#print axioms point
#print axioms cleared

end
end OMA.SemiMagicCubes.Scale133Global.Marked
