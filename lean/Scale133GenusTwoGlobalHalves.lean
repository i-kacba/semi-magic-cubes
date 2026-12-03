import Scale133GenusTwoGlobalCubic

/-! The kernel of the cubic square-class map is exactly twice the elliptic group. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Polynomial Scale133Local WeierstrassCurve.Affine

noncomputable section

/-- Kummer representative of a nonsingular point. -/
def delta : G → L
  | .zero => 1
  | .some x _ _ => ι x-θ

theorem delta_ne (P : G) : delta P≠0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x _ _ => exact x_sub_ne x

theorem delta_neg (P : G) : delta (-P)=delta P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; rfl

theorem ordinate_eq {x y : F} (h : E.Nonsingular x y) : y^2=rhs (k F) x := by
  simpa [E,curve,rhs,sub_eq_add_neg,add_assoc] using (E.equation_iff x y).mp h.1

theorem delta_norm_square (P : G) : ∃ t : F, Algebra.norm F (delta P)=t^2 := by
  cases P with
  | zero => exact ⟨1,by simp [delta]⟩
  | some x y h => exact ⟨y,(norm_theta x).trans (ordinate_eq h).symm⟩

/-- The factorization of the intersection with the chord (including a tangent)
at θ supplies an explicit square in the cubic field. -/
theorem delta_chord (P Q : G) : ∃ v : L, delta P*delta Q*delta (P+Q)=v^2 := by
  cases P with
  | zero => exact ⟨delta Q,by change 1*delta Q*delta (0+Q)=_; rw [zero_add Q,one_mul,pow_two]⟩
  | some x y h =>
    cases Q with
    | zero => exact ⟨ι x-θ,by change (ι x-θ)*1*delta ((.some x y h:G)+0)=_; rw [add_zero (.some x y h:G),mul_one,pow_two]; rfl⟩
    | some z t g =>
      by_cases vert : x=z ∧ y=E.negY z t
      · rw [Point.add_of_Y_eq vert.1 vert.2]
        exact ⟨ι z-θ,by simp [delta,vert.1,pow_two]⟩
      let m := E.slope x z y t
      have poly := E.addPolynomial_slope h.1 g.1 vert
      rw [E.addPolynomial_eq] at poly
      have ev := congrArg (aeval θ : F[X] →ₐ[F] L) poly
      simp only [Cubic.toPoly,map_add,map_sub,map_mul,map_pow,map_neg,aeval_C,aeval_X,
        map_one,map_ofNat] at ev
      rw [Point.add_some vert]
      refine ⟨ι m*(θ-ι x)+ι y,?_⟩
      change (ι x-θ)*(ι z-θ)*(ι (E.addX x z m)-θ)=_
      linear_combination (norm := (simp only [m,E,curve,ι,map_zero,map_ofNat,map_mul,map_pow,map_neg]; ring1)) -ev - theta_equation

/-- Tangency at the constructed half needs only two quadratic identities over F. -/
theorem half_of_tangent {x y m v : F} (h : E.Nonsingular x y)
    (m2 : m^2=3*x+9+2*v) (v2 : v^2=3*x^2+18*x-6*k F+2*m*y) :
    ∃ Q : G, (2:ℕ) • Q=.some x y h := by
  let u := x+v
  let z := m*v-y
  have eq : z^2=rhs (k F) u := by
    dsimp [z,u,rhs]
    have on := ordinate_eq h
    unfold rhs at on
    linear_combination on+v^2*m2+v*v2
  have n : E.Nonsingular u z := (E.equation_iff_nonsingular_of_Δ_ne_zero good_model).mp <|
    (E.equation_iff u z).mpr (by simpa [E,curve,rhs,sub_eq_add_neg,add_assoc] using eq)
  have nz : z≠0 := by intro hz; apply noRoot u; rw [←eq,hz]; norm_num
  have zn : z≠E.negY u z := by
    simp only [E,curve,negY,sub_zero]
    intro e; exact nz (by linear_combination e/2)
  have tan : 3*u^2+18*u-6*k F=2*z*m := by
    dsimp [u,z]; linear_combination -2*v*m2-v2
  have sl : E.slope u u z z=m := by
    rw [slope_of_Y_ne rfl zn,div_eq_iff (sub_ne_zero.mpr zn)]
    simp only [E,curve,negY,zero_mul,sub_zero]
    linear_combination tan
  have xval : E.addX u u m=x := by dsimp [E,curve,addX,u]; linear_combination m2
  have yval : E.addY u u z m=y := by
    unfold addY negAddY
    rw [xval]; dsimp [E,curve,negY,u,z]; ring
  refine ⟨.some u z n,?_⟩
  rw [two_nsmul,Point.add_some (h₁:=n) (h₂:=n) (fun e => zn e.2)]
  apply raw_injective
  simp only [raw,sl,xval,yval]

theorem square_iff_double (P : G) : (∃ r : L, delta P=r^2) ↔ ∃ Q : G, (2:ℕ) • Q=P := by
  constructor
  · rintro ⟨r,sq⟩
    cases P with
    | zero => exact ⟨0,by change (2:ℕ) • (0:G)=0; exact @nsmul_zero G _ 2⟩
    | some x y h =>
      obtain ⟨m,v,hm,hv⟩ := square_tangent (ordinate_eq h) sq.symm
      exact half_of_tangent h hm hv
  · rintro ⟨Q,rfl⟩
    obtain ⟨v,hv⟩ := delta_chord Q Q
    refine ⟨v/delta Q,?_⟩
    rw [two_nsmul,div_pow,eq_div_iff (pow_ne_zero _ (delta_ne Q))]
    linear_combination hv

#print axioms delta_ne
#print axioms delta_neg
#print axioms ordinate_eq
#print axioms delta_norm_square
#print axioms delta_chord
#print axioms half_of_tangent
#print axioms square_iff_double

end
end OMA.SemiMagicCubes.Scale133Global
