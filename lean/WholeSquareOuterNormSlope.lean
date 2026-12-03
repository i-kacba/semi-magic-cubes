import WholeSquareCubicSlopeGrid

/-! The two partially reduced cubic slope weights are affine in the
unmarked corner. Their resultants are computed on the other eight entries. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterNormSlope

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareUncreditedGapNorm

theorem outer_norm_residual {R : Type} [CommRing R] (a b c z : R) :
    (b*c-a*z)*quad (b*c) (a*z)-(b^3-a^3)*(c^3-a^3) =
      -(a^3)*(z^3-(b^3+c^3-a^3)) := by
  unfold quad
  ring

theorem outer_norm_iff {R : Type} [CommRing R] [IsDomain R]
    {a b c z : R} (ha : a ≠ 0) :
    (b*c-a*z)*quad (b*c) (a*z)=(b^3-a^3)*(c^3-a^3) ↔ z^3=b^3+c^3-a^3 := by
  rw [← sub_eq_zero, outer_norm_residual, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (pow_ne_zero _ ha)), sub_eq_zero]

/-- These four inputs come from the two complete parallel triples. -/
def leading (g : Grid ℤ) : ℤ :=
  reducedN g 0*reducedN g 1-
    (reducedN g 0-reducedM g 0)*(reducedN g 1-reducedM g 1)

def constant (g : Grid ℤ) : ℤ :=
  -leading g*g 0 2+
    ((reducedN g 0-reducedM g 0)*(reducedN g 1-reducedM g 1)-reducedM g 0*reducedM g 1)*
      (g 1 2-g 0 2)

def slopeWeight (g : Grid ℤ) : ℤ := weight (reducedM g) (reducedN g)

/-- Only the gcd of the last triple remains in front of the weight.
The known gcds of the other two triples have already been cancelled. -/
theorem affine_weight (g : Grid ℤ) :
    stepGcd g 2*slopeWeight g=leading g*g 2 2+constant g := by
  unfold slopeWeight weight constant leading
  have a := scaleM g 2
  have b := scaleN g 2
  unfold rawM at a
  unfold rawN at b
  rw [show g 1 2-g 0 2=stepGcd g 2*reducedM g 2 from a.symm,
    show g 2 2=(stepGcd g 2*reducedN g 2)+g 0 2 by rw [b]; ring]
  ring

/-- Elimination using both linear equations and the corner cube. -/
theorem affine_resultant_dvd {r a b A B z N : ℤ}
    (l : r ∣ a*z+b) (m : r ∣ A*z+B) (hc : z^3=N) :
    r ∣ a*B-A*b ∧ r ∣ a^3*N+b^3 ∧ r ∣ A^3*N+B^3 := by
  have one {u v : ℤ} (h : r ∣ u*z+v) : r ∣ u^3*N+v^3 := by
    rw [←hc, show u^3*z^3+v^3=(u*z+v)*((u*z)^2-u*z*v+v^2) by ring]
    exact dvd_mul_of_dvd_left h _
  refine ⟨?_,one l,one m⟩
  have e := dvd_sub (dvd_mul_of_dvd_right m a) (dvd_mul_of_dvd_right l A)
  rwa [show a*(A*z+B)-A*(a*z+b)=a*B-A*b by ring] at e

/-- A common divisor of the exact reduced weights divides an eight-entry
linear resultant and both linear-cubic resultants. -/
theorem weight_resultants {g : Grid ℤ} (hg : SortedRootGrid g) :
    let tr := SixGaps.transpose g
    let r : ℤ := Int.gcd (slopeWeight g) (slopeWeight tr)
    let N := g 0 2^3+g 2 0^3-g 0 0^3
    r ∣ leading g*constant tr-leading tr*constant g ∧
      r ∣ leading g^3*N+constant g^3 ∧ r ∣ leading tr^3*N+constant tr^3 := by
  dsimp only
  let tr := SixGaps.transpose g
  let r : ℤ := Int.gcd (slopeWeight g) (slopeWeight tr)
  have l : r ∣ leading g*g 2 2+constant g := by
    rw [←affine_weight]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_left (slopeWeight g) (slopeWeight tr)) _
  have m : r ∣ leading tr*g 2 2+constant tr := by
    change r ∣ leading tr*tr 2 2+constant tr
    rw [←affine_weight]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_right (slopeWeight g) (slopeWeight tr)) _
  exact affine_resultant_dvd l m (by linarith only [AxialSearch.rectangle hg 0 2 0 2])

/-- On the unit chart the two resultant equations give exactly the
common linear-and-cube root condition in the residue ring. -/
theorem residue_resultant_iff {R : Type} [CommRing R] (u : Rˣ) (b A B N : R) :
    (∃ z : R, (u : R)*z+b=0 ∧ A*z+B=0 ∧ z^3=N) ↔
      (u : R)*B-A*b=0 ∧ (u : R)^3*N+b^3=0 := by
  let v : R := ↑(u⁻¹)
  have uv : (u : R)*v=1 := Units.mul_inv u
  constructor
  · rintro ⟨z,l,m,h⟩
    refine ⟨?_,?_⟩
    · linear_combination (u : R)*m-A*l
    · have h' := congrArg (fun x : R => x^3) (eq_neg_of_add_eq_zero_left l)
      linear_combination h'-(u : R)^3*h
  · rintro ⟨l,c⟩
    refine ⟨-v*b,?_,?_,?_⟩
    · linear_combination -b*uv
    · linear_combination v*l-B*uv
    · have e : v^3*(u : R)^3=1 := by rw [←mul_pow,mul_comm v,uv,one_pow]
      linear_combination -v^3*c+N*(e)

#print axioms outer_norm_residual
#print axioms outer_norm_iff
#print axioms affine_weight
#print axioms affine_resultant_dvd
#print axioms weight_resultants
#print axioms residue_resultant_iff

end OMA.SemiMagicCubes.WholeSquareOuterNormSlope
