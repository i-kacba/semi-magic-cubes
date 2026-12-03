import WholeSquareDirectionSurface
import WholeSquareDiscriminantPair

/-! Gap coordinates for a fixed scalar Vandermonde ratio. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarGeometry
open WholeSquareSpectralOneDirection WholeSquareDirectionSurface
open ResearchClaims WholeSquarePrimitiveFiniteness

def gapCubic {F : Type*} [CommRing F] (a b : F) := a*b*(a+b)
def V (z : Triple) := gapCubic (z 0-z 1) (z 1-z 2)
def zeroTrace (z : Triple) : Triple := fun i => z i-total z/3

theorem centered_sum (z : Triple) : total (zeroTrace z)=0 := by
  dsimp [zeroTrace,total]; ring

theorem affine_V (m h : ℚ) (z : Triple) : V (affine m h z)=h^3*V z := by
  dsimp [V,gapCubic,affine]; ring

theorem centered_V (z : Triple) : V (zeroTrace z)=V z := by
  simp [V,gapCubic,zeroTrace]

theorem physical_ratio {g : Grid ℤ} (hg : g∈candidates) (e : Bool) (R : ℚ)
    (level : V (cubes (roots g (!e)))=R*V (cubes (roots g e))) :
    let A := zeroTrace (cubes (roots g e))
    let B := zeroTrace (cubes (roots g (!e)))
    total A=0 ∧ total B=0 ∧ V B=R*V A ∧
       delta A B=oriented g e := by
  dsimp only
  refine ⟨centered_sum _,centered_sum _,by simpa only [centered_V] using level,?_⟩
  obtain ⟨trace,_,gap⟩ := physical_equations hg e
  unfold delta zeroTrace pair
  rw [trace]
  dsimp [pair] at gap
  unfold total at trace
  linear_combination gap-total (cubes (roots g (!e)))*trace*(2/3:ℚ)

theorem gap_smooth {F : Type*} [Field F] [CharZero F] {a b : F}
    (da : (2*a+b)*b=0) (db : (a+2*b)*a=0) : a=0 ∧ b=0 := by
  rcases mul_eq_zero.mp da with ab|h
  · rcases mul_eq_zero.mp db with ba|j
    · constructor
      · linear_combination (2*ab-ba)/3
      · linear_combination (2*ba-ab)/3
    · subst a
      simpa using ab
  · subst b
    simpa using db

/-- On a mixed plane one entry is z and the other two differ by x.
The hyperplane section is a double cover in the variable z/x. -/
theorem hyperplane_section (z x : ℚ) :
    4*gapCubic (z-((-z+x)/2)) x=x*(9*z^2-x^2) := by
  unfold gapCubic; ring

theorem conic_split {F : Type*} [CommRing F] (z x y : F) :
    y*(9*z^2-y^2)-x*(9*z^2-x^2)=
      (y-x)*(9*z^2-y^2-x*y-x^2) := by ring

theorem quartic_separated {F : Type*} [Field F] {R t : F}
    (r : R≠0) (away : R^2≠1) (h : t^3=R) : t≠R := by
  intro e
  rw [e] at h
  apply away
  exact mul_left_cancel₀ r (show R*R^2=R*1 by linear_combination h)

theorem quadric_section {F : Type*} [Field F] (R u v : F) :
    (u^3-v^3)-R*(1-(u*v)^3)=(1+R*v^3)*u^3-(R+v^3) := by ring

theorem incidence_budget :
    9*10+18=3*36 ∧ 3*9=27 ∧ 3^4*3^4=6561 ∧ 6561*9=3^10 := by decide

/-- Every projective raw score pair in the physical strict ordering
has the four positive ordered cube-value rectangle ratios. -/
theorem ordered_rectangle {a b c x y z : ℝ} (ap : 0<a) (ax : a<x) (ay : a<y)
    (xb : x<b) (xc : x<c) (yb : y<b) (yc : y<c) (bz : b<z) (cz : c<z)
    (prod : a*b*c=x*y*z) :
    let k := b*c/x
    0<y/k ∧ y/k<b/k ∧ y/k<c/k ∧ b/k<z/k ∧ c/k<z/k ∧ z/k<1 := by
  dsimp only
  have xp := ap.trans ax
  have yp := ap.trans ay
  have bp := xp.trans xb
  have cp := xp.trans xc
  have zp := bp.trans bz
  have k : 0<b*c/x := by positivity
  refine ⟨div_pos yp k,(div_lt_div_iff_of_pos_right k).mpr yb,
    (div_lt_div_iff_of_pos_right k).mpr yc,(div_lt_div_iff_of_pos_right k).mpr bz,
    (div_lt_div_iff_of_pos_right k).mpr cz,?_⟩
  rw [div_lt_one k,lt_div_iff₀ xp]
  by_contra! h
  have l := mul_le_mul_of_nonneg_left h yp.le
  have n := mul_pos (sub_pos.mpr ay) (mul_pos bp cp)
  nlinarith only [l,n,prod]

theorem genus_counts :
    (6*(-2:ℤ)+4*3+4=2*3-2) ∧ (9*(-2:ℤ)+8*3+6=2*7-2) := by decide

#print axioms centered_sum
#print axioms affine_V
#print axioms centered_V
#print axioms physical_ratio
#print axioms gap_smooth
#print axioms hyperplane_section
#print axioms conic_split
#print axioms quartic_separated
#print axioms quadric_section
#print axioms incidence_budget
#print axioms ordered_rectangle
#print axioms genus_counts
end OMA.SemiMagicCubes.WholeSquareScalarGeometry
