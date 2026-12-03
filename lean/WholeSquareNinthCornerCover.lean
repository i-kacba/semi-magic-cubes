import WholeSquareGapUpperEight
import WitnessSearch

/-! Reconstruction, chart changes and the degree-three obstruction for the
ninth corner. The geometric inputs to the valuation are stated separately. -/
namespace OMA.SemiMagicCubes.WholeSquareNinthCornerCover

open ResearchClaims WholeSquareEightGapContent

def corner {R : Type*} [Ring R] (y : Fin 8 → R) : R :=
  y 4^3+y 6^3-y 0^3

def horizontal {R : Type*} [Ring R] (y : Fin 8 → R) : R :=
  y 5^3+y 6^3-y 1^3

def vertical {R : Type*} [Ring R] (y : Fin 8 → R) : R :=
  y 4^3+y 7^3-y 2^3

/-- Each neighboring line gives the same already-forced cube value. -/
theorem corner_both_sides {R : Type*} [CommRing R] {y : Fin 8 → R}
    (h : Compatible y) : horizontal y = corner y ∧ vertical y = corner y := by
  obtain ⟨_,hr,hc⟩ := h
  constructor
  · unfold horizontal corner
    linear_combination hr
  · unfold vertical corner
    linear_combination hc

def blockDet {R : Type*} [Ring R] (y : Fin 8 → R) : R :=
  y 0^3*y 3^3-y 1^3*y 2^3

def borderNumerator {R : Type*} [Ring R] (y : Fin 8 → R) : R :=
  y 4^3*(y 3^3*y 6^3-y 1^3*y 7^3) +
    y 5^3*(y 0^3*y 7^3-y 2^3*y 6^3)

/-- The Schur complement uses both complete boundary vectors. Its exact
division is already automatic before adjoining a ninth root. -/
theorem border_identity {R : Type*} [CommRing R] {y : Fin 8 → R} (h : Compatible y) :
    borderNumerator y = blockDet y * corner y ∧
    blockDet y = -(y 1^3-y 0^3)*(y 2^3-y 0^3) := by
  obtain ⟨h0,h1,h2⟩ := h
  have e3 : y 3^3 = y 1^3+y 2^3-y 0^3 := by linear_combination h0
  have e5 : y 5^3 = y 1^3+y 4^3-y 0^3 := by linear_combination h1
  have e7 : y 7^3 = y 6^3+y 2^3-y 0^3 := by linear_combination h2
  constructor
  · unfold borderNumerator corner blockDet
    rw [e3,e5,e7]
    ring
  · unfold blockDet
    rw [e3]
    ring

theorem border_reconstruct {K : Type*} [Field K] {y : Fin 8 → K} (h : Compatible y)
    (row : y 1^3 ≠ y 0^3) (col : y 2^3 ≠ y 0^3) :
    blockDet y ≠ 0 ∧ borderNumerator y / blockDet y = corner y := by
  have d : blockDet y ≠ 0 := by
    rw [(border_identity h).2]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr row)) (sub_ne_zero.mpr col)
  exact ⟨d,(div_eq_iff d).2 (by rw [(border_identity h).1,mul_comm])⟩

/-- In a normalized projective chart the cube section is divided by
the cube of the chosen nonzero marked root. -/
def normalize {K : Type*} [Field K] (y : Fin 8 → K) (a : K) : Fin 8 → K :=
  fun i => y i / a

theorem chart {K : Type*} [Field K] {y : Fin 8 → K} {a : K} (ha : a ≠ 0)
    (h : Compatible y) :
    Compatible (normalize y a) ∧ corner (normalize y a) = corner y / a^3 ∧
    (∀ z : K, z^3 = corner y ↔ (z/a)^3 = corner (normalize y a)) := by
  have val : corner (normalize y a) = corner y / a^3 := by
    unfold corner normalize
    simp only [div_pow, ← add_div, ← sub_div]
  refine ⟨?_,val,?_⟩
  · obtain ⟨h0,h1,h2⟩ := h
    unfold Compatible normalize
    simp only [div_pow, ← add_div, ← sub_div, h0,h1,h2, and_self]
  · intro z
    rw [val,div_pow]
    constructor
    · intro hz
      rw [hz]
    · intro hz
      exact (div_eq_div_iff (pow_ne_zero 3 ha) (pow_ne_zero 3 ha)).mp hz
        |> (fun e => mul_right_cancel₀ (pow_ne_zero 3 ha) e)

theorem chart_change {K : Type*} [Field K] {y : Fin 8 → K} {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : Compatible y) :
    corner (normalize y b) = (a/b)^3 * corner (normalize y a) := by
  rw [(chart ha h).2.1,(chart hb h).2.1,div_pow]
  field_simp

/-- An arbitrary nonzero rational chart gives the same completion
criterion on an integral representative. -/
theorem integral_lift_in_chart {y : Fin 8 → ℤ} {a : ℚ} (ha : a ≠ 0) :
    (∃ z : ℤ, z^3=corner y) ↔
      ∃ z : ℚ, z^3=corner (normalize (fun i => (y i:ℚ)) a) := by
  have v : corner (normalize (fun i => (y i:ℚ)) a) = (corner (R:=ℤ) y:ℚ)/a^3 := by
    unfold corner normalize
    push_cast
    simp only [div_pow, ← add_div, ← sub_div]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨(z:ℚ)/a,?_⟩
    have e : (z:ℚ)^3 = (corner (R:=ℤ) y:ℚ) := by exact_mod_cast hz
    rw [v,div_pow,e]
  · rintro ⟨z,hz⟩
    have e : (z*a)^3 = (corner (R:=ℤ) y:ℚ) := by
      rw [mul_pow,hz,v]
      field_simp
    obtain ⟨k,hk⟩ := WitnessSearch.int_cube_of_rat_cube e.symm
    exact ⟨k,hk.symm⟩

/-- A simple zero after adjoining all eight marked roots rules out
a cube in their function field. -/
theorem simple_order_not_cube {K : Type*} [Field K]
    (ord : Kˣ →* Multiplicative ℤ) {N : Kˣ}
    (simple : Multiplicative.toAdd (ord N) = 1) :
    ¬ ∃ z : K, z^3 = (N : K) := by
  rintro ⟨z,hz⟩
  have z0 : z ≠ 0 := by
    intro ez
    exact (Units.ne_zero N) (by simpa [ez] using hz.symm)
  have hz' : (Units.mk0 z z0)^3 = N := by
    ext
    simpa using hz
  have val := congrArg (fun u : Kˣ => Multiplicative.toAdd (ord u)) hz'
  rw [simple,map_pow] at val
  change (3:ℤ) * Multiplicative.toAdd (ord (Units.mk0 z z0)) = 1 at val
  omega

/-- A quadratic remainder cannot vanish on all three distinct branches of
the geometric completion unless its coefficients are zero. -/
theorem quadratic_obstruction {K : Type*} [Field K] {u v w a b c : K}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : a+b*u+c*u^2=0) (hv : a+b*v+c*v^2=0) (hw : a+b*w+c*w^2=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ab : b+c*(u+v)=0 := (mul_eq_zero.mp
    (show (u-v)*(b+c*(u+v))=0 by linear_combination hu-hv)).resolve_left (sub_ne_zero.mpr uv)
  have ac : b+c*(u+w)=0 := (mul_eq_zero.mp
    (show (u-w)*(b+c*(u+w))=0 by linear_combination hu-hw)).resolve_left (sub_ne_zero.mpr uw)
  have c0 : c=0 := (mul_eq_zero.mp
    (show c*(v-w)=0 by linear_combination ab-ac)).resolve_right (sub_ne_zero.mpr vw)
  have b0 : b=0 := by simpa [c0] using ab
  exact ⟨by simpa [b0,c0] using hu,b0,c0⟩

/-- Multiplication of the three phase conjugates is the exact cubic norm,
including at both split and nonsplit specializations. -/
theorem cubic_norm {K : Type*} [Field K] {ω z A B C : K} (hω : ω^2+ω+1=0) :
    (A+B*z+C*z^2)*(A+B*(ω*z)+C*(ω*z)^2)*(A+B*(ω^2*z)+C*(ω^2*z)^2) =
      A^3+B^3*z^3+C^3*z^6-3*A*B*C*z^3 := by
  have p3 : ω^3=1 := by linear_combination (ω-1)*hω
  have p4 : ω^4=ω := by rw [pow_succ,p3,one_mul]
  calc
    _ = (A+B*z+C*z^2)*(A+B*ω*z+C*ω^2*z^2)*(A+B*ω^2*z+C*ω^4*z^2) := by ring
    _ = _ := by
      rw [p4]
      linear_combination (A+B*z+C*z^2) *
        ((A*B*z+A*C*z^2)*hω+(B^2*z^2+C^2*z^4)*(p3) +
          (B*C*z^3)*(p4+hω))
 
/-- On the affine cubic chart the derivative in the new coordinate
vanishes precisely over the zero of the cube section. -/
theorem derivative_zero_iff {K : Type*} [Field K] [CharZero K] {N z : K}
    (lift : z^3=N) : 3*z^2=0 ↔ N=0 := by
  have three : (3:K) ≠ 0 := by norm_num
  rw [←lift, mul_eq_zero, or_iff_right three]
  simp

#print axioms corner_both_sides
#print axioms border_identity
#print axioms border_reconstruct
#print axioms chart
#print axioms chart_change
#print axioms integral_lift_in_chart
#print axioms simple_order_not_cube
#print axioms quadratic_obstruction
#print axioms cubic_norm
#print axioms derivative_zero_iff

end OMA.SemiMagicCubes.WholeSquareNinthCornerCover
