import WholeSquareHeronPacketIncidence

/-! Cayley coordinates, differential column ranks and anomalous dimension budgets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronHabegger

theorem cayley_trace {F : Type*} [CommRing F] (a b c t : F) :
    (a+t)*(b+t)*(c+t)-(a-t)*(b-t)*(c-t) =
      2*t*(a*b+a*c+b*c+t^2) := by
  ring

theorem cayley_radical {F : Type*} [Field F] {x y : F} (nz : y-4 ≠ 0)
    (curve : y^2 = x^3+16) :
    let w := (y+4)/(y-4)
    ((w-1)*x)^3 = 64*w*(w-1) := by
  dsimp only
  have a : (y+4)/(y-4)-1 = 8/(y-4) := by
    rw [div_sub_one nz]
    congr 1
    ring
  rw [a, mul_pow, div_pow]
  field_simp [nz]
  linear_combination -512*curve

/-- Freezing the first row and column leaves a rectangle move. -/
theorem rectangle_move {F : Type*} [Field F] (a b c d t : F) (nz : t ≠ 0) :
    (a*t)*(b/t)=a*b ∧ (c/t)*(d*t)=c*d ∧ (a*t)*(c/t)=a*c ∧ (b/t)*(d*t)=b*d := by
  constructor
  · field_simp [nz]
  · constructor
    · field_simp [nz]
    · constructor <;> field_simp [nz]

theorem rectangle_branch_values {F : Type*} [Field F] {a b c d : F}
    (an : a ≠ 0) (dn : d ≠ 0) (ad : a ≠ d) (bc : b ≠ c)
    (ab : a*b ≠ 1) (ac : a*c ≠ 1) (db : d*b ≠ 1) (dc : d*c ≠ 1) :
    List.Nodup [a⁻¹,b,c,d⁻¹] := by
  have inv_ne {u v : F} (un : u ≠ 0) (uv : u*v ≠ 1) : u⁻¹ ≠ v := by
    rintro rfl
    exact uv (mul_inv_cancel₀ un)
  have di : a⁻¹ ≠ d⁻¹ := by
    intro eq
    apply ad
    simpa using congrArg Inv.inv eq
  simp [List.nodup_cons, inv_ne an ab, inv_ne an ac, di, bc,
    Ne.symm (inv_ne dn db), Ne.symm (inv_ne dn dc)]

/-- Log coordinates of the row and column product-one torus, in row order. -/
def logColumn (i : Fin 9) : Fin 4 → ℤ :=
  ![![1,0,0,0], ![0,1,0,0], ![-1,-1,0,0],
    ![0,0,1,0], ![0,0,0,1], ![0,0,-1,-1],
    ![-1,0,-1,0], ![0,-1,0,-1], ![1,1,1,1]] i

private def det3 (u v w : Fin 4 → ℤ) (i j k : Fin 4) : ℤ :=
  u i*(v j*w k-v k*w j)-u j*(v i*w k-v k*w i)+u k*(v i*w j-v j*w i)

def determinant (i j k l : Fin 9) : ℤ :=
  let a := logColumn i
  let b := logColumn j
  let c := logColumn k
  let d := logColumn l
  a 0*det3 b c d 1 2 3-a 1*det3 b c d 0 2 3+
    a 2*det3 b c d 0 1 3-a 3*det3 b c d 0 1 2

private def isBasis (s : List (Fin 9)) : Bool :=
  match s with
  | [i,j,k,l] => decide (determinant i j k l ≠ 0)
  | _ => false

def bases : List (List (Fin 9)) := ((List.finRange 9).sublistsLen 4).filter isBasis

def rankFloor (q : Fin 10) : ℕ := ![0,1,2,2,3,3,4,4,4,4] q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rank_certificate : ∀ q : Fin 10,
    ∀ s ∈ (List.finRange 9).sublistsLen q.val,
    ∃ b ∈ bases, rankFloor q ≤ (b.filter (fun i => s.contains i)).length := by
  decide +kernel

theorem generic_threshold {s d : ℕ} (q : Fin 10) (hs : 6 ≤ s) (positive : 0 < d)
    (need : s+1 ≤ q.val+d) (fibre : d+rankFloor q ≤ 4) : False := by
  fin_cases q <;> simp [rankFloor] at * <;> omega

theorem frozen_cross_anomalous {s : ℕ} (hs : s ≤ 5) : s+4+1 ≤ 9+1 := by omega

theorem exact_threshold {r s : ℕ} (hs : 6 ≤ s) (subgroup : s+r ≤ 9) :
    r ≤ 3 := by omega

theorem rank_two_dimensions {d h : ℕ} (positive : 0 < d) (span : d < h)
    (need : 7+h+1 ≤ 9+d) (fourfold : d ≤ 4) :
    (d,h)=(1,2) ∨ (d,h)=(2,3) ∨ (d,h)=(3,4) ∨ (d,h)=(4,5) := by
  simp only [Prod.mk.injEq]
  omega

theorem rank_three_dimensions {d h : ℕ} (positive : 0 < d) (span : d < h)
    (need : 6+h+1 ≤ 9+d) (dimension : d ≤ 3)
    (noTwoInThree : d = 2 → h ≠ 3) (noThreeInFour : d = 3 → h ≠ 4) :
    (d = 1 ∧ (h = 2 ∨ h = 3)) ∨ (d,h)=(2,4) ∨ (d,h)=(3,5) := by
  simp only [Prod.mk.injEq]
  omega

theorem packet_open_budget {d h : ℕ} (need : 2+h+1 ≤ 3+d)
    (span : d < h) : False := by omega

theorem relative_point_budget {r : ℕ} (positive : 0 < r) :
    (9 < 5+(9-r)) ↔ r < 5 := by omega

theorem cross_torsion_anomaly {r d h : ℕ} (cyclic : r ≤ 1) (pos : 0 < d)
    (rankBound : h ≤ 4+r) : h < 5+d := by omega

#print axioms cayley_trace
#print axioms cayley_radical
#print axioms rectangle_move
#print axioms rectangle_branch_values
#print axioms rank_certificate
#print axioms generic_threshold
#print axioms frozen_cross_anomalous
#print axioms exact_threshold
#print axioms rank_two_dimensions
#print axioms rank_three_dimensions
#print axioms packet_open_budget
#print axioms relative_point_budget
#print axioms cross_torsion_anomaly

end OMA.SemiMagicCubes.WholeSquareHeronHabegger
