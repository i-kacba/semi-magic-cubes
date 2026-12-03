import PrimitiveRowCensus
import WholeSquareTwistCouplingBounds

/-! Exact projective height and scalar height-comparison tests for
simultaneously translated triples. -/
namespace OMA.SemiMagicCubes.WholeSquareLineDifference

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareTwistCouplingBounds PrimitiveRowCensus

/-- A primitive line has height cubed equal to the numerator of its base
plus the larger coprime gap coefficient times the denominator. -/
theorem row_height_exact {r : Row} (hr : r.Prim) :
    r.2.2^3 = r.base.num.natAbs + r.shape.2*r.base.den := by
  obtain ⟨hd,hn⟩ := hr.base_den
  rw [hd,hn,Int.natAbs_natCast,mul_comm r.shape.2,hr.K_eq,hr.z_cube]

theorem shape_le_height {r : Row} (hr : r.Prim) : r.shape.2 ≤ r.2.2^3 := by
  have one : 1 ≤ r.base.den := r.base.den_pos
  calc
    _ ≤ r.shape.2*r.base.den := by simpa only [mul_one] using Nat.mul_le_mul_left r.shape.2 one
    _ ≤ _ := by rw [row_height_exact hr]; omega

/-- A relative multiplicative upper bound with exponent strictly below
one third in the gap-shape height yields an absolute row-height cap. -/
theorem subcritical_height {r : Row} (hr : r.Prim) {a b C : ℕ} (crit : 3*b < a)
    (cap : r.2.2^a ≤ C*r.shape.2^b) : r.2.2 ≤ C := by
  have pos : 0 < r.2.2 := hr.1.trans (hr.2.1.trans hr.2.2.1)
  have ex : 3*b+1 ≤ a := by omega
  have lo := pow_le_pow_right₀ (show 1 ≤ r.2.2 by omega) ex
  have up := pow_le_pow_left₀ (Nat.zero_le _) (shape_le_height hr) b
  apply le_of_mul_le_mul_right ?_ (pow_pos pos (3*b))
  calc
    r.2.2*r.2.2^(3*b) = r.2.2^(3*b+1) := by rw [pow_succ]; ac_rfl
    _ ≤ r.2.2^a := lo
    _ ≤ C*r.shape.2^b := cap
    _ ≤ C*(r.2.2^3)^b := Nat.mul_le_mul_left C up
    _ = _ := by rw [pow_mul]

/-- Two projective pair heights, with a common first root, control
the primitive height of the whole line without dependence on the gaps. -/
theorem row_height_le_pair_product {r : Row} (hr : r.Prim) :
    r.2.2 ≤ (r.2.1/Nat.gcd r.1 r.2.1)*(r.2.2/Nat.gcd r.1 r.2.2) := by
  let d := Nat.gcd r.1 r.2.1
  let e := Nat.gcd r.1 r.2.2
  have dx : d ∣ r.1 := Nat.gcd_dvd_left _ _
  have ex : e ∣ r.1 := Nat.gcd_dvd_left _ _
  have dy : d ∣ r.2.1 := Nat.gcd_dvd_right _ _
  have ez : e ∣ r.2.2 := Nat.gcd_dvd_right _ _
  have co : d.Coprime e := by
    change Nat.gcd d e = 1
    apply Nat.dvd_one.mp
    have ed : Nat.gcd d e ∣ r.2.2 := (Nat.gcd_dvd_right d e).trans ez
    exact hr.2.2.2 ▸ Nat.dvd_gcd (Nat.gcd_dvd_left d e) ed
  have de : d*e ≤ r.1 := Nat.le_of_dvd hr.1 (co.mul_dvd_of_dvd_of_dvd dx ex)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hr.1
  have ep : 0 < e := Nat.gcd_pos_of_pos_left _ hr.1
  change r.2.2 ≤ (r.2.1/d)*(r.2.2/e)
  apply le_of_mul_le_mul_right ?_ (mul_pos dp ep)
  calc
    _ ≤ r.2.1*r.2.2 := by
      rw [mul_comm r.2.2]
      exact Nat.mul_le_mul_right r.2.2 (de.trans hr.2.1.le)
    _ = (d*(r.2.1/d))*(e*(r.2.2/e)) := by rw [Nat.mul_div_cancel' dy,Nat.mul_div_cancel' ez]
    _ = _ := by ac_rfl

/-- The arithmetic input in this theorem is precisely fixed-shape shift
finiteness. The bounded primitive line may change in position and axis. -/
theorem finite_of_bounded_primitive_line (shiftsFinite : ShiftFiniteness) {K : ℕ}
    (cap : ∀ g ∈ candidates,
      ∃ (r : Row) (j : Fin 3), r.Prim ∧ r.2.2 ≤ K ∧
        (colKey j (normalize g) = ![1,(r.2.1:ℚ)/r.1,(r.2.2:ℚ)/r.1] ∨
         colKey j (tr (normalize g)) = ![1,(r.2.1:ℚ)/r.1,(r.2.2:ℚ)/r.1])) :
    candidates.Finite := by
  classical
  let R : Set Row := {r | r.Prim ∧ r.2.2 ≤ K}
  let key (r : Row) : Fin 3 → ℚ := ![1,(r.2.1:ℚ)/r.1,(r.2.2:ℚ)/r.1]
  have fr : R.Finite := by
    apply ((Set.finite_Icc 1 K).prod ((Set.finite_Icc 1 K).prod (Set.finite_Icc 1 K))).subset
    rintro r ⟨hp,hk⟩
    exact ⟨⟨hp.1,(hp.2.1.trans hp.2.2.1).le.trans hk⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.1.le.trans hk⟩,hp.1.trans (hp.2.1.trans hp.2.2.1),hk⟩
  let S : Set (Grid ℚ) := ⋃ k ∈ key '' R, ⋃ j : Fin 3, {h ∈ normalized | colKey j h=k}
  have fs : S.Finite :=
    (fr.image key).biUnion fun k _ => Set.finite_iUnion fun j => finite_key_fiber shiftsFinite j k
  apply Set.Finite.of_finite_image _ normalize_inj
  apply (fs.union (fs.image tr)).subset
  rintro h ⟨g,hg,rfl⟩
  obtain ⟨r,j,hr,hk,eq | eq⟩ := cap g hg
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨key r,⟨r,⟨hr,hk⟩,rfl⟩,
      Set.mem_iUnion.mpr ⟨j,normalize_mem hg,eq⟩⟩)
  · refine Or.inr ⟨tr (normalize g), Set.mem_iUnion₂.mpr ⟨key r,⟨r,⟨hr,hk⟩,rfl⟩,
      Set.mem_iUnion.mpr ⟨j,tr_normalized (normalize_mem hg),eq⟩⟩,?_⟩
    rfl

/-- Height-angle inequalities at all three translated origins would give
a joint size bound only below the normalized coefficient one quarter. -/
theorem centered_triangle_budget {A B C p q r theta error : ℝ}
    (sum : p+q+r=(A+B+C)/2)
    (h₁ : p ≤ theta*(A+B)+error) (h₂ : q ≤ theta*(A+C)+error)
    (h₃ : r ≤ theta*(B+C)+error) :
    (1-4*theta)*(A+B+C) ≤ 6*error := by
  nlinarith only [sum,h₁,h₂,h₃]

/-- Three orthogonal marks of equal squared norm give equal side heights.
The centered comparisons then hold with equality at one quarter. -/
theorem right_angle_control (T : ℝ) :
    let A := 2*T
    let B := 2*T
    let C := 2*T
    T+T+T=(A+B+C)/2 ∧
      T=(A+B)/4 ∧ T=(A+C)/4 ∧ T=(B+C)/4 := by
  dsimp only
  constructor <;> norm_num <;> ring

#print axioms row_height_exact
#print axioms shape_le_height
#print axioms subcritical_height
#print axioms row_height_le_pair_product
#print axioms finite_of_bounded_primitive_line
#print axioms centered_triangle_budget
#print axioms right_angle_control
end OMA.SemiMagicCubes.WholeSquareLineDifference
