import TwistedCubicGeometry
import TwistedCubicGeometryBlocks

/-! Elementary exclusion of the five admissible base-point configurations. -/
namespace OMA.SemiMagicCubes.TwistedCubicBasePointRigidity

open Polynomial TwistedCubicGeometry TwistedCubicGeometryBlocks
abbrev I := Fin 3

private theorem transposed {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t) :
    TwGrid (fun i j => f j i) t where
  rect i k j l := by simpa only [add_comm (f l i ^ 3)] using G.rect j l i k
  pos i j := G.pos j i
  inj i j k l h := (G.inj j i l k h).symm
  span := by
    rintro ⟨p,h⟩
    exact G.span ⟨p,fun i j => h j i⟩

private theorem zero_spreads {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (degree : ∀ i j, (f i j).natDegree ≤ 3) {i k j l : I} (ik : i≠k)
    {z w : ℝ} (zw : z≠w)
    (atZ : (f i j).IsRoot z ∧ (f k j).IsRoot z)
    (atW : (f i l).IsRoot w ∧ (f k l).IsRoot w) (c : I) :
    (f i c).IsRoot z ∧ (f k c).IsRoot z := by
  have ez := (G.row_zero_iff i k j c z).mp (atZ.1.trans atZ.2.symm)
  have ew := (G.row_zero_iff i k l c w).mp (atW.1.trans atW.2.symm)
  have a : (f i c).eval z=0 := by
    by_contra az
    obtain ⟨b,hb⟩ := (transposed G).cube_diff_eq (fun i j => degree j i) atZ.1 atZ.2 az ez
    have bw := congrArg (eval w) hb
    simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,ew,sub_self] at bw
    have b0 := (mul_eq_zero.mp bw.symm).resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr zw.symm))
    rw [b0, C_0, zero_mul] at hb
    exact ik ((G.inj i c k c (by simpa only [eval_sub, eval_zero, sub_eq_zero] using congrArg (eval t) hb)).1)
  exact ⟨a,ez.symm.trans a⟩

/-- Two distinct parameters at which a given row pair has a common root
in any column force the same rectangle to have two base points. -/
theorem unique_row_mark {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (degree : ∀ i j, (f i j).natDegree ≤ 3) {i k j l : I} (ik : i≠k)
    {z w : ℝ}
    (atZ : (f i j).IsRoot z ∧ (f k j).IsRoot z)
    (atW : (f i l).IsRoot w ∧ (f k l).IsRoot w) : z=w := by
  by_contra zw
  have a := zero_spreads G degree ik zw atZ atW 0
  have b := zero_spreads G degree ik zw atZ atW 1
  have c := zero_spreads G degree ik (Ne.symm zw) atW atZ 0
  have d := zero_spreads G degree ik (Ne.symm zw) atW atZ 1
  exact G.base_point_unique degree ik (by decide : (0:I)≠1) zw ⟨a.1,c.1⟩ ⟨b.2,d.2⟩ ⟨b.1,d.1⟩ ⟨a.2,c.2⟩

/-- The column version of the unique marked parameter. -/
theorem unique_col_mark {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (degree : ∀ i j, (f i j).natDegree ≤ 3) {i k j l : I} (ik : i≠k)
    {z w : ℝ}
    (atZ : (f j i).IsRoot z ∧ (f j k).IsRoot z)
    (atW : (f l i).IsRoot w ∧ (f l k).IsRoot w) : z=w :=
  unique_row_mark (transposed G) (fun i j => degree j i) ik atZ atW

/-- Distinct rectangles on a fixed row pair coalesce at one mark. -/
theorem missing_rectangle_at_mark {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (degree : ∀ i j, (f i j).natDegree ≤ 3) {i k j l l' : I}
    (ik : i≠k) {z w : ℝ}
    (atZ : (f i j).IsRoot z ∧ (f k j).IsRoot z ∧ (f i l).IsRoot z ∧ (f k l).IsRoot z)
    (atW : (f i j).IsRoot w ∧ (f k j).IsRoot w ∧ (f i l').IsRoot w ∧ (f k l').IsRoot w) :
    ∃ p : ℝ, (f i l).IsRoot p ∧ (f k l).IsRoot p ∧ (f i l').IsRoot p ∧ (f k l').IsRoot p := by
  have e := unique_row_mark G degree ik ⟨atZ.1,atZ.2.1⟩ ⟨atW.1,atW.2.1⟩
  subst w
  exact ⟨z,atZ.2.2.1,atZ.2.2.2,atW.2.2.1,atW.2.2.2⟩

/-- The projective contact at infinity expressed as a degree bound.
A degree-three outside entry forces its difference to be constant. -/
theorem constant_diff_at_infinity {a b d : ℝ[X]} (da : a.natDegree=3)
    (db : b.natDegree≤3) (dd : d.natDegree≤6) (gap : a^3-b^3=d) :
    ∃ c : ℝ, a-b=C c := by
  have b3 : b.natDegree=3 := by
    by_contra hb
    have e : (b^3).natDegree ≤ 6 := by rw [natDegree_pow]; omega
    have h := natDegree_add_le_of_degree_le dd e
    have eq : d+b^3=a^3 := by linear_combination -gap
    rw [eq,natDegree_pow,da] at h
    omega
  let q := a^2+a*b+b^2
  have coeff6 (u v : ℝ[X]) (du : u.natDegree=3) (dv : v.natDegree=3) :
      (u*v).coeff 6=u.leadingCoeff*v.leadingCoeff := by
    simpa only [du,dv] using coeff_mul_degree_add_degree u v
  have c6 : q.coeff 6=a.leadingCoeff^2+a.leadingCoeff*b.leadingCoeff+b.leadingCoeff^2 := by
    simp only [q,coeff_add,pow_two,coeff6 _ _ da da,coeff6 _ _ da b3,coeff6 _ _ b3 b3]
  have an : a≠0 := by intro h; rw [h,natDegree_zero] at da; omega
  have c6p : 0<q.coeff 6 := by
    rw [c6]
    nlinarith [sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr an),sq_nonneg (a.leadingCoeff+b.leadingCoeff)]
  have qn : q≠0 := by intro h; rw [h,coeff_zero] at c6p; exact (lt_irrefl _ c6p)
  have dq : 6≤q.natDegree := le_natDegree_of_ne_zero c6p.ne'
  have eq : (a-b)*q=d := by unfold q; linear_combination gap
  have h : (a-b).natDegree=0 := by
    by_cases hz : a-b=0
    · simp [hz]
    · have h := natDegree_mul hz qn
      rw [eq] at h
      omega
  exact ⟨_,eq_C_of_natDegree_eq_zero h⟩

/-- Two distinct order-three contacts of a nonzero difference require
degree at least six. For higher degree neither contact is a full pencil. -/
theorem two_contacts_degree {g : ℝ[X]} (gn : g≠0) {z w : ℝ} (zw : z≠w)
    (Z : (X-C z)^3 ∣ g) (W : (X-C w)^3 ∣ g) :
    6≤g.natDegree := by
  have cp : IsCoprime (X-C z) (X-C w) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr zw).isUnit
  have d := ((cp.pow_left (m:=3)).pow_right (n:=3)).mul_dvd Z W
  have e := natDegree_le_of_dvd d gn
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at e
  exact e

/-- Arithmetic core of the permutation pattern after sending its marks
to 0, infinity, and 1. The six constraints are the exterior differences. -/
theorem permutation_pattern {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (z01 : (f 0 1).eval 0=0) (z10 : (f 1 0).eval 0=0)
    (o12 : (f 1 2).eval 1=0) (o21 : (f 2 1).eval 1=0)
    {a b c d e h : ℝ}
    (A : f 2 0-f 2 1=C a*X^3) (B : f 0 2-f 1 2=C b*X^3)
    (C' : f 1 0-f 1 2=C c) (D : f 0 1-f 2 1=C d)
    (E : f 0 1-f 0 2=C e*(X-1)^3) (H : f 1 0-f 2 0=C h*(X-1)^3) :
    False := by
  have an : a≠0 := by
    intro az
    rw [az,C_0,zero_mul,sub_eq_zero] at A
    exact (by decide : (0:I)≠1) ((G.inj 2 0 2 1 (congrArg (eval t) A)).2)
  have laws (x : ℝ) :
      (f 2 0).eval x-(f 2 1).eval x=a*x^3 ∧
      (f 0 2).eval x-(f 1 2).eval x=b*x^3 ∧
      (f 1 0).eval x-(f 1 2).eval x=c ∧
      (f 0 1).eval x-(f 2 1).eval x=d ∧
      (f 0 1).eval x-(f 0 2).eval x=e*(x-1)^3 ∧
      (f 1 0).eval x-(f 2 0).eval x=h*(x-1)^3 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      first
      | simpa using congrArg (eval x) A
      | simpa using congrArg (eval x) B
      | simpa using congrArg (eval x) C'
      | simpa using congrArg (eval x) D
      | simpa using congrArg (eval x) E
      | simpa using congrArg (eval x) H
  obtain ⟨A0,B0,C0,D0,E0,H0⟩ := laws 0
  obtain ⟨A1,B1,C1,D1,E1,H1⟩ := laws 1
  obtain ⟨A2,B2,C2,D2,E2,H2⟩ := laws 2
  norm_num at A0 B0 E0 H0 A1 B1 E1 H1 A2 B2 E2 H2
  have ec : e= -c := by linarith only [B0,C0,E0,z01,z10]
  have hd : h= -d := by linarith only [A0,D0,H0,z01,z10]
  have ca : c=a := by linarith only [A1,C1,H1,o12,o21]
  have db : d=b := by linarith only [B1,D1,E1,o12,o21]
  have ba : b= -a := by linarith only [A2,B2,C2,D2,E2,H2,ec,hd,ca,db]
  let u := (f 2 1).eval 2
  have v20 : (f 2 0).eval 2=u+8*a := by dsimp [u]; linarith only [A2]
  have v01 : (f 0 1).eval 2=u-a := by dsimp [u]; linarith only [D2,db,ba]
  have v02 : (f 0 2).eval 2=u := by linarith only [E2,v01,ec,ca]
  have v12 : (f 1 2).eval 2=u+8*a := by linarith only [B2,ba,v02]
  have v10 : (f 1 0).eval 2=u+9*a := by linarith only [C2,ca,v12]
  have R₀ := congrArg (eval 2) (G.rect 0 1 1 2)
  have R₁ := congrArg (eval 2) (G.rect 1 2 0 1)
  simp only [eval_add,eval_pow] at R₀ R₁
  change (f 1 0).eval 2 ^ 3+u^3=(f 1 1).eval 2 ^ 3+(f 2 0).eval 2 ^ 3 at R₁
  rw [v01,v12,v02] at R₀
  rw [v10,v20] at R₁
  have eq : 6*a*(3*(u+4*a)^2+a^2)=0 := by linear_combination R₀-R₁
  rcases mul_eq_zero.mp eq with l|r
  · exact an (by linarith)
  · exact (ne_of_gt (by positivity : 0 < 3*(u+4*a)^2+a^2)) r

/-- The diagonal permutation of blocks in the affine chart with marks
0, infinity, and 1, with the six exterior cells specified by nonvanishing. -/
theorem no_permutation_marks {f : I → I → ℝ[X]} {t : ℝ} (G : TwGrid f t)
    (degree : ∀ i j, (f i j).natDegree ≤ 3)
    (z : ∀ i j, i≠2 → j≠2 → (f i j).IsRoot 0)
    (inf : ∀ i j, i≠1 → j≠1 → (f i j).natDegree≤2)
    (o : ∀ i j, i≠0 → j≠0 → (f i j).IsRoot 1)
    (z20 : (f 2 0).eval 0≠0) (z02 : (f 0 2).eval 0≠0)
    (inf10 : (f 1 0).natDegree=3) (inf01 : (f 0 1).natDegree=3)
    (o01 : (f 0 1).eval 1≠0) (o10 : (f 1 0).eval 1≠0) : False := by
  have contact {i m j l : I} {x : ℝ}
      (a : (f i j).IsRoot x) (b : (f i l).IsRoot x) (c : (f m j).eval x≠0) :=
    G.cube_diff_eq degree a b c ((G.col_zero_iff i m j l x).mp (a.trans b.symm))
  have contactV {i m j l : I} {x : ℝ}
      (a : (f j i).IsRoot x) (b : (f l i).IsRoot x) (c : (f j m).eval x≠0) :=
    (transposed G).cube_diff_eq (fun i j => degree j i) a b c
      (((transposed G).col_zero_iff i m j l x).mp (a.trans b.symm))
  have small_gap {u v : ℝ[X]} (hu : u.natDegree≤2) (hv : v.natDegree≤2) :
      (u^3-v^3).natDegree≤6 := by
    have hu' : (u^3).natDegree≤6 := by rw [natDegree_pow]; omega
    have hv' : (v^3).natDegree≤6 := by rw [natDegree_pow]; omega
    simpa only [max_self] using natDegree_sub_le_of_le hu' hv'
  obtain ⟨a,A⟩ := contact (z 0 0 (by decide) (by decide)) (z 0 1 (by decide) (by decide)) z20
  obtain ⟨b,B⟩ := contactV (z 0 0 (by decide) (by decide)) (z 1 0 (by decide) (by decide)) z02
  obtain ⟨c,C'⟩ := constant_diff_at_infinity inf10 (degree 1 2)
    (small_gap (inf 0 0 (by decide) (by decide)) (inf 0 2 (by decide) (by decide)))
    (by linear_combination -(G.rect 0 1 0 2))
  obtain ⟨d,D⟩ := constant_diff_at_infinity inf01 (degree 2 1)
    (small_gap (inf 0 0 (by decide) (by decide)) (inf 2 0 (by decide) (by decide)))
    (by linear_combination -(G.rect 0 2 0 1))
  obtain ⟨e,E⟩ := contact (o 1 1 (by decide) (by decide)) (o 1 2 (by decide) (by decide)) o01
  obtain ⟨h,H⟩ := contactV (o 1 1 (by decide) (by decide)) (o 2 1 (by decide) (by decide)) o10
  exact permutation_pattern G
    (z 0 1 (by decide) (by decide)) (z 1 0 (by decide) (by decide))
    (o 1 2 (by decide) (by decide)) (o 2 1 (by decide) (by decide))
    (by simpa using A) (by simpa using B) C' D (by simpa using E) (by simpa using H)

/-- A common pair in different marked blocks, in either direction. -/
def repeatedAxis (m : ℕ) : Bool :=
  pairMasks.any fun p =>
    2 ≤ ((chosen m).filter fun b => sub p b.1).length ∨
    2 ≤ ((chosen m).filter fun b => sub p b.2).length

def permutationBlocks (m : ℕ) : Bool :=
  perms.any fun p => perms.any fun q => [false,true].any fun t => act p q t 1057 == m

set_option maxHeartbeats 1500000 in
theorem blocks_cover :
    admissibleList.all (fun m => repeatedAxis m || permutationBlocks m) = true := by
  decide +kernel

#print axioms unique_row_mark
#print axioms unique_col_mark
#print axioms missing_rectangle_at_mark
#print axioms constant_diff_at_infinity
#print axioms two_contacts_degree
#print axioms permutation_pattern
#print axioms no_permutation_marks
#print axioms blocks_cover

end OMA.SemiMagicCubes.TwistedCubicBasePointRigidity
