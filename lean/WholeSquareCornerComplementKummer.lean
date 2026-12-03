import WholeSquareCornerComplementProduct
import WholeSquareRectangleTorus
import WholeSquareJointReciprocity
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The two crossed decompositions of the corner parameter and the
formal Laurent-series obstruction to an étale Fermat lift. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerComplementKummer

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize normalize_mem)
open WholeSquareRectangleTorus (quotient complement complement_iff)
open WholeSquareCornerComplementProduct (parameter level mark marked)
open WholeSquareShiftFinitenessBridge (points)
open WholeSquareCanonicalFibres (ratio)

/-- Both pairs have the same corner parameter on the actual primitive grid. -/
theorem grid_splits {g : Grid ℤ} (hg : g ∈ candidates) :
    let n := normalize g
    parameter g = level (quotient n 1 1) (quotient n 2 2) ∧
      parameter g = level (quotient n 1 2) (quotient n 2 1) := by
  dsimp only
  let n := normalize g
  have hn := normalize_mem hg
  have diag (i : Fin 3) : quotient n i i = ratio g i := by
    have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by
      exact_mod_cast (hg.1.2.1 i j).ne'
    change ((g i i:ℚ)/(g 0 0:ℚ))/(((g i 0:ℚ)/(g 0 0:ℚ))*((g 0 i:ℚ)/(g 0 0:ℚ))) =
      (g 0 0:ℚ)*(g i i:ℚ)/((g 0 i:ℚ)*(g i 0:ℚ))
    field_simp [nz]
  have factor (i j : Fin 3) :
      1-(quotient n i j)^3=complement (n i 0)*complement (n 0 j) := by
    apply (complement_iff (hn.1.2.1 i 0).ne' (hn.1.2.1 0 j).ne').mpr
    simpa [hn.2] using hn.1.2.2.2.2 i j
  have first : parameter g = level (quotient n 1 1) (quotient n 2 2) := by
    unfold parameter
    rw [diag, diag]
  refine ⟨first, ?_⟩
  rw [first]
  unfold level
  rw [factor, factor, factor, factor]
  ring

/-- The diagonal and antidiagonal marks lie on the same sextic. -/
theorem grid_common_sextic {g : Grid ℤ} (hg : g ∈ candidates) :
    let n := normalize g
    mark (quotient n 1 1, quotient n 2 2) ∈ points (4*parameter g-2) 1 ∧
      mark (quotient n 1 2, quotient n 2 1) ∈ points (4*parameter g-2) 1 := by
  dsimp only
  obtain ⟨eq, eq'⟩ := grid_splits hg
  have h := (normalize_mem hg).1.2.1
  have nz (i j : Fin 3) : quotient (normalize g) i j≠0 :=
    div_ne_zero (h i j).ne' (mul_ne_zero (h i 0).ne' (h 0 j).ne')
  exact ⟨marked (nz 2 2) eq.symm, marked (nz 2 1) eq'.symm⟩

section Formal

open scoped LaurentSeries
open HahnSeries (single single_mul_single)

variable {K : Type*} [Field K]

private def row (i : Fin 2) : Fin 4 := ⟨i.val, i.isLt.trans (by decide)⟩
private def col (j : Fin 2) : Fin 4 := ⟨j.val+2, by omega⟩

/-- The four coordinates are the two row and the two column complements. -/
def cell {F : Type*} [Mul F] (a : Fin 4 → F) (i j : Fin 2) : F := a (row i)*a (col j)
def product {F : Type*} [Mul F] (a : Fin 4 → F) : F := a 0*a 1*a 2*a 3

theorem product_splits {F : Type*} [CommMonoid F] (a : Fin 4 → F) :
    product a=cell a 0 0*cell a 1 1 ∧ product a=cell a 0 1*cell a 1 0 := by
  change a 0*a 1*a 2*a 3=(a 0*a 2)*(a 1*a 3) ∧
    a 0*a 1*a 2*a 3=(a 0*a 3)*(a 1*a 2)
  constructor <;> ac_rfl

def HasCube {F : Type*} [Pow F ℕ] (u : F) : Prop := ∃ x : F, x^3=u

/-- The eight radicands in the full lift. The inverse roots of the first
four are the physical axes and the last four are the rectangle ratios. -/
def RootConditions {F : Type*} [Field F] (a : Fin 4 → F) : Prop :=
  (∀ i, HasCube (1-a i)) ∧ ∀ i j, HasCube (1-cell a i j)

noncomputable def axisArc (α : Fin 4 → K) (w : Fin 4 → ℕ) (i : Fin 4) : LaurentSeries K :=
  single (w i : ℤ) (α i)

private theorem product_arc (α : Fin 4 → K) (w : Fin 4 → ℕ) :
    product (axisArc α w) = single ((w 0 : ℤ)+w 1+w 2+w 3) (product α) := by
  simp only [product,axisArc,single_mul_single]

private theorem cell_arc (α : Fin 4 → K) (w : Fin 4 → ℕ) (i j : Fin 2) :
    cell (axisArc α w) i j = single ((w (row i)+w (col j) : ℕ) : ℤ) (cell α i j) := by
  simp only [cell,axisArc,single_mul_single,Nat.cast_add]

variable [CharZero K] [IsAlgClosed K]

private theorem unit_cube (f : PowerSeries K) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ∃ t : PowerSeries K, t^3=f := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff f) (n:=3) (by decide)
  have e : PowerSeries.constantCoeff (PowerSeries.C ((PowerSeries.constantCoeff f)⁻¹)*f)=1 := by
    simp [hf]
  obtain ⟨t,_,ht⟩ := WholeSquareJointReciprocity.pointed_formal_root _ e 3 (by decide)
  refine ⟨PowerSeries.C z*t, ?_⟩
  rw [mul_pow,← map_pow,hz,ht,← mul_assoc,← map_mul,mul_inv_cancel₀ hf,map_one,one_mul]

private theorem one_sub_single_cube (n : ℕ) (c : K) (h : n=0 → c≠1) :
    HasCube (1-(single (n : ℤ) c : LaurentSeries K)) := by
  let f : PowerSeries K := 1-PowerSeries.C c*PowerSeries.X^n
  have nonzero : PowerSeries.constantCoeff f≠0 := by
    by_cases hn : n=0
    · subst n
      simpa [f,sub_ne_zero] using (h rfl).symm
    · simp [f,zero_pow hn]
  obtain ⟨t,ht⟩ := unit_cube f nonzero
  refine ⟨(HahnSeries.ofPowerSeries ℤ K) t, ?_⟩
  rw [← map_pow, ht]
  simp [f,HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.C,single_mul_single]

theorem scale_on_arc (α : Fin 4 → K) (w : Fin 4 → ℕ)
    (axes : ∀ i, α i≠1) (cells : ∀ i j, cell α i j≠1) :
    RootConditions (axisArc α w) := by
  constructor
  · intro i
    exact one_sub_single_cube (w i) (α i) (fun _ => axes i)
  · intro i j
    rw [cell_arc]
    exact one_sub_single_cube _ _ (fun _ => cells i j)

omit [CharZero K] [IsAlgClosed K] in
/-- A Laurent cube has integral order divisible by three. -/
theorem cube_single_order {n : ℤ} {c : K} (hc : c≠0)
    (h : HasCube (single n c : LaurentSeries K)) : (3:ℤ) ∣ n := by
  obtain ⟨t,ht⟩ := h
  have tn : t ≠ 0 := by
    rintro rfl
    have hs : (single n c : LaurentSeries K) = 0 := by simpa using ht.symm
    exact HahnSeries.single_ne_zero (a:=n) hc hs
  have e := congrArg (fun x : LaurentSeries K => x.orderTop) ht
  rw [pow_succ,pow_succ,pow_one,HahnSeries.orderTop_mul,HahnSeries.orderTop_mul,
    ← HahnSeries.order_eq_orderTop_of_ne_zero tn,HahnSeries.orderTop_single hc] at e
  have sum : t.order+t.order+t.order=n := WithTop.coe_inj.mp (by simpa only [WithTop.coe_add] using e)
  exact ⟨t.order,by omega⟩

omit [CharZero K] in
private theorem fixed_single_class (c p : K) (hc : c≠0) (n : ℤ) :
    ∃ t : LaurentSeries K, (single 0 c : LaurentSeries K)*t^3=single (3*n) p := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (p/c) (n:=3) (by decide)
  refine ⟨single n z, ?_⟩
  rw [HahnSeries.single_pow, single_mul_single, hz, zero_add,
    show (3:ℕ) • n=3*n by rw [nsmul_eq_mul]; rfl, mul_div_cancel₀ p hc]

omit [CharZero K] in
private theorem scale_cube {u : LaurentSeries K} (h : HasCube u) {c : K} (hc : c≠0) :
    ∃ t : LaurentSeries K, single 0 c*t^3=u := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨w,hw⟩ := fixed_single_class c (1:K) hc 0
  refine ⟨w*x, ?_⟩
  rw [mul_pow,←mul_assoc,hw,hx,mul_zero]
  exact one_mul u

/-- An arc fixing the class of `Q` meets the ramification of the
first Fermat complement after all eight physical roots are present. -/
theorem q_class_arc (c : K) (hc : c≠0) (α : Fin 4 → K) (nonzero : ∀ i, α i≠0)
    (axes : ∀ i, α i≠1) (cells : ∀ i j, cell α i j≠1) :
    let a := axisArc α ![1,2,0,0]
    RootConditions a ∧ (∃ t : LaurentSeries K, single 0 c*t^3=product a) ∧
      ¬HasCube (cell a 0 0) := by
  dsimp only
  refine ⟨scale_on_arc α _ axes cells, ?_, ?_⟩
  · rw [product_arc]
    change ∃ t : LaurentSeries K, single 0 c*t^3=single (3*1) (product α)
    exact fixed_single_class _ _ hc 1
  · rw [cell_arc]
    change ¬HasCube (single 1 (α 0*α 2) : LaurentSeries K)
    exact fun h => (by decide : ¬(3:ℤ) ∣ 1) (cube_single_order (mul_ne_zero (nonzero 0) (nonzero 2)) h)

/-- The class of `1-Q` already leaves ramification along a single axial zero. -/
theorem one_sub_q_class_arc (c : K) (hc : c≠0) (α : Fin 4 → K) (nonzero : ∀ i, α i≠0)
    (axes : ∀ i, α i≠1) (cells : ∀ i j, cell α i j≠1) :
    let a := axisArc α ![1,0,0,0]
    RootConditions a ∧ (∃ t : LaurentSeries K, single 0 c*t^3=1-product a) ∧
      ¬HasCube (cell a 0 0) := by
  dsimp only
  refine ⟨scale_on_arc α _ axes cells, ?_, ?_⟩
  · rw [product_arc]
    apply scale_cube _ hc
    change HasCube (1-(single (1:ℤ) (product α) : LaurentSeries K))
    exact one_sub_single_cube 1 (product α) (by omega)
  · rw [cell_arc]
    change ¬HasCube (single 1 (α 0*α 2) : LaurentSeries K)
    exact fun h => (by decide : ¬(3:ℤ) ∣ 1) (cube_single_order (mul_ne_zero (nonzero 0) (nonzero 2)) h)

end Formal

/-- The weighted pair tests leave only the class of the total product. -/
theorem diagonal_exponents {a b c d : ZMod 3}
    (ab : a+2*b=0) (ac : a+2*c=0) (ad : a+2*d=0) : a=b ∧ a=c ∧ a=d := by
  rw [show (2:ZMod 3) = -1 by decide,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at ab ac ad
  exact ⟨ab,ac,ad⟩

#print axioms grid_splits
#print axioms grid_common_sextic
#print axioms product_splits
#print axioms scale_on_arc
#print axioms cube_single_order
#print axioms q_class_arc
#print axioms one_sub_q_class_arc
#print axioms diagonal_exponents

end OMA.SemiMagicCubes.WholeSquareCornerComplementKummer
