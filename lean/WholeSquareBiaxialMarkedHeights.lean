import WholeSquareBiaxialCharacterFiber

/-! Local logarithmic minors of three marks and the height determinant of
two paired triples. The geometric log and height inputs appear in the note. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialMarkedHeights
open scoped BigOperators
abbrev I := Fin 3

section Disk
open WholeSquareSexticLogSeries
variable {p : ℕ} [Fact p.Prime]

/-- Partial inverse on the direction image of the plus disk (zero off the image). -/
noncomputable def parameter (c : ℕ → ℤ_[p]) (v : ℚ_[p]) : ℚ_[p] := by
  classical
  exact if h : ∃ t, ‖t‖≤radius p ∧ direction c t=v then h.choose else 0

theorem parameter_of_logs (c : ℕ → ℤ_[p]) (hc : c 0=1) {s : ℚ_[p]}
    (hs : ‖s‖≤radius p) (sn : s≠0) :
    parameter c (2*integral c 2 s/integral c 1 s)=s := by
  rw [←direction_eq_ratio c hc hs sn]
  have h : ∃ t, ‖t‖≤radius p ∧ direction c t=direction c s := ⟨s,hs,rfl⟩
  rw [parameter,dif_pos h]
  have e := direction_isometry c hc h.choose_spec.1 hs
  rw [h.choose_spec.2,sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at e
  exact e

/-- Recover the inverse common coordinate from the six pairs of actual
split logs whenever the six marked points are on their respective plus disks.
The common roots x are in one scale, and s is the inverse sextic coordinate. -/
theorem common_parameter (cH cV : ℕ → ℤ_[p]) (hc : cH 0=1) (vc : cV 0=1)
    (x : I → I → ℚ_[p]) (r c : I → ℤ) :
    let s := fun i => ∏ j,(x i j)^(-c j)
    let t := fun j => ∏ i,(x i j)^(-r i)
    (∀ i, ‖s i‖≤radius p ∧ s i≠0) → (∀ j, ‖t j‖≤radius p ∧ t j≠0) →
    (∏ i,(parameter cH (2*integral cH 2 (s i)/integral cH 1 (s i)))^(r i)) =
    (∏ j,(parameter cV (2*integral cV 2 (t j)/integral cV 1 (t j)))^(c j)) := by
  intro s t H V
  simp only [parameter_of_logs cH hc (H _).1 (H _).2,parameter_of_logs cV vc (V _).1 (V _).2]
  simp only [s,t,Fin.prod_univ_three,mul_zpow,←zpow_mul,neg_mul]
  simp only [Int.mul_comm (c _) (r _)]
  ac_rfl

end Disk

def cross {F : Type*} [CommRing F] (x y : I → F) (i : I) :=
  x (i+1)*y (i+2)-x (i+2)*y (i+1)

/-- A global integral relation specializes to the cofactor line anywhere
the two logarithmic coordinates have rank two. -/
theorem cofactor_line {F : Type*} [Field F] {u x y : I → F}
    (hne : ∃ i, u i≠0) (hx : ∑ i, u i*x i=0) (hy : ∑ i, u i*y i=0) :
    ∃ c : F, ∀ i, cross x y i=c*u i := by
  obtain ⟨j,hj⟩ := hne
  refine ⟨cross x y j/u j,fun i => ?_⟩
  field_simp [hj]
  simp only [Fin.sum_univ_three] at hx hy
  let w : I → F := ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
  have hw (k : I) : cross x y k=w k := by fin_cases k <;> rfl
  simp only [hw]
  fin_cases i <;> fin_cases j <;> dsimp [w] <;>
    solve | ring | linear_combination y 0*hx-x 0*hy
          | linear_combination y 1*hx-x 1*hy | linear_combination y 2*hx-x 2*hy
          | linear_combination x 0*hy-y 0*hx | linear_combination x 1*hy-y 1*hx
          | linear_combination x 2*hy-y 2*hx

/-- Apply existing additive logarithms after the push of one global divisor. -/
theorem pushed_relation {J G : Type*} [AddCommGroup J] [AddCommGroup G]
    {F : Type*} [Field F] (D : G) (push : I → G →+ J) (la lb : J →+ F)
    {a b : F} (u : I → ℤ) (rel : ∑ i, u i • push i D=0) :
    let logs := WholeSquareSexticDivisorLog.splitLogs a b la lb
    (∑ i, (u i:F)*(logs (push i D)).1=0) ∧ (∑ i, (u i:F)*(logs (push i D)).2=0) := by
  let L := WholeSquareSexticDivisorLog.splitLogs a b la lb
  have e := congrArg L rel
  rw [map_sum,map_zero] at e
  constructor
  · simpa [Fin.sum_univ_three, map_zsmul, L, zsmul_eq_mul] using congrArg Prod.fst e
  · simpa [Fin.sum_univ_three, map_zsmul, L, zsmul_eq_mul] using congrArg Prod.snd e

def cof {F : Type*} [CommRing F] (A : Matrix I I F) (i j : I) :=
  A (i+1) (j+1)*A (i+2) (j+2) - A (i+1) (j+2)*A (i+2) (j+1)

def form {F : Type*} [CommRing F] (A : Matrix I I F) (u : I → F) :=
  ∑ i, ∑ j, u i*A i j*u j

theorem gram_cofactor {F : Type*} [CommRing F] (a b c : F) (x y : I → F) (i j : I) :
    let G : Matrix I I F := fun s t => a*x s*x t + b*(x s*y t+y s*x t)+c*y s*y t
    cof G i j=(a*c-b^2)*cross x y i*cross x y j := by
  dsimp only [cof,cross]
  ring

theorem mixed_det {F : Type*} [CommRing F] (A B : Matrix I I F) :
    (A+B).det=A.det+B.det+∑ i, ∑ j, (cof A i j*B i j + cof B i j*A i j) := by
  simp [Matrix.det_fin_three,Fin.sum_univ_three,cof,Fin.reduceAdd]
  ring

theorem regulator_identity {F : Type*} [CommRing F] (A B : Matrix I I F)
    (u v : I → F) (R S : F) (da : A.det=0) (db : B.det=0)
    (ca : ∀ i j, cof A i j=R*u i*u j) (cb : ∀ i j, cof B i j=S*v i*v j) :
    (A+B).det=R*form B u+S*form A v := by
  rw [mixed_det,da,db]
  simp only [form,Fin.sum_univ_three,ca,cb]
  ring

/-- A nonzero sum of marks divisible by n incurs a quadratic height cost. -/
theorem divisible_height {G : Type*} [AddCommGroup G] (h : G → ℝ)
    (P : I → G) (Q : G) (n : ℕ) {floor : ℝ} (low : floor≤h Q)
    (quadratic : h (n • Q)=(n:ℝ)^2*h Q) (eq : ∑ i,P i=n • Q)
    (triangle : h (∑ i,P i)≤3*∑ i,h (P i)) :
    (n:ℝ)^2*floor≤3*∑ i,h (P i) := by
  calc
    _ ≤ (n:ℝ)^2*h Q := mul_le_mul_of_nonneg_left low (sq_nonneg _)
    _ = h (∑ i,P i) := by rw [eq,quadratic]
    _ ≤ _ := triangle

#print axioms common_parameter
#print axioms parameter_of_logs
#print axioms cofactor_line
#print axioms pushed_relation
#print axioms gram_cofactor
#print axioms mixed_det
#print axioms regulator_identity
#print axioms divisible_height
end OMA.SemiMagicCubes.WholeSquareBiaxialMarkedHeights
