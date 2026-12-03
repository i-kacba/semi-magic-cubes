import WholeSquareSexticMarkingObstruction
import WholeSquareSexticWeightedLocal

/-! The norm of one fixed Eisenstein twist is common to both axes. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticPhaseNorm

open ResearchClaims WholeSquareRunge

def even {R : Type} [CommRing R] (g : Grid R) : R :=
  g 0 0*g 1 1*g 2 2+g 0 1*g 1 2*g 2 0+g 0 2*g 1 0*g 2 1

def odd {R : Type} [CommRing R] (g : Grid R) : R :=
  g 0 0*g 1 2*g 2 1+g 0 1*g 1 0*g 2 2+g 0 2*g 1 1*g 2 0

def carrier {R : Type} [CommRing R] (g : Grid R) : R := even g^2+even g*odd g+odd g^2

def twist {R : Type} [CommRing R] (g : Grid R) (ζ : R) : Matrix I I R :=
  fun i j => ζ^((i.val*j.val)%3)*g i j

theorem twist_eval {R : Type} [CommRing R] (g : Grid R) (ζ : R) (h : ζ^3=1) :
    (twist g ζ).det=ζ^2*even g-ζ*odd g := by
  rw [Matrix.det_fin_three]
  unfold twist even odd
  norm_num
  have ζ4 : ζ^4=ζ := by rw [pow_succ,h,one_mul]
  have ζ5 : ζ^5=ζ^2 := by rw [show (5:ℕ)=3+2 by decide,pow_add,h,one_mul]
  ring_nf
  simp only [ζ4,ζ5]
  ring

theorem carrier_conjugate {R : Type} [CommRing R] (g : Grid R) (ζ : R)
    (cube : ζ^3=1) (cyc : ζ^2+ζ+1=0) :
    carrier g=(twist g ζ).det*(twist g (ζ^2)).det := by
  have cube2 : (ζ^2)^3=1 := by rw [←pow_mul,mul_comm 2 3,pow_mul,cube,one_pow]
  rw [twist_eval _ _ cube,twist_eval _ _ cube2]
  have ζ4 : (ζ^2)^2=ζ := by rw [←pow_mul]; change ζ^4=ζ; rw [pow_succ,cube,one_mul]
  rw [ζ4]
  unfold carrier
  linear_combination -(even g^2+odd g^2)*cube+(even g*odd g)*cyc+(ζ*even g*odd g)*cube

private theorem proportional {R : Type} [CommRing R] (M : Matrix I I R) {i j : I}
    (ij : i≠j) (c : R) (h : ∀ k,M i k=c*M j k) : M.det=0 := by
  have hM : M.updateRow i (c • M j)=M := by
    ext a b
    by_cases e : a=i
    · subst a
      simpa [Matrix.updateRow_apply,Pi.smul_apply,smul_eq_mul] using (h b).symm
    · simp [Matrix.updateRow_apply,e]
  have e : (M.updateRow i (M j)).det=0 := by
    apply Matrix.det_zero_of_row_eq ij
    funext k
    simp [Matrix.updateRow_apply,ij.symm]
  rw [←hM,Matrix.det_updateRow_smul,e,mul_zero]

/-- Every pair of distinct rows is accommodated by one of the two
conjugates, with the same fixed twist on the three positions. -/
theorem carrier_zero {R : Type} [CommRing R] (g : Grid R) (ζ c : R)
    (cube : ζ^3=1) (cyc : ζ^2+ζ+1=0) {u v : I} (uv : u≠v)
    (h : ∀ j, g v j=c*ζ^j.val*g u j) : carrier g=0 := by
  rw [carrier_conjugate g ζ cube cyc]
  have h4 : ζ^4=ζ := by rw [pow_succ,cube,one_mul]
  have h5 : ζ^5=ζ^2 := by rw [show (5:ℕ)=3+2 by decide,pow_add,cube,one_mul]
  have h6 : ζ^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,cube,one_pow]
  have h8 : ζ^8=ζ^2 := by rw [show (8:ℕ)=6+2 by decide,pow_add,h6,one_mul]
  have step (i j : I) (a : R) (ij : i≠j)
      (eq : ∀ l, (twist g a) i l=c*(twist g a) j l) :
      (twist g a).det=0 := proportional _ ij c eq
  have forms : (twist g ζ).det=0 ∨ (twist g (ζ^2)).det=0 := by
    fin_cases u <;> fin_cases v <;> try contradiction
    all_goals first
      | left
        apply step _ _ _ uv.symm
        intro j
        fin_cases j <;> simp only [twist,h] <;> norm_num <;>
          ring_nf <;> simp only [cube,h4,h5,h6,h8] <;> ring <;> done
      | right
        apply step _ _ _ uv.symm
        intro j
        fin_cases j <;> simp only [twist,h] <;> norm_num <;>
          ring_nf <;> simp only [cube,h4,h5,h6,h8] <;> ring
  rcases forms with e | e
  · rw [e,zero_mul]
  · rw [e,mul_zero]

theorem carrier_transpose {R : Type} [CommRing R] (g : Grid R) :
    carrier (fun i j => g j i)=carrier g := by
  unfold carrier even odd
  ring

theorem carrier_factors (g x : Grid ℤ) (d e : I → ℤ)
    (h : ∀ i j,g i j=d i*e j*x i j) :
    carrier g=((∏ i,d i)*(∏ j,e j))^2*carrier x := by
  simp only [carrier,even,odd,h,Fin.prod_univ_three]
  ring

theorem carrier_height (g : Grid ℤ) {Z : ℤ} (pos : ∀ i j,0<g i j) (cap : ∀ i j,g i j≤Z) :
    0<carrier g ∧ carrier g≤27*Z^6 := by
  have zp := (pos 0 0).trans_le (cap 0 0)
  have mon (i j k l m n : I) : 0 < g i j*g k l*g m n :=
    mul_pos (mul_pos (pos i j) (pos k l)) (pos m n)
  have ep : 0<even g := add_pos (add_pos (mon 0 0 1 1 2 2) (mon 0 1 1 2 2 0)) (mon 0 2 1 0 2 1)
  have op : 0<odd g := add_pos (add_pos (mon 0 0 1 2 2 1) (mon 0 1 1 0 2 2)) (mon 0 2 1 1 2 0)
  have cube (i j k l m n : I) : g i j*g k l*g m n≤Z^3 := by
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (cap i j) (cap k l) (pos k l).le zp.le)
      (cap m n) (pos m n).le (mul_nonneg zp.le zp.le)
  have ec : even g≤3*Z^3 := by
    unfold even
    linarith only [cube 0 0 1 1 2 2,cube 0 1 1 2 2 0,cube 0 2 1 0 2 1]
  have oc : odd g≤3*Z^3 := by
    unfold odd
    linarith only [cube 0 0 1 2 2 1,cube 0 1 1 0 2 2,cube 0 2 1 1 2 0]
  have a := pow_le_pow_left₀ ep.le ec 2
  have b := pow_le_pow_left₀ op.le oc 2
  have c := mul_le_mul ec oc op.le (by positivity : 0≤3*Z^3)
  unfold carrier
  exact ⟨by positivity,by nlinarith only [a,b,c]⟩

/-- Cubing the averaged bound and using the degree-six norm budget
leaves a condition with integer powers and no phase factor. -/
theorem substitute_carrier {Z A R C K S J : ℤ} (zp : 0<Z) (jp : 0≤J) (cp : 0<C)
    (sp : 0≤S) (crossing : 16*(A*R)^2*Z^32<3^20*K^2*S*J^2)
    (normBudget : J^3*C^2≤27*Z^6) :
    4096*(A*R)^6*C^4*Z^84 < 3^66*K^6*S^3 := by
  have maj := pow_le_pow_left₀ (mul_nonneg (pow_nonneg jp 3) (sq_nonneg C)) normBudget 2
  have h := pow_lt_pow_left₀ crossing (by positivity) (by decide : 3≠0)
  have hh : (4096*(A*R)^6*C^4*Z^84)*Z^12 < (3^66*K^6*S^3)*Z^12 := by
    calc
      _ = (16*(A*R)^2*Z^32)^3*C^4 := by ring
      _ < (3^20*K^2*S*J^2)^3*C^4 := mul_lt_mul_of_pos_right h (pow_pos cp 4)
      _ = (3^60*K^6*S^3)*(J^3*C^2)^2 := by ring
      _ ≤ (3^60*K^6*S^3)*(27*Z^6)^2 := mul_le_mul_of_nonneg_left maj (by positivity)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right hh (pow_nonneg zp.le _)

#print axioms twist_eval
#print axioms carrier_conjugate
#print axioms carrier_zero
#print axioms carrier_factors
#print axioms carrier_height
#print axioms substitute_carrier

end OMA.SemiMagicCubes.WholeSquareSexticPhaseNorm
