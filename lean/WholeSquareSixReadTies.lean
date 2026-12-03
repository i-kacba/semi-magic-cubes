import WholeSquareCommonTwistProjection
import CubeProgressions

/-! The two transversal ties in the sorted six-read chart. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadTies

open WholeSquareCommonTwistProjection (columns)
open WholeSquareMatchedAxisOrbits (line line_data)
open WholeSquareProjectiveUniform (normalized)
open ResearchClaims (Grid)

def transversal (r : Fin 3 → ℚ) (p : Fin 3 → Fin 3) : ℚ :=
  ∏ i, WholeSquareMatchedAxisOrbits.form (r i) (p i)

theorem tie_products (x y z : ℚ) :
    let r : Fin 3 → ℚ := ![x,y,z]
    transversal r ![1,2,0]=y*(1-z) ∧ transversal r ![2,0,1]=x*(1-y) ∧
    transversal r ![1,0,2]=(1-y)*z ∧ transversal r ![0,2,1]=(1-x)*y := by
  simp [transversal,Fin.prod_univ_three,WholeSquareMatchedAxisOrbits.form]

theorem physical_product {g : Grid ℚ} (hg : g∈normalized) (p : Equiv.Perm (Fin 3)) :
    transversal (line g) p * (∏ i, g i 1)^3 =
    (∏ j, WholeSquareMatchedAxisOrbits.form (WholeSquareTwistCouplingProducts.axis g) j) *
    (∏ i, g i (p i))^3 := by
  classical
  unfold transversal
  simp_rw [WholeSquareMatchedAxisOrbits.form_read hg,div_pow]
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow]
  rw [Equiv.prod_comp p]
  field_simp [Finset.prod_ne_zero_iff.mpr (fun i _ => (hg.1.2.1 i 1).ne')]

theorem signed_tie_iff {x y z : ℚ} (xy : y<x) (yz : z<y) (zp : 0<z) (x1 : x<1) :
    (y*(1-z)=x*(1-y) ↔ columns x y z=![x,y,z]) ∧
    ((1-y)*z=(1-x)*y ↔ columns x y z=![1-z,1-y,1-x]) := by
  have xz := (sub_pos.mpr (yz.trans xy)).ne'
  have y1 := (sub_pos.mpr (xy.trans x1)).ne'
  have yn := (zp.trans yz).ne'
  have mid (v : ℚ) : (x-y)/(x-z)=v ↔ x-y=v*(x-z) := div_eq_iff xz
  constructor
  · constructor
    · intro tie
      have m := (mid y).mpr (by linarith only [tie])
      funext i; fin_cases i <;> dsimp [columns] <;> rw [m]
      · exact (div_eq_iff y1).mpr tie
      · exact mul_div_cancel_left₀ _ yn
    · intro eq
      have m : (x-y)/(x-z)=y := congrFun eq 1
      linarith only [(mid y).mp m]
  · constructor
    · intro tie
      have m := (mid (1-y)).mpr (by linarith only [tie])
      funext i; fin_cases i <;> dsimp [columns] <;> rw [m]
      · exact mul_div_cancel_left₀ _ y1
      · exact (div_eq_iff yn).mpr tie
    · intro eq
      have m : (x-y)/(x-z)=1-y := congrFun eq 1
      linarith only [(mid _).mp m]

/-- An interior torsion candidate T=1/2 is incompatible with a second
distinct read whose two coordinate ratios are cubes. -/
theorem exclude_half {a b t u : ℚ} (ne : t≠u)
    (ra : a^3*t=u) (rb : b^3*(1-t)=1-u) : t≠1/2 := by
  rintro rfl
  have eq : a^3+b^3=2*(1:ℚ)^3 := by linarith only [ra,rb]
  rcases CubeProgressions.rational_cube_progression.mp eq with ⟨eq,_⟩|⟨bad,_⟩
  · rw [eq] at ra; norm_num at ra; exact ne ra
  · norm_num at bad

theorem physical_no_half {g : Grid ℚ} (hg : g∈normalized) (i : Fin 3) :
    line g i≠1/2 := by
  let k := i+1
  have ik : i≠k := by dsimp [k]; omega
  have nz (i j : Fin 3) := (hg.1.2.1 i j).ne'
  apply exclude_half ((WholeSquareMatchedAxisOrbits.line_injective hg).ne ik)
    (a:=g k 2*g i 1/(g i 2*g k 1)) (b:=g k 0*g i 1/(g i 0*g k 1))
  · unfold line; field_simp [nz]
  · rw [(line_data hg i).2.2,(line_data hg k).2.2]; field_simp [nz]

/-- On either signed diagonal, the coefficient map gives exactly the
relations of the six readings, before or after passage to torsion classes. -/
theorem signed_relations {A : Type*} [AddCommGroup A]
    (p : Fin 3 → A) (a b : Fin 3 → ℤ) (e : Equiv.Perm (Fin 3)) (s : ℤ) :
    (∑ i, a i • p i)+(∑ j, b j • (s • p (e j))) =
    ∑ i, (a i+s*b (e.symm i)) • p i := by
  simp only [add_zsmul,Finset.sum_add_distrib,smul_smul]
  apply congrArg ((∑ i, a i • p i) + ·)
  simpa only [e.symm_apply_apply,mul_comm s] using
    (Equiv.sum_comp e (fun i => (s*b (e.symm i)) • p i))

/-- Valuations at x=1, y-x+xy=0, y=1 on the cycle-tie parametrization
z=(y-x+xy)/y. The three independent character columns persist on either tie. -/
theorem tie_characters (a b c : ZMod 3) (xOne : a=0) (zZero : c=0)
    (yOne : b+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨xOne,by simpa [zZero] using yOne,zZero⟩

#print axioms tie_products
#print axioms physical_product
#print axioms signed_tie_iff
#print axioms exclude_half
#print axioms physical_no_half
#print axioms signed_relations
#print axioms tie_characters
end OMA.SemiMagicCubes.WholeSquareSixReadTies
