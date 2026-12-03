import WholeSquareHesseCuspHeight
import WholeSquareCyclicTest

/-! The quantitative split-gap bound on the actual six normalized transversals. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCusp

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalFibres WholeSquareCyclicGrowth
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCyclicContent (product_balance)

def score (f : Grid ℤ → ℤ) (g : Grid ℤ) := f g / (content g : ℤ)^2
def smallerCycle (g : Grid ℤ) := min (score b g) (score c g)
def largerCycle (g : Grid ℤ) := max (score b g) (score c g)
def splitGap (g : Grid ℤ) := score a g*smallerCycle g-score x g*score y g

theorem scale_scores {g : Grid ℤ} (hg : g ∈ candidates) :
    let G := (content g : ℤ)^2
    a g=G*score a g ∧ b g=G*score b g ∧ c g=G*score c g ∧
    x g=G*score x g ∧ y g=G*score y g ∧ z g=G*score z g := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  have scale (σ : Equiv.Perm (Fin 3)) :
      transProd g σ=(content g : ℤ)^2*(transProd g σ/(content g : ℤ)^2) := by
    obtain ⟨n,_,eq,_⟩ := transversal_coordinates hg.1 hg.2 gp bd σ
    rw [eq,Int.mul_ediv_cancel_left _ (sq_pos_of_pos gp).ne']
  let p : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let q : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [score,a,transProd] using scale 1
  · simpa [score,b,cycle,p,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using scale p
  · simpa [score,c,cycle,trGrid,q,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      mul_comm,mul_left_comm,mul_assoc] using scale q
  · simpa [score,x,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 0 1)
  · simpa [score,y,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 1 2)
  · simpa [score,z,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 0 2)

theorem grid_scores {g : Grid ℤ} (hg : g ∈ candidates) :
    Scores (score a g) (smallerCycle g) (largerCycle g)
      (min (score x g) (score y g)) (max (score x g) (score y g)) (score z g) := by
  let G := (content g : ℤ)^2
  have gp : 0<(content g : ℤ)^2 := sq_pos_of_pos (computed_budget hg).1
  obtain ⟨ea,eb,ec,ex,ey,ez⟩ := scale_scores hg
  have o := comparisons hg.1
  rw [ea,eb,ec,ex,ey,ez] at o
  have order : Comparisons (score a g) (score b g) (score c g) (score x g) (score y g) (score z g) := by
    simpa only [Comparisons,mul_pos_iff_of_pos_left gp,mul_lt_mul_iff_right₀ gp] using o
  have cb := cube_balance hg.1
  rw [ea,eb,ec,ex,ey,ez] at cb
  have balance : (score a g)^3+(score b g)^3+(score c g)^3=
      (score x g)^3+(score y g)^3+(score z g)^3 := by
    apply mul_left_cancel₀ (pow_pos gp 3).ne'
    linear_combination cb
  have pb := product_balance g
  rw [ea,eb,ec,ex,ey,ez] at pb
  have prod : score a g*score b g*score c g=score x g*score y g*score z g := by
    apply mul_left_cancel₀ (pow_pos gp 3).ne'
    linear_combination pb
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := order
  unfold smallerCycle largerCycle
  rcases le_total (score x g) (score y g) with h|h <;>
    rcases le_total (score b g) (score c g) with j|j <;>
    simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,
      min_eq_left j,max_eq_right j,min_eq_right j,max_eq_left j] <;>
    constructor <;> first | assumption | linear_combination prod | linear_combination balance

theorem grid_cutoff {g : Grid ℤ} (hg : g ∈ candidates) :
    smallerCycle g ≤ cutoff*(max (score a g) (splitGap g))^96 ∧
    (cutoff*(score a g)^96<smallerCycle g →
      3^96*(largerCycle g)^288<cutoff*(score a g)^96*(smallerCycle g)^383) := by
  have h : min (score x g) (score y g)*max (score x g) (score y g)=score x g*score y g := by
    rcases le_total (score x g) (score y g) with le|le <;>
      simp [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le,mul_comm]
  exact ⟨by simpa only [splitGap,h] using uniform_cutoff (grid_scores hg),
    improved_exponent (grid_scores hg)⟩

/-- An explicit subcritical gap condition for both bounded and growing identity. -/
theorem subcritical {g : Grid ℤ} (hg : g ∈ candidates) {B : ℤ} (bp : 0<B)
    (cond : (max (score a g) (splitGap g))^97≤B*smallerCycle g) :
    max (score a g) (splitGap g)≤B*cutoff ∧ smallerCycle g≤cutoff*(B*cutoff)^96 := by
  let t := max (score a g) (splitGap g)
  have tp : 0<t := (grid_scores hg).kp.trans_le (le_max_left _ _)
  have cap := (grid_cutoff hg).1
  change smallerCycle g≤cutoff*t^96 at cap
  have b : t≤B*cutoff := by
    apply (mul_le_mul_iff_left₀ (pow_pos tp 96)).mp
    calc t*t^96 = t^97 := by ring
         _ ≤ B*smallerCycle g := cond
         _ ≤ B*(cutoff*t^96) := mul_le_mul_of_nonneg_left cap bp.le
         _ = _ := by ring
  exact ⟨b,cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le b 96) (by decide))⟩

#print axioms scale_scores
#print axioms grid_scores
#print axioms grid_cutoff
#print axioms subcritical
end OMA.SemiMagicCubes.WholeSquareHesseCusp
