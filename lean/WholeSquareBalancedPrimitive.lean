import WholeSquareHesseCuspFiniteness
import WholeSquareTransversalWidths

/-! Primitive projective scores and the exact six-width cancellation. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedPrimitive

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCyclicGrowth
open WholeSquareHesseCusp (Scores)
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCyclicContent (product_balance)
open WholeSquareCanonicalFibres (content computed_budget)
open WholeSquareTransversalWidths (sharedProduct normalized transversal_exact)
open WholeSquarePhysicalScale (crossGcd)

abbrev Perm := Equiv.Perm (Fin 3)
def common (g : Grid ℤ) := Finset.univ.gcd fun σ : Perm => (transProd g σ).natAbs
def star (f : Grid ℤ → ℤ) (g : Grid ℤ) := f g/(common g : ℤ)
def small (g : Grid ℤ) := min (star b g) (star c g)
def large (g : Grid ℤ) := max (star b g) (star c g)
def cross (g : Grid ℤ) (σ : Perm) : ℤ := ∏ i,(crossGcd g i (σ i):ℤ)
def residual (g : Grid ℤ) := Finset.univ.gcd fun σ : Perm => (cross g σ).natAbs

theorem common_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<common g := by
  have pos : 0<transProd g 1 := mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ (1:Perm))) (Int.natAbs_pos.mpr pos.ne')

private theorem raw (g : Grid ℤ) (σ : Perm) :
    transProd g σ=(common g:ℤ)*star (fun f => transProd f σ) g := by
  have dv : (common g:ℤ)∣transProd g σ := Int.ofNat_dvd_left.mpr
    (Finset.gcd_dvd (Finset.mem_univ σ))
  exact (Int.mul_ediv_cancel' dv).symm

theorem primitive_gcd {g : Grid ℤ} (hg : SortedRootGrid g) :
    Finset.univ.gcd (fun σ : Perm => (star (fun f => transProd f σ) g).natAbs)=1 := by
  have eq := congrArg (fun f : Perm → ℕ => Finset.univ.gcd f)
    (funext fun σ => congrArg Int.natAbs (raw g σ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Finset.gcd_mul_left,normalize_eq] at eq
  change common g=common g*_ at eq
  exact Nat.eq_of_mul_eq_mul_left (common_pos hg) (by simpa using eq.symm)

theorem width_factor {g : Grid ℤ} (hg : g ∈ candidates) :
    common g=(content g)^2*(sharedProduct hg.1).natAbs*residual g := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  have eq (σ : Perm) : transProd g σ=((content g : ℤ)^2*sharedProduct hg.1)*cross g σ := by
    obtain ⟨n,_,e,_⟩ := transversal_coordinates hg.1 hg.2 gp bd σ
    have old := transversal_exact hg.1 hg.2 σ
    change transProd g σ/(content g:ℤ)^2=sharedProduct hg.1*cross g σ at old
    rw [e,Int.mul_ediv_cancel_left _ (sq_pos_of_pos gp).ne'] at old
    rw [e,old]; ring
  have e := congrArg (fun f : Perm → ℕ => Finset.univ.gcd f)
    (funext fun σ => congrArg Int.natAbs (eq σ))
  simpa only [common,residual,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Finset.gcd_mul_left,normalize_eq] using e

theorem scale_six (g : Grid ℤ) :
    let G := (common g : ℤ)
    a g=G*star a g ∧ b g=G*star b g ∧ c g=G*star c g ∧
    x g=G*star x g ∧ y g=G*star y g ∧ z g=G*star z g := by
  have scale := raw g
  let p : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let q : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [star,a,transProd] using scale 1
  · simpa [star,b,cycle,p,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def] using scale p
  · simpa [star,c,cycle,trGrid,q,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      mul_comm,mul_left_comm,mul_assoc] using scale q
  · simpa [star,x,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 0 1)
  · simpa [star,y,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 1 2)
  · simpa [star,z,transProd,Equiv.swap_apply_def] using scale (Equiv.swap 0 2)

theorem primitive_scores {g : Grid ℤ} (hg : g ∈ candidates) :
    Scores (star a g) (small g) (large g)
      (min (star x g) (star y g)) (max (star x g) (star y g)) (star z g) := by
  have gp : 0<(common g:ℤ) := by exact_mod_cast common_pos hg.1
  obtain ⟨ea,eb,ec,ex,ey,ez⟩ := scale_six g
  have o := comparisons hg.1
  rw [ea,eb,ec,ex,ey,ez] at o
  have order : Comparisons (star a g) (star b g) (star c g) (star x g) (star y g) (star z g) := by
    simpa only [Comparisons,mul_pos_iff_of_pos_left gp,mul_lt_mul_iff_right₀ gp] using o
  have cb := cube_balance hg.1
  rw [ea,eb,ec,ex,ey,ez] at cb
  have balance : (star a g)^3+(star b g)^3+(star c g)^3=
      (star x g)^3+(star y g)^3+(star z g)^3 := by
    apply mul_left_cancel₀ (pow_pos gp 3).ne'
    linear_combination cb
  have pb := product_balance g
  rw [ea,eb,ec,ex,ey,ez] at pb
  have prod : star a g*star b g*star c g=star x g*star y g*star z g := by
    apply mul_left_cancel₀ (pow_pos gp 3).ne'
    linear_combination pb
  obtain ⟨ap,ax,ay,xb,yb,xc,yc,bz,cz⟩ := order
  unfold small large
  rcases le_total (star x g) (star y g) with h|h <;>
    rcases le_total (star b g) (star c g) with j|j <;>
    simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,
      min_eq_left j,max_eq_right j,min_eq_right j,max_eq_left j] <;>
    constructor <;> first | assumption | linear_combination prod | linear_combination balance


theorem primitive_runge {g : Grid ℤ} (hg : g ∈ candidates) :
    small g ≤ WholeSquareHesseCusp.cutoff *
      (max (star a g) (star a g*small g-star x g*star y g))^96 := by
  have h : min (star x g) (star y g)*max (star x g) (star y g)=star x g*star y g := by
    rcases le_total (star x g) (star y g) with le|le <;>
      simp [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le,mul_comm]
  simpa only [h] using WholeSquareHesseCusp.uniform_cutoff (primitive_scores hg)

#print axioms common_pos
#print axioms primitive_gcd
#print axioms width_factor
#print axioms scale_six
#print axioms primitive_scores
#print axioms primitive_runge
end OMA.SemiMagicCubes.WholeSquareBalancedPrimitive
