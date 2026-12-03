import WholeSquareSplitBranchCredit
import RowPrimePatternControl
import SixGapSharpness

/-! A split local branch conflict on just one axis with arbitrarily large loss. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitBranchCredit.Control

open ResearchClaims CompatibleGap WholeSquareMixedMinor
open scoped Matrix

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def rowNode (s : ℕ) : Fin 3 → ℤ := ![0,13^(s+1),3*13^(s+1)]
def colNode (h : ℕ) : Fin 3 → ℤ := ![1,8+26*h,12+39*h]
def value (s h : ℕ) (i j : Fin 3) : ℤ := rowNode s i + colNode h j

/-- Each column has a prescribed nonzero cube residue; some vertical branches differ. -/
def representative : Grid ℤ := !![1,2,12; 3,2,12; 1,6,12]

private lemma row_mod (s : ℕ) (i : Fin 3) : (rowNode s i : ZMod 13) = 0 := by
  fin_cases i <;> simp [rowNode,pow_succ,show (13:ZMod 13)=0 by decide]
private lemma col_mod (h : ℕ) (j : Fin 3) :
    (colNode h j : ZMod 13) = (![1,8,12] : Fin 3 → ZMod 13) j := by
  fin_cases j <;> simp [colNode,show (26:ZMod 13)=0 by decide,show (39:ZMod 13)=0 by decide]
private lemma value_mod (s h : ℕ) (i j : Fin 3) :
    (value s h i j : ZMod 13) = (![1,8,12] : Fin 3 → ZMod 13) j := by
  simp [value,row_mod,col_mod]

/-- Every realization has nine distinct, positive, strictly sorted integer cube values. -/
theorem value_shape (s h : ℕ) : (value s h).Injective2 ∧ (∀ i j, 0 < value s h i j) ∧
    (∀ i, StrictMono (value s h i)) ∧ (∀ j, StrictMono (fun i => value s h i j)) := by
  have t : 0 < (13:ℤ)^(s+1) := by positivity
  have rm : StrictMono (rowNode s) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [rowNode]
  have cm : StrictMono (colNode h) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j <;> simp [colNode] <;> omega
  refine ⟨?_,?_,fun i _ _ e => add_lt_add_right (cm e) (rowNode s i),
    fun j _ _ e => add_lt_add_left (rm e) (colNode h j)⟩
  · intro i j k l eq
    have d := congrArg (Int.cast : ℤ → ZMod 13) eq
    rw [value_mod,value_mod] at d
    have inj : Function.Injective (![1,8,12] : Fin 3 → ZMod 13) := by decide +kernel
    obtain rfl := inj d
    exact ⟨rm.injective (add_right_cancel eq),rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [value,rowNode,colNode] <;> omega

/-- The two horizontal adjacent gaps already have gcd one. -/
theorem gcd_one (h : ℕ) :
    Int.gcd (colNode h 1-colNode h 0) (colNode h 2-colNode h 1) = 1 := by
  let d := Int.gcd (colNode h 1-colNode h 0) (colNode h 2-colNode h 1)
  have a : (d:ℤ) ∣ colNode h 1-colNode h 0 := Int.gcd_dvd_left _ _
  have b : (d:ℤ) ∣ colNode h 2-colNode h 1 := Int.gcd_dvd_right _ _
  have e : 2*(colNode h 2-colNode h 1)-(colNode h 1-colNode h 0) = 1 := by simp [colNode]; ring
  have one := dvd_sub (dvd_mul_of_dvd_right b 2) a
  rw [e] at one
  exact Nat.dvd_one.mp (by exact_mod_cast one : d ∣ 1)

/-- The six-gap product has exact 13-adic valuation 3(s+1), independently of h. -/
theorem gap_valuation (s h : ℕ) :
    padicValInt 13 (vdm (rowNode s)*vdm (colNode h)) = 3*(s+1) := by
  let d := 6*vdm (colNode h)
  have scale : vdm (rowNode s)*vdm (colNode h) = (13:ℤ)^(3*(s+1))*d := by
    rw [Nat.mul_comm 3, pow_mul]
    simp [vdm,rowNode,d]
    ring
  have du : (d : ZMod 13) = 2 := by
    simp only [d,vdm,Int.cast_mul,Int.cast_sub,col_mod,Int.cast_ofNat]
    decide +kernel
  have nd : ¬ (13:ℤ) ∣ d := by
    intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd d 13).mpr h
    rw [du] at z
    exact (by decide : (2:ZMod 13) ≠ 0) z
  rw [scale]
  apply SixGapSharpness.padicValInt_eq (dvd_mul_right _ _)
  rw [pow_succ]
  intro bad
  exact nd ((mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (13:ℤ) ≠ 0))).mp bad)

/-- Genuine 13-adic cube roots with K = 8 and D = 5 modulo 13.
Their rows have compatible branches and the first column has a conflict. -/
theorem one_axis_local (s h : ℕ) :
    ∃ G : Grid ℤ_[13], (∀ i j, G i j ^ 3 = (value s h i j : ℤ_[13])) ∧
      (∀ i j, PadicInt.toZMod (G i j) = (representative i j : ZMod 13)) ∧
      (∀ i j, PadicInt.toZMod (G i j) ≠ 0) ∧
      (∀ i j l, PadicInt.toZMod (G i j)^3 = PadicInt.toZMod (G i l)^3 →
        PadicInt.toZMod (G i j) = PadicInt.toZMod (G i l)) ∧
      (PadicInt.toZMod (G 0 0)^3 = PadicInt.toZMod (G 1 0)^3 ∧
        PadicInt.toZMod (G 0 0) ≠ PadicInt.toZMod (G 1 0)) ∧
      PadicInt.toZMod (minor G) = 8 ∧ PadicInt.toZMod (Matrix.of G).det = 5 := by
  have data : ∀ i j, (3*(representative i j : ZMod 13)^2 ≠ 0) ∧
      (representative i j : ZMod 13)^3 = (![1,8,12] : Fin 3 → ZMod 13) j := by decide +kernel
  have each (i j : Fin 3) := RowPrimePatternControl.root_near (p:=13)
    (u:=value s h i j) (A:=representative i j)
    (by push_cast; exact (data i j).1) (by push_cast; rw [value_mod,(data i j).2,sub_self])
  choose G cubes residues using each
  refine ⟨G,cubes,residues,?_,?_,?_,?_,?_⟩
  · simp only [residues]
    decide +kernel
  · simp only [residues]
    decide +kernel
  · rw [residues,residues]
    decide +kernel
  · simp only [minor,m,map_sub,map_add,map_mul,residues]
    decide +kernel
  · simp only [Matrix.det_fin_three,Matrix.of_apply,map_sub,map_add,map_mul,residues]
    decide +kernel


/-- Even after an arbitrary lower cutoff on all six gaps, the lost 13-power
can exceed an arbitrary multiple of the fifth power of a horizontal gap. -/
theorem local_loss_unbounded (M C : ℕ) :
    ∃ s h : ℕ, (∀ i k : Fin 3, i < k →
      (M:ℤ) < rowNode s k-rowNode s i ∧ (M:ℤ) < colNode h k-colNode h i) ∧
      (C:ℤ)*(colNode h 2-colNode h 1)^5 < (13:ℤ)^(3*(s+1)) := by
  let L : ℤ := (C:ℤ)*(colNode M 2-colNode M 1)^5
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (max (M:ℤ) L) (by decide : (1:ℤ)<13)
  have ht := ((le_max_left (M:ℤ) L).trans_lt hs).trans_le
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤13) (Nat.le_succ s))
  refine ⟨s,M,?_,((le_max_right (M:ℤ) L).trans_lt hs).trans_le
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤13) (by omega : s ≤ 3*(s+1)))⟩
  intro i k ik
  fin_cases i <;> fin_cases k <;> norm_num at ik <;> simp [rowNode,colNode] <;> omega

#print axioms local_loss_unbounded

#print axioms value_shape
#print axioms gcd_one
#print axioms gap_valuation
#print axioms one_axis_local

end OMA.SemiMagicCubes.WholeSquareSplitBranchCredit.Control
