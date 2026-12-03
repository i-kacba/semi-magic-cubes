import WholeSquareSupportResultant
import RowPrimePatternControl

/-! A deep common sum need not divide the simultaneous support
resultants in an exact integral local model. -/
namespace OMA.SemiMagicCubes.WholeSquareSupportResultant

open scoped BigOperators

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
local notation "O" => ℤ_[101]
local notation "red" => PadicInt.toZMod

def total (e : ℕ) : ℤ := 101*101^e

def values (e : ℕ) : Grid ℤ :=
  ![![1,total e-13,12],![14,2,total e-16],![total e-15,11,4]]

def residues : Grid ℤ := ![![1,24,74],![6,26,49],![67,12,70]]

private abbrev modRoots : Grid (ZMod 101) := fun i j => residues i j

private theorem residue_units :
    (∀ i j, modRoots i j≠0) ∧ modRoots.Injective2 ∧
    (∀ i j, crossResultant modRoots i j≠0) ∧
    (∀ i j,
      modRoots i (j+1)+modRoots i (j+2)≠0 ∧
      modRoots (i+1) j+modRoots (i+2) j≠0 ∧
      modRoots i (j+1)+modRoots i (j+2)≠modRoots (i+1) j+modRoots (i+2) j) := by
  unfold Function.Injective2
  decide +kernel

theorem values_common (e : ℕ) :
    (∀ i, ∑ j, values e i j=total e) ∧ (∀ j, ∑ i, values e i j=total e) := by
  constructor <;> intro i <;> rw [Fin.sum_univ_three] <;> fin_cases i <;>
    simp [values, Matrix.cons_val_two] <;> ring

theorem values_positive (e : ℕ) :
    (∀ i j, 0 < values e i j) ∧ (values e).Injective2 ∧ values e 0 0=1 := by
  have large : 101≤total e := by
    have ep : (1:ℤ)≤101^e := one_le_pow₀ (by decide)
    unfold total
    linarith
  refine ⟨?_,?_,rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,Matrix.cons_val_two] <;> omega
  · intro i k j l eq
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [values,Matrix.cons_val_two] at eq ⊢ <;> omega

private theorem total_red (e : ℕ) : (total e : ZMod 101)=0 := by
  have z : ((101:ℤ):ZMod 101)=0 := by decide
  unfold total
  rw [Int.cast_mul,z,zero_mul]

private theorem values_red (e : ℕ) (i j : Fin 3) :
    (values e i j : ZMod 101)=(modRoots i j)^3 := by
  fin_cases i <;> fin_cases j <;>
    simp [values,residues,modRoots,Matrix.cons_val_two,total_red] <;> decide +kernel

private theorem dvd_red (x : O) : ((101 : ℕ) : O) ∣ x ↔ red x=0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem unit_red {x : O} (h : red x≠0) : IsUnit x := by
  by_contra hn
  exact h ((dvd_red x).mp ((PadicInt.norm_lt_one_iff_dvd x).mp
    (PadicInt.not_isUnit_iff.mp hn)))

private theorem lift_cell (e : ℕ) (i j : Fin 3) :
    ∃ r : O, r^3=(values e i j : O) ∧ red r=modRoots i j ∧
      ((i,j)=(0,0) → r=1) := by
  by_cases ij : (i,j)=(0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ij
    exact ⟨1,by simp [values],by simp [modRoots,residues],fun _ => rfl⟩
  let a : O := residues i j
  let b : O := values e i j
  have ra : red a=modRoots i j := by simp [a,modRoots]
  have rb : red b=(modRoots i j)^3 := by simpa [b] using values_red e i j
  have au : red a≠0 := by rw [ra]; exact residue_units.1 i j
  have hd : ‖3*a^2‖=1 := by
    apply PadicInt.isUnit_iff.mp (unit_red _)
    simpa only [map_mul,map_pow,map_ofNat] using
      mul_ne_zero (show (3:ZMod 101)≠0 by decide) (pow_ne_zero 2 au)
  obtain ⟨r,r3,near⟩ := RowPrimePatternControl.hensel_cube_near (a:=a) (u:=b) (by
    rw [hd,one_pow,PadicInt.norm_lt_one_iff_dvd,dvd_red,map_sub,map_pow,ra,rb,sub_self])
  rw [hd,PadicInt.norm_lt_one_iff_dvd,dvd_red,map_sub,sub_eq_zero] at near
  exact ⟨r,r3,near.trans ra,fun h => (ij h).elim⟩

/-- All six equalities, all nine actual local cubes, and all nine unit
resultants coexist with arbitrary powers of 101 in the common sum. -/
theorem deep_sum_units (e : ℕ) :
    ∃ g : Grid O, (∀ i j, g i j^3=(values e i j : O)) ∧ g 0 0=1 ∧ g.Injective2 ∧
      (∀ i, ∑ j, (g i j)^3=(total e:O)) ∧ (∀ j, ∑ i, (g i j)^3=(total e:O)) ∧
      IsUnit (∏ i, ∏ j, crossResultant g i j) ∧
      (∀ i j, red (g i (j+1)+g i (j+2))≠0 ∧
        red (g (i+1) j+g (i+2) j)≠0 ∧
        red (g i (j+1)+g i (j+2))≠red (g (i+1) j+g (i+2) j)) := by
  choose g cub branch one using fun i j => lift_cell e i j
  refine ⟨g,cub,one 0 0 rfl,?_,?_,?_,?_,?_⟩
  · intro i k j l h
    exact residue_units.2.1 (by simpa only [branch] using congrArg red h)
  · intro i
    simp only [cub,←Int.cast_sum,(values_common e).1 i]
  · intro j
    simp only [cub,←Int.cast_sum,(values_common e).2 j]
  · apply unit_red
    simp only [map_prod,crossResultant,pairResultant,map_mul,map_sub,branch]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact residue_units.2.2.1 i j
  · intro i j
    simpa only [map_add,branch] using residue_units.2.2.2 i j

#print axioms values_common
#print axioms values_positive
#print axioms deep_sum_units

end OMA.SemiMagicCubes.WholeSquareSupportResultant
