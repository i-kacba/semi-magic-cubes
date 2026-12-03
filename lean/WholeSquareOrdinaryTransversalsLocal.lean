import WholeSquareFarLineControl

/-! A simultaneous split collision can avoid every ordinary transversal factor. -/
namespace OMA.SemiMagicCubes.WholeSquareOrdinaryTransversalsLocal

open ResearchClaims WholeSquareMixedMinor
open WholeSquareFarLineControl (value)
open scoped BigOperators

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "P" => ℤ_[31]
local notation "red" => PadicInt.toZMod

private def seed : Grid ℤ := ![![4,20,1],![20,4,5],![1,5,0]]

def labels (even : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if even then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,2,1],![1,0,2],![2,1,0]]

def total {R : Type} [AddCommMonoid R] (g : Grid R) (even : Bool) (i : Fin 3) : R :=
  ∑ j : Fin 3, g j (labels even i j)

def S (T : ℤ) := value T 0 0 + value T 1 1 + value T 2 2

private theorem unit_of_red {x : P} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])

private theorem gap_power (s : ℕ) :
    (31:ℤ)^(6*s) ∣ SixGapSharpness.gapProduct (value (((31 : ℤ)^s)^3)) := by
  let q : ℤ := 31^s
  let T := q^3
  let c := 8*(9*T-1)*(7*T-1)*(8*T-1)*(4*T-1)
  have f : SixGapSharpness.gapProduct (value T) = (31:ℤ)^(6*s)*c := by
    unfold SixGapSharpness.gapProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three,Nat.mul_comm 6 s,pow_mul]
    change _ = q^6*c
    simp [value,SixGapSharpness.indexPair,WholeSquareFarLineControl.row,
      WholeSquareFarLineControl.col,Matrix.cons_val_two,T,c]
    ring
  exact f ▸ dvd_mul_right _ _

/-- At the same integer values as the far-line control, all six factors
$L^3-S$ and all nine opposite-parity differences are 31-adic units.
The 31-power in the six-gap product can nevertheless grow without bound,
and the root determinant and the mixed minor are both units. -/
theorem avoids_ordinary_carriers {s : ℕ} (hs : 0 < s) :
    let T := ((31 : ℤ)^s)^3
    ∃ g : Grid P,
      (∀ i j, g i j^3 = (value T i j : P)) ∧
      g 2 2 = (3*(31:ℤ)^s : ℤ) ∧
      (∀ b i, total (fun i j => g i j^3) b i = (S T : P)) ∧
      IsUnit (Matrix.of g).det ∧ IsUnit (minor g) ∧
      (∀ b i, IsUnit (total g b i ^ 3-(S T : P))) ∧
      (∀ i j, IsUnit (total g true i-total g false j)) ∧
      (31:ℤ)^(6*s) ∣ SixGapSharpness.gapProduct (value T) := by
  let q : ℤ := 31^s
  let T := q^3
  have z : (q : ZMod 31) = 0 := by
    simp only [q,Int.cast_pow,Int.cast_ofNat]
    rw [show (31 : ZMod 31) = 0 by decide,zero_pow hs.ne']
  have reduce (i j : Fin 3) : (value T i j : ZMod 31) = value 0 i j := by
    fin_cases i <;> fin_cases j <;> simp [value,WholeSquareFarLineControl.row,
      WholeSquareFarLineControl.col,Matrix.cons_val_two,T,z] <;> decide +kernel
  have sc : ∀ i j, (seed i j : ZMod 31)^3 = value 0 i j := by decide +kernel
  have su : ∀ i j, (i,j) ≠ (2,2) → (seed i j : ZMod 31) ≠ 0 := by decide +kernel
  have lift (i j : Fin 3) : ∃ t : P, t^3 = (value T i j : P) ∧
      red t = (seed i j : ZMod 31) ∧ ((i,j) = (2,2) → t = (3*q : ℤ)) := by
    by_cases h : (i,j) = (2,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨(3*q : ℤ),?_,?_,fun _ => rfl⟩
      · simp [value,WholeSquareFarLineControl.row,WholeSquareFarLineControl.col,
          Matrix.cons_val_two,T]
        ring
      · simp [map_intCast,z,seed,Matrix.cons_val_two]
    · obtain ⟨t,ct,rt⟩ := RowPrimePatternControl.root_near (u := value T i j) (A := seed i j) (p := 31)
        (by push_cast; exact mul_ne_zero (by decide) (pow_ne_zero 2 (su i j h)))
        (by push_cast; rw [reduce,sc,sub_self])
      exact ⟨t,ct,rt,fun e => (h e).elim⟩
  choose g cubes residues pivot using lift
  let f : Grid (ZMod 31) := fun i j => (seed i j : ZMod 31)
  have sums (b : Bool) (i : Fin 3) : red (total g b i) = total f b i := by
    simp only [total,Fin.sum_univ_three,map_add,residues,f]
  have zS : red (S T : P) = (S 0 : ZMod 31) := by
    simp only [S,Int.cast_add,map_add,map_intCast,reduce]
  refine ⟨g,cubes,pivot 2 2 rfl,?_,?_,?_,?_,?_,gap_power s⟩
  · intro b i
    change total (fun i j => g i j^3) b i = (S T : P)
    cases b <;> fin_cases i <;>
      simp [total,labels,Fin.sum_univ_three,cubes,S,value,WholeSquareFarLineControl.row,
        WholeSquareFarLineControl.col,Matrix.cons_val_two] <;> push_cast <;> ring
  · apply unit_of_red
    have hd : (Matrix.of f).det ≠ 0 := by decide +kernel
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,residues,f] using hd
  · apply unit_of_red
    have hm : minor f ≠ 0 := by decide +kernel
    simpa only [minor,m,map_add,map_sub,map_mul,residues,f] using hm
  · intro b i
    apply unit_of_red
    rw [map_sub,map_pow,sums,zS]
    exact (by decide +kernel : ∀ b i, total f b i ^ 3-(S 0 : ZMod 31) ≠ 0) b i
  · intro i j
    apply unit_of_red
    rw [map_sub,sums,sums]
    exact (by decide +kernel : ∀ i j, total f true i - total f false j ≠ 0) i j

#print axioms avoids_ordinary_carriers

end OMA.SemiMagicCubes.WholeSquareOrdinaryTransversalsLocal
