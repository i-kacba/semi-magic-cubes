import WholeSquareAxialRelationGrid
import WholeSquareTwistCouplingBounds

/-! Rational row and column keys for the high-ratio counting argument.
Uniform Mordell--Lang and the elliptic descent remain written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareHighRatioSparsity

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareProjectiveUniform (normalized normalize normalize_mem normalize_inj)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareTwistCouplingBounds (colKey)
open WholeSquareBiaxialDescent (Axis axisGap)
open WholeSquareIntegralTwist (Models)

/-- The order-three norm kills a row whose two block characters differ. -/
theorem mixed_row_torsion {G : Type*} [AddCommGroup G] (z : G ≃+ G)
    (trace : ∀ x, x + z x + z (z x) = 0) {U V : G}
    (row : U+V=0) (conjugate : z U+V=0) : (3:ℕ) • U=0 ∧ (3:ℕ) • V=0 := by
  have fix : z U=U := add_right_cancel (conjugate.trans row.symm)
  have t := trace U
  rw [fix,fix] at t
  have u : (3:ℕ) • U=0 := by
    calc (3:ℕ) • U = U+U+U := by abel
      _ = 0 := t
  have v : V = -U := eq_neg_of_add_eq_zero_right row
  refine ⟨u,?_⟩
  calc
    (3:ℕ) • V = -((3:ℕ) • U) := by rw [v]; abel
    _ = 0 := by rw [u,neg_zero]

/-- A CM combination of torsion-free rational points that is killed by
three must vanish, once its complex conjugate row is also killed by three. -/
theorem cm_row_zero {G : Type*} [AddCommGroup G] (z : G ≃+ G)
    (trace : ∀ x, x+z x+z (z x)=0) {A B : G}
    (rA : (3:ℕ) • A=0 → A=0) (rB : (9:ℕ) • B=0 → B=0)
    (row : (3:ℕ) • (A+z B)=0) (conjugate : (3:ℕ) • (A+z (z B))=0) : A+z B=0 := by
  have a : (3:ℕ) • A+z ((3:ℕ) • B)=0 := by simpa only [nsmul_add,map_nsmul] using row
  have b : (3:ℕ) • A+z (z ((3:ℕ) • B))=0 := by simpa only [nsmul_add,map_nsmul] using conjugate
  have fix : (3:ℕ) • B = z ((3:ℕ) • B) := z.injective (add_left_cancel (a.trans b.symm))
  have t := trace ((3:ℕ) • B)
  rw [←fix,←fix] at t
  have nine : (9:ℕ) • B=0 := by
    calc (9:ℕ) • B = (3:ℕ) • B+(3:ℕ) • B+(3:ℕ) • B := by abel
      _ = 0 := t
  have B0 := rB nine
  have A0 := rA (by simpa [B0] using row)
  simp [A0,B0]

abbrev Key := Fin 3 → ℚ

def rowKey (i : Fin 3) (g : Grid ℚ) : Key := fun j => g i j/g i 0

private theorem rectangle {g : Grid ℚ} (hg : g ∈ normalized) (i k j l : Fin 3) :
    g i j^3+g k l^3=g i l^3+g k j^3 := by
  linarith only [hg.1.2.2.2.2 i j,hg.1.2.2.2.2 k l,hg.1.2.2.2.2 i l,hg.1.2.2.2.2 k j]

/-- Any row key and any column key together determine the full normalized
root grid. Their relative scale is fixed by the common cell. -/
theorem cross_recovery {g h : Grid ℚ} (hg : g ∈ normalized) (hh : h ∈ normalized)
    (i j : Fin 3) (row : rowKey i g=rowKey i h) (col : colKey j g=colKey j h) : g=h := by
  have gp (i j : Fin 3) := (hg.1.2.1 i j).ne'
  have hp (i j : Fin 3) := (hh.1.2.1 i j).ne'
  have row' (l : Fin 3) : g i l/g i j = h i l/h i j := by
    have e := congrArg₂ (· / ·) (congrFun row l) (congrFun row j)
    change (g i l/g i 0)/(g i j/g i 0) = (h i l/h i 0)/(h i j/h i 0) at e
    simpa only [div_div_div_cancel_right₀ (gp i 0),div_div_div_cancel_right₀ (hp i 0)] using e
  have col' (k : Fin 3) : g k j/g i j = h k j/h i j := by
    have e := congrArg₂ (· / ·) (congrFun col k) (congrFun col i)
    change (g k j/g 0 j)/(g i j/g 0 j) = (h k j/h 0 j)/(h i j/h 0 j) at e
    simpa only [div_div_div_cancel_right₀ (gp 0 j),div_div_div_cancel_right₀ (hp 0 j)] using e
  have form (f : Grid ℚ) (hf : f ∈ normalized) (nf : f i j ≠ 0) (k l : Fin 3) :
      (f k l/f i j)^3+1=(f k j/f i j)^3+(f i l/f i j)^3 := by
    rw [div_pow,div_pow,div_pow,←add_div,←rectangle hf k i l j,add_div,
      div_self (pow_ne_zero _ nf)]
  have same (k l : Fin 3) : g k l/g i j=h k l/h i j := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have e := form g hg (gp i j) k l
    rw [row' l,col' k] at e
    linarith only [form h hh (hp i j) k l,e]
  have base := same 0 0
  rw [hg.2,hh.2,one_div,one_div] at base
  have eq := inv_injective base
  funext k l
  apply (div_left_inj' (gp i j)).mp
  simpa only [←eq] using same k l

/-- A common finite list of shared-line shapes on the two axes bounds the
number of primitive grids, with a factor nine for their line positions. -/
theorem count_from_cross_keys {S : Set (Grid ℤ)} (hs : S ⊆ candidates)
    {K : Set Key} (fk : K.Finite)
    (read : ∀ g ∈ S, ∃ i j, rowKey i (normalize g) ∈ K ∧ colKey j (normalize g) ∈ K) :
    S.ncard ≤ 9*K.ncard^2 := by
  classical
  let sel (g : Grid ℤ) : Fin 3 × Fin 3 := if h : g ∈ S then
    (Classical.choose (read g h), Classical.choose (Classical.choose_spec (read g h))) else (0,0)
  let C := (Set.univ : Set (Fin 3)) ×ˢ K
  let code (g : Grid ℤ) : (Fin 3 × Key) × (Fin 3 × Key) :=
    (((sel g).1,rowKey (sel g).1 (normalize g)),((sel g).2,colKey (sel g).2 (normalize g)))
  have maps : Set.MapsTo code S (C ×ˢ C) := by
    intro g hg
    have e := Classical.choose_spec (Classical.choose_spec (read g hg))
    simpa [code,C,sel,hg] using e
  have inj : Set.InjOn code S := by
    intro g hg h hh e
    have r := Prod.mk.inj (congrArg Prod.fst e)
    have c := Prod.mk.inj (congrArg Prod.snd e)
    apply normalize_inj (hs hg) (hs hh)
    apply cross_recovery (normalize_mem (hs hg)) (normalize_mem (hs hh)) (sel g).1 (sel g).2
    · exact r.2.trans (congrArg (fun i => rowKey i (normalize h)) r.1).symm
    · exact c.2.trans (congrArg (fun j => colKey j (normalize h)) c.1).symm
  have fc : C.Finite := Set.finite_univ.prod fk
  calc
    S.ncard ≤ (C ×ˢ C).ncard := Set.ncard_le_ncard_of_injOn _ maps inj (fc.prod fc)
    _ = 9*K.ncard^2 := by simp [C,Set.ncard_prod]; ring

/-- A high ratio restricts each physical class to a smaller power of the
root cutoff used in counting the class pairs. -/
theorem high_ratio_core_cap {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) {X R : ℝ} (top : (g 2 2:ℝ) ≤ X) (Rpos : 0 < R)
    (high : R*Real.log (M.d s) ≤ Real.log (axisGap g s)) :
    Real.log (M.d s) < (3/R)*Real.log X := by
  have Dpos : (0:ℝ) < axisGap g s := by
    have e := M.gap s
    rw [e]
    push_cast
    have dp := M.dp s
    have mp := M.mp s
    positivity
  have Zpos : (0:ℝ) < g 2 2 := by exact_mod_cast hg.2.1 2 2
  have dZ := Real.log_lt_log Dpos
    (show (axisGap g s:ℝ) < (g 2 2:ℝ)^3 by exact_mod_cast WholeSquareAxialRelationGrid.gap_lt_top_cube hg s)
  rw [Real.log_pow] at dZ
  have zX := Real.log_le_log Zpos top
  rw [div_mul_eq_mul_div,lt_div_iff₀ Rpos]
  norm_num at dZ
  nlinarith only [dZ,zX,high]

#print axioms mixed_row_torsion
#print axioms cm_row_zero
#print axioms cross_recovery
#print axioms count_from_cross_keys
#print axioms high_ratio_core_cap

end OMA.SemiMagicCubes.WholeSquareHighRatioSparsity
