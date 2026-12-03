import WholeSquareCyclicWeighted
import WholeSquareCyclicGapBridge

/-! The two cyclic coordinates of every primitive sorted root grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicGrowth

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareCyclicContent
open WholeSquareCanonicalCyclic (cycle trGrid)

theorem all_grid_cycle_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∃ B C : ℤ, 0 < B ∧ 0 < C ∧ b g = (content g : ℤ)^2 * B ∧
      c g = (content g : ℤ)^2 * C ∧ 3*(max B C)^2 < (min B C)^3 ∧
      (g 2 2)^80 < 256*(content g : ℤ)^72*(min B C)^51 := by
  obtain ⟨u,up,fac⟩ := integral_factors hg prim
  let G : ℤ := content g
  let p : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let q : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have tr := transProd_factored hg prim fac
  have ea : a g = G^2*a u := by simpa [a,transProd,G] using tr 1
  have eb : b g = G^2*b u := by
    simpa [b,cycle,p,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def,G] using tr p
  have ec : c g = G^2*c u := by
    simpa [c,cycle,trGrid,q,transProd,Equiv.Perm.mul_apply,Equiv.swap_apply_def,G,
      mul_comm,mul_left_comm,mul_assoc] using tr q
  have ex : x g = G^2*x u := by
    simpa [x,transProd,Equiv.swap_apply_def,G] using tr (Equiv.swap 0 1)
  have ey : y g = G^2*y u := by
    simpa [y,transProd,Equiv.swap_apply_def,G] using tr (Equiv.swap 1 2)
  have ez : z g = G^2*z u := by
    simpa [z,transProd,Equiv.swap_apply_def,G] using tr (Equiv.swap 0 2)
  have gp : 0 < G := (computed_budget ⟨hg,prim⟩).1
  obtain ⟨cmp,low⟩ := normalized_cycle_bounds hg gp ea eb ec ex ey ez
  exact ⟨b u,c u,mul_pos (mul_pos (up _ _) (up _ _)) (up _ _),
    mul_pos (mul_pos (up _ _) (up _ _)) (up _ _),eb,ec,cmp,low⟩

/-- Even if one axis has large strip content, the smaller axis and
the smaller cyclic coordinate must jointly account for height. -/
theorem smaller_axis_cycle_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∃ B C : ℤ, 0 < B ∧ 0 < C ∧ b g = (content g : ℤ)^2 * B ∧
      c g = (content g : ℤ)^2 * C ∧
      (g 2 2)^8 < 256*(min (axis g) (axis (WholeSquareCyclicContent.flip g)))^48*(min B C)^51 := by
  obtain ⟨B,C,bp,cp,eb,ec,_,low⟩ := all_grid_cycle_bounds hg prim
  let R := axis g
  let H := axis (WholeSquareCyclicContent.flip g)
  let G : ℤ := content g
  let Z := g 2 2
  let k := min R H
  let m := min B C
  have mp : 0 < m := lt_min bp cp
  have rp : 0 < R := Finset.prod_pos fun i _ => by exact_mod_cast strip_pos hg.2.1 i
  have hp : 0 < H := Finset.prod_pos fun i _ => by exact_mod_cast strip_pos (fun i j => hg.2.1 j i) i
  have gp : 0 < G := (computed_budget ⟨hg,prim⟩).1
  have eq : R*H=G := by
    have e := congrArg (fun n : ℕ => (n : ℤ)) (product_eq_content hg prim)
    push_cast at e
    exact e
  have v : R*H^3<Z^3 := axis_capacity hg prim
  have h : H*R^3<Z^3 := axis_capacity (g:=WholeSquareCyclicContent.flip g) (AxialSearch.transpose_grid hg)
    (fun p pp he => prim p pp (fun i j => he j i))
  have cap : G^3<Z^3*k^2 := by
    rw [←eq]
    rcases le_total R H with le|le
    · change (R*H)^3 < Z^3*(min R H)^2
      rw [min_eq_left le]
      calc (R*H)^3 = (R*H^3)*R^2 := by ring
           _ < _ := mul_lt_mul_of_pos_right v (pow_pos rp 2)
    · change (R*H)^3 < Z^3*(min R H)^2
      rw [min_eq_right le]
      calc (R*H)^3 = (H*R^3)*H^2 := by ring
           _ < _ := mul_lt_mul_of_pos_right h (pow_pos hp 2)
  have cap72 : G^72 ≤ Z^72*k^48 := by
    calc G^72 = (G^3)^24 := by ring
         _ ≤ (Z^3*k^2)^24 := pow_le_pow_left₀ (pow_pos gp 3).le cap.le 24
         _ = Z^72*k^48 := by ring
  refine ⟨B,C,bp,cp,eb,ec,?_⟩
  apply (mul_lt_mul_iff_left₀ (pow_pos (hg.2.1 2 2) 72)).mp
  change Z^8*Z^72 < (256*k^48*m^51)*Z^72
  calc
    _ = Z^80 := by ring
    _ < 256*G^72*m^51 := low
    _ ≤ 256*(Z^72*k^48)*m^51 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap72 (by decide)) (pow_pos mp 51).le
    _ = _ := by ring

#print axioms all_grid_cycle_bounds
#print axioms smaller_axis_cycle_bound
#print axioms AxialSearch.rectangle
#print axioms WholeSquareFaceNormCofactor.cof_norm
#print axioms WholeSquareCanonicalFibres.computed_budget

end OMA.SemiMagicCubes.WholeSquareCyclicGrowth
