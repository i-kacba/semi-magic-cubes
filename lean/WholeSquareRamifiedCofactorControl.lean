import WholeSquareThreeMixedModels

/-! The two known fully colliding unit models exercise the ramified step allocation. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquareThreeMixed

local notation "R" => ℤ_[3]

noncomputable section

def localSteps (G : Grid R) : R :=
  (∏ r : Fin 3, ∏ j : Fin 3, (G (indexPair r).2 j-G (indexPair r).1 j)) *
    (∏ r : Fin 3, ∏ i : Fin 3, (G i (indexPair r).2-G i (indexPair r).1))

private theorem common_steps {G : Grid R} (h : ∀ i j, (3:R) ∣ G i j-1) :
    (3:R)^18 ∣ localSteps G := by
  have axis {f : Grid R} (hf : ∀ i j, (3:R) ∣ f i j-1) :
      (3:R)^9 ∣ ∏ r : Fin 3, ∏ j : Fin 3, (f (indexPair r).2 j-f (indexPair r).1 j) := by
    have d (r j : Fin 3) : (3:R) ∣ f (indexPair r).2 j-f (indexPair r).1 j := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf (indexPair r).2 j) (hf (indexPair r).1 j)
    have pair (r : Fin 3) :
        (3:R)^3 ∣ ∏ j : Fin 3, (f (indexPair r).2 j-f (indexPair r).1 j) := by
      simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (f := fun _ : Fin 3 => (3 : R))
        (g := fun j => f (indexPair r).2 j-f (indexPair r).1 j)
        (fun j _ => d r j)
    have all := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (f := fun _ : Fin 3 => (3 : R)^3)
      (g := fun r => ∏ j : Fin 3, (f (indexPair r).2 j-f (indexPair r).1 j))
      (fun r _ => pair r)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using all
  rw [show (3:R)^18=(3:R)^9*(3:R)^9 by rw [← pow_add]]
  exact mul_dvd_mul (axis h) (axis (f := fun i j => G j i) (fun i j => h j i))

private theorem val_exact {x : R} {n : ℕ} (a : (3:R)^n ∣ x) (b : ¬ (3:R)^(n+1) ∣ x) :
    x.valuation=n := by
  have x0 : x ≠ 0 := fun h => b (h ▸ dvd_zero _)
  have iff (i : ℕ) : (3:R)^i ∣ x ↔ i ≤ x.valuation :=
    (Ideal.mem_span_singleton.symm).trans (PadicInt.mem_span_pow_iff_le_valuation x x0 i)
  have lo := (iff n).mp a
  have hi : ¬ n+1 ≤ x.valuation := fun h => b ((iff (n+1)).mpr h)
  omega

/-- On the exact-defect-five model the unstripped defect already fits in the
local steps with the exponent required for the split height proof. -/
theorem full_collision_five_fits :
    ∃ G : Grid R, (ThreeUnitDeterminant.delta (Matrix.of G)).valuation=13 ∧
      (minor G).valuation=8 ∧
      (3:R)^(2*((ThreeUnitDeterminant.delta (Matrix.of G)).valuation-(minor G).valuation)) ∣
        localSteps G := by
  obtain ⟨G,units,_,d13,d14,k8,k9⟩ := full_collision_five_local
  have dv := val_exact d13 d14
  have kv := val_exact k8 k9
  refine ⟨G,dv,kv,?_⟩
  rw [dv,kv]
  exact (pow_dvd_pow _ (by decide : 2*(13-8) ≤ 18)).trans (common_steps units)

/-- The second model has the same gap depth and at least one more digit of
mixed-minor credit. The corresponding divisor also fits in the local steps. -/
theorem full_collision_smaller_fits :
    ∃ G : Grid R, (ThreeUnitDeterminant.delta (Matrix.of G)).valuation=13 ∧
      (3:R)^9 ∣ minor G ∧ (3:R)^(2*(13-9)) ∣ localSteps G := by
  obtain ⟨G,units,_,d13,d14,k9⟩ := full_collision_smaller_local
  exact ⟨G,val_exact d13 d14,k9,(pow_dvd_pow _ (by decide : 2*(13-9) ≤ 18)).trans (common_steps units)⟩

#print axioms full_collision_five_fits
#print axioms full_collision_smaller_fits

end

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
