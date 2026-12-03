import WholeSquareSelmerGlue
import WholeSquareSelmerTheta

/-! A rank defect forced at unbounded depth has a different logical strength
from any one finite Selmer congruence. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerDepth

/-- In a free integral summand, a primitive coefficient at level l^n
forces a nonzero coordinate to have size at least that level. -/
theorem coordinate_depth {n a x y d : ℤ}
    (cop : IsCoprime a n) (eq : a*(d*x)=n*y) (dx : d*x≠0) :
    n.natAbs≤(d*x).natAbs := by
  obtain ⟨u,v,bez⟩ := cop
  have div : n ∣ d*x := ⟨u*y+v*(d*x),by linear_combination -(d*x)*bez+u*eq⟩
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr dx) (Int.natAbs_dvd_natAbs.mpr div)

/-- One common bound works for the one chosen nonzero coordinate of each
projected mark. This is the finite-index loss in clearing the projectors. -/
theorem deep_defect {I : Type*} [Fintype I] (x : I → ℤ) {d : ℤ} (dn : d≠0)
    (arbitrarily : ∀ bound : ℕ, ∃ (i : I) (a n y : ℤ),
      bound<n.natAbs ∧ IsCoprime a n ∧ a*(d*x i)=n*y) : ∃ i, x i=0 := by
  classical
  by_contra! h
  obtain ⟨i,a,n,y,big,cop,eq⟩ := arbitrarily (∑ i, (d*x i).natAbs)
  have dn' := mul_ne_zero dn (h i)
  have ez := coordinate_depth cop eq dn'
  have small := Finset.single_le_sum (f:=fun i => (d*x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Exact rational lattice example. All seven classes can vanish modulo n
with a nontorsion mark in each orthogonal coordinate. -/
theorem neutral_all {n : ℤ} (nz : n≠0) :
    let v := fun i : Fin 7 => fun j : Fin 7 => if i=j then n else 0
    (∀ i, ∃ t : Fin 7 → ℤ, v i=n • t) ∧
    (∀ a : Fin 7 → ℤ, (∑ i, a i • v i)=0 → ∀ i, a i=0) := by
  dsimp only
  constructor
  · intro i
    refine ⟨fun j => if i=j then 1 else 0,?_⟩
    funext j
    by_cases h : i=j <;> simp [h]
  · intro a h i
    have e := congrFun h i
    simp [Finset.sum_apply] at e
    exact e.resolve_right nz

#print axioms coordinate_depth
#print axioms deep_defect
#print axioms neutral_all
end OMA.SemiMagicCubes.WholeSquareSelmerDepth
