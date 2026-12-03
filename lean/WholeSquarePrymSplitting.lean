import WholeSquarePrymCharacters
import SlopeQuarticReverseBranches

/-! Quadratic eigenspaces, the eleven rational factors, and degeneration of
the paired conics on the diagonal of slope space. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymSplitting
open SlopeQuarticReverse

abbrev QG := ZMod 2 × ZMod 2 × ZMod 2

def char (i : Fin 4) (x : QG) : ℤ :=
  let v : Fin 4 → ZMod 2 := ![x.1+x.2.1,x.1+x.2.2,x.2.1+x.2.2,x.1+x.2.1+x.2.2]
  if v i=0 then 1 else -1

theorem quadratic_orthogonal : ∀ (i j : Fin 4) (x : QG),
    (∑ y, char i y*char j (x-y)) = if i=j then 8*char i x else 0 := by decide +kernel

theorem complement_dimensions {u v w h : ℤ} (ub : 2≤u) (vb : 2≤v) (wb : 2≤w)
    (old : h≤4) : 0<8+u+v-h ∧ 0<8+u+v+w ∧
    5+(8+u+v)+(8+u+w)+(8+v+w)+(8+u+v+w)=37+3*(u+v+w) := by omega

theorem projected_independent {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℚ V] (v : I→V) (pr : I → V →ₗ[ℚ] V)
    (orth : ∀ i j, pr i (v j) = if i=j then v i else 0)
    (nz : ∀ i, v i≠0) : LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have m := congrArg (pr i) h
  rw [map_sum,map_zero] at m
  simp only [map_smul,orth,smul_ite,smul_zero] at m
  have z : g i • v i=0 := by simpa using m
  exact (smul_eq_zero.mp z).resolve_right (nz i)

def derivative {F : Type*} [CommRing F] (s k : F) :=
  6*(2-6*s+6*s^2)*k-12*s^3*k^2

theorem collision_linear {F : Type*} [CommRing F] (s t k : F) :
    D k (s+t)-D k s=t*derivative s k+t^2*
      (6*(-3+6*s)*k-18*s^2*k^2+t*(12*k-12*s*k^2)-3*t^2*k^2) := by
  unfold D derivative
  ring

theorem transverse_fiber (k : ℚ) : derivative (1/3) k=4/9*k*(9-k) ∧
    D 0 (1/3:ℚ)≠0 ∧ D 9 (1/3:ℚ)≠0 := by
  norm_num [D,derivative]
  ring

theorem pole_spacing {F : Type*} [Field F] {s t : F} (sn : s≠0) (st : s+t≠0) :
    1/(s+t)-1/s = -t/(s*(s+t)) := by field_simp; ring

/-- Four rational vertices on the unblown diagonal and one rational tail.
The three unramified sets have three edges each. -/
theorem toric_rank : (3+1+1:ℕ)=5 ∧ (3*3:ℕ)+1-(3+1+1)=5 ∧ (2+1-2:ℕ)=1 := by decide +kernel

#print axioms quadratic_orthogonal
#print axioms complement_dimensions
#print axioms projected_independent
#print axioms collision_linear
#print axioms transverse_fiber
#print axioms pole_spacing
#print axioms toric_rank
end OMA.SemiMagicCubes.WholeSquarePrymSplitting

