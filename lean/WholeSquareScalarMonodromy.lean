import WholeSquareVandermondeDirection
import WholeSquareDirectionAxial

/-! Two transverse disjoint mixed collisions on every nonzero
ratio surface and their effect on a character of the nine-root cover. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarMonodromy
open WholeSquareVandermondeDirection (alt)
abbrev I := Fin 3

/-- Column marks 0,1,infinity and row marks x,y,z. -/
def evenV (x y z : ℚ) := alt (x*(y-1)) ((x-1)*z) (y*(z-1))
def oddV (x y z : ℚ) := alt (x*(z-1)) ((x-1)*y) ((y-1)*z)
def equation (R a b c : ℚ) := oddV a (1+b) c - R*evenV a (1+b) c

theorem equal_factor (x y z : ℚ) :
    oddV x y z-evenV x y z= -alt x y z*(2*x*y*z-(x*y+x*z+y*z)-(x+y+z)+2) := by
  dsimp [oddV,evenV,alt]; ring

theorem norm_circle {K : Type*} [Field K] {ω : K} (eq : ω^2+ω+1=0) (x y z : K) :
    (x+ω)*(y+ω)*(z+ω)+(x-1-ω)*(y-1-ω)*(z-1-ω)=
      2*x*y*z-(x*y+x*z+y*z)-(x+y+z)+2 := by
  linear_combination (2*x+2*y+2*z-3)*eq

theorem harmonic_chart (R c : ℚ) : equation R 0 0 c= -R*c*(1-c)*(1-2*c) := by
  dsimp [equation,oddV,evenV,alt]; ring

theorem transverse (R h : ℚ) :
    equation R 0 0 (1/2+h)=R*h/2-2*R*h^3 := by rw [harmonic_chart]; ring

theorem disjoint_or_star {α : Type*} [Zero α] (w : I → I → α)
    (some : ∃ i j,w i j≠0) :
    (∃ i j k l,i≠k ∧ j≠l ∧ w i j≠0 ∧ w k l≠0) ∨
    (∃ i,∀ k l,k≠i → w k l=0) ∨ (∃ j,∀ k l,l≠j → w k l=0) := by
  classical
  by_cases pair : ∃ i j k l,i≠k ∧ j≠l ∧ w i j≠0 ∧ w k l≠0
  · exact Or.inl pair
  right
  obtain ⟨i,j,z⟩ := some
  by_cases row : ∀ k l,k≠i → w k l=0
  · exact Or.inl ⟨i,row⟩
  push Not at row
  obtain ⟨k,l,ki,kn⟩ := row
  have lj : l=j := by
    by_contra ne
    exact pair ⟨k,l,i,j,ki,ne,kn,z⟩
  subst l
  right
  refine ⟨j,?_⟩
  intro a b bj
  by_contra bn
  by_cases ai : a=i
  · subst a
    exact pair ⟨k,j,i,b,ki,bj.symm,kn,bn⟩
  · exact pair ⟨a,b,i,j,ai,bj,bn,z⟩

/-- Removing the scalar from two local monodromies leaves operators
with disjoint support, so their two differences have zero product. -/
theorem disjoint_monodromy {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T U : M →ₗ[K] M) (a b : K) (an : a≠1) (bn : b≠1)
    (disjoint : ∀ x : M,U (T x-a • x)=b • (T x-a • x))
    {x : M} (fixedT : T x=x) (fixedU : U x=x) : x=0 := by
  have h := disjoint x
  rw [fixedT,map_sub,map_smul,fixedU] at h
  have ha : x-a • x=(1-a) • x := by rw [sub_smul,one_smul]
  rw [ha] at h
  have hb : (1-b) • ((1-a) • x)=0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    exact h
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr bn.symm))).resolve_left
    (sub_ne_zero.mpr an.symm)

theorem scalar_fixed {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {a : K} (n : a≠1) {x : M} (h : a • x=x) : x=0 := by
  have z : (a-1) • x=0 := by rw [sub_smul,one_smul,h,sub_self]
  exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr n)

#print axioms equal_factor
#print axioms norm_circle
#print axioms harmonic_chart
#print axioms transverse
#print axioms disjoint_or_star
#print axioms disjoint_monodromy
#print axioms scalar_fixed
end OMA.SemiMagicCubes.WholeSquareScalarMonodromy
