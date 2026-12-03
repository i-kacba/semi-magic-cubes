import WholeSquareBalancedPrimitive
import WholeSquareBalancedSubspace

/-! Primitive-grid lift over the finite menu of balanced score sextuples. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedGrid
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCyclicGrowth
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareIdentityHesse (evenKey oddKey TransversalFinite)
open WholeSquareProjectiveUniform (normalize)
open WholeSquareTwistMenuDescent (evenP oddP)
open WholeSquareBalancedPrimitive
open WholeSquareBalancedSubspace (PlaneCover bounded_strip)

local notation "coord" => WholeSquareBalancedPrimitive.star

private def profile (g : Grid ℤ) : Fin 6 → ℤ :=
  ![coord a g, coord b g, coord c g, coord x g, coord y g, coord z g]

private theorem keys {g : Grid ℤ} (hg : g ∈ candidates) :
    let f := fun i : Fin 6 => (profile g i : ℚ)/(profile g 0 : ℚ)
    evenKey g=(f 2,f 1) ∧ oddKey g=(f 4,f 3,f 5) := by
  obtain ⟨ea,eb,ec,ex,ey,ez⟩ := scale_six g
  have zn : (g 0 0 : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have gn : (common g : ℚ)≠0 := by exact_mod_cast (common_pos hg.1).ne'
  have kn : (coord a g : ℚ)≠0 := by exact_mod_cast (primitive_scores hg).kp.ne'
  have ratio (f : Grid ℤ → ℤ) (eq : f g=(common g : ℤ)*coord f g) :
      (((f g:ℚ)/(g 0 0 : ℚ)^3)/((a g:ℚ)/(g 0 0 : ℚ)^3))=(coord f g:ℚ)/(coord a g:ℚ) := by
    rw [eq,ea]; push_cast; field_simp [gn,zn,kn]
  have normE (i j k : Fin 3) : normalize g 0 i*normalize g 1 j*normalize g 2 k=
      ((g 0 i*g 1 j*g 2 k:ℤ):ℚ)/(g 0 0:ℚ)^3 := by
    dsimp [WholeSquareProjectiveUniform.normalize]; push_cast; field_simp [zn]
  have rc := ratio c ec
  rw [show c g=g 0 1*g 1 2*g 2 0 by dsimp [c,cycle,trGrid]; ring] at rc
  dsimp only [evenKey,oddKey,evenP,oddP]
  simp only [normE]
  refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    first | exact rc | exact ratio b eb | exact ratio x ex | exact ratio y ey | exact ratio z ez

/-- Only the previously described fixed-projective-sextuple Faltings input is used. -/
theorem finite_smaller_cycle (fibres : TransversalFinite) (N : ℤ) :
    {g ∈ candidates | small g≤N}.Finite := by
  let I := Set.Icc (1:ℤ) (2*N^2)
  let menus := {v : Fin 6 → ℤ | ∀ i, v i∈I}
  have fm : menus.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let fibre (v : Fin 6 → ℤ) :=
    let f := fun i : Fin 6 => (v i:ℚ)/(v 0:ℚ)
    {g ∈ candidates | evenKey g=(f 2,f 1) ∧ oddKey g=(f 4,f 3,f 5)}
  apply (fm.biUnion (fun v _ => (show (fibre v).Finite from fibres _ _))).subset
  rintro g ⟨hg,h⟩
  have s := primitive_scores hg
  have kp := s.kp
  have pk := s.kp'
  have pq := s.pq
  have qu := s.qu
  have uv := s.uv
  have vr := s.vr
  have up := ((kp.trans pk).trans_le pq).trans qu
  have cap := (WholeSquareHesseCusp.top_score s).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le h 2) (by decide : (0:ℤ)≤2))
  dsimp only [small,large] at kp pk pq qu uv vr cap
  have mem : profile g ∈ menus := by
    intro i
    fin_cases i
    · change 1 ≤ coord a g ∧ coord a g≤2*N^2; constructor <;> omega
    · change 1 ≤ coord b g ∧ coord b g≤2*N^2; constructor <;> omega
    · change 1 ≤ coord c g ∧ coord c g≤2*N^2; constructor <;> omega
    · change 1 ≤ coord x g ∧ coord x g≤2*N^2; constructor <;> omega
    · change 1 ≤ coord y g ∧ coord y g≤2*N^2; constructor <;> omega
    · change 1 ≤ coord z g ∧ coord z g≤2*N^2; constructor <;> omega
  exact Set.mem_iUnion₂.mpr ⟨_,mem,hg,keys hg⟩


def inStrip (g : Grid ℤ) (N : ℕ) := ∃ θ : ℝ, 1≤θ ∧ (small g:ℝ)≤θ^N ∧
  θ*(1+(large g:ℝ)-small g)^2*small g≤((min (coord x g) (coord y g):ℤ):ℝ)^3

theorem finite_strip (fibres : TransversalFinite) {α : ℝ}
    (ar : α^3=2) (a1 : 1≤α) (a2 : α≤2) (K : ℤ) {N : ℕ} (np : 0<N)
    (schmidt : ∀ k : ℤ, k∈Set.Icc 1 K → PlaneCover α k) :
    {g ∈ candidates | coord a g≤K ∧ large g≤2*small g ∧ inStrip g N}.Finite := by
  let I := Set.Icc (1:ℤ) K
  choose M hM using fun k : I => bounded_strip ar a1 a2
    (show 0<k.val by have z := k.property.1; omega) (schmidt _ k.property) np
  let slice (i : I) := {g ∈ candidates | small g≤M i}
  apply (Set.finite_iUnion (fun i : I => (show (slice i).Finite from finite_smaller_cycle fibres _))).subset
  rintro g ⟨hg,cap,near,θ,one,ht,prec⟩
  have st := primitive_scores hg
  have lo : 1 ≤ coord a g := by have z := st.kp; omega
  let i : I := ⟨_,lo,cap⟩
  exact Set.mem_iUnion.mpr ⟨i,hg,hM i θ st near one ht prec⟩

#print axioms finite_smaller_cycle
#print axioms finite_strip
end OMA.SemiMagicCubes.WholeSquareBalancedGrid
