import WholeSquareRectangleDefectOverlap
import WholeSquareSixShiftShared

/-! Reconstruction and finiteness from two proportions on a single band. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoBandProportions

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range rectangle_hit transpose)
open WholeSquareRectangleDefectLedger (proportion defect height)
open WholeSquareSixShiftShared (ratio_transpose transposed)

private theorem short_cubes {r s : ℚ} (r0 : 0<r) (r1 : r<1) (s0 : 0<s) (s1 : s<1) :
    let x := (1-r^3)/(1-(r*s)^3)
    let y := (1-s^3)/(1-(r*s)^3)
    r^3=(1-x)/y ∧ s^3=(1-y)/x := by
  dsimp only
  have rn := (sub_pos.mpr (pow_lt_one₀ r0.le r1 (by decide : (3:ℕ)≠0))).ne'
  have sn := (sub_pos.mpr (pow_lt_one₀ s0.le s1 (by decide : (3:ℕ)≠0))).ne'
  have pn := (sub_pos.mpr (pow_lt_one₀ (mul_pos r0 s0).le ((mul_lt_mul_of_pos_right r1 s0).trans_le (by simpa using s1.le : 1*s ≤ 1)) (by decide : (3:ℕ)≠0))).ne'
  rw [mul_pow] at pn ⊢
  constructor
  · apply (eq_div_iff (div_ne_zero sn pn)).mpr
    rw [←mul_div_assoc,eq_sub_iff_add_eq,←add_div,div_eq_iff pn,one_mul]
    ring
  · apply (eq_div_iff (div_ne_zero rn pn)).mpr
    rw [←mul_div_assoc,eq_sub_iff_add_eq,←add_div,div_eq_iff pn,one_mul]
    ring

def comparison (g : Grid ℤ) (i j : Fin 3) : ℚ := proportion g (i,j) (i,1)

theorem row_cubes {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) :
    ratio g i 2 ^3=(1-comparison g i 2)/comparison g i 0 ∧
    ratio g i 0 ^3=(1-comparison g i 0)/comparison g i 2 := by
  obtain ⟨r0,r1⟩ := ratio_range hg i 2
  obtain ⟨s0,s1⟩ := ratio_range hg i 0
  simpa only [comparison,proportion,defect,←ratio_mul hg] using short_cubes r0 r1 s0 s1

def Hits (T : Set ℚ) (g : Grid ℤ) : Prop :=
  (∃ i, comparison g i 2∈T ∧ comparison g i 0∈T) ∨
  (∃ i, comparison (transpose g) i 2∈T ∧ comparison (transpose g) i 0∈T)

theorem finite_hits (curves : WholeSquareCanonicalFibres.FibreFinite)
    (sh : WholeSquareProjectiveUniform.ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) :
    {g ∈ candidates | Hits T g}.Finite := by
  let values := (fun z : ℚ × ℚ => (1-z.1)/z.2) '' (T ×ˢ T)
  let roots := (fun x : ℚ => x^3) ⁻¹' values
  have f : roots.Finite := ((ft.prod ft).image _).preimage
    (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn
  have pair {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3)
      (x : comparison g i 2∈T) (y : comparison g i 0∈T) :
      ratio g i 2∈roots ∧ ratio g i 0∈roots := by
    obtain ⟨a,b⟩ := row_cubes hg i
    exact ⟨⟨(_, _),⟨x,y⟩,a.symm⟩,⟨(_, _),⟨y,x⟩,b.symm⟩⟩
  apply (WholeSquareTwoRectangleLines.finite_two_distinct curves sh f).subset
  rintro g ⟨hg,⟨i,x,y⟩|⟨i,x,y⟩⟩
  · obtain ⟨a,b⟩ := pair hg i x y
    refine ⟨hg,(i,2),(i,0),?_,rectangle_hit hg a,rectangle_hit hg b⟩
    exact fun eq => (by decide : (2:Fin 3)≠0) (congrArg Prod.snd eq)
  · obtain ⟨a,b⟩ := pair (transposed hg) i x y
    rw [ratio_transpose] at a b
    refine ⟨hg,(2,i),(0,i),?_,rectangle_hit hg a,rectangle_hit hg b⟩
    exact fun eq => (by decide : (2:Fin 3)≠0) (congrArg Prod.fst eq)

theorem absolute_gap_iff (curves : WholeSquareCanonicalFibres.FibreFinite)
    (sh : WholeSquareProjectiveUniform.ShiftFiniteness) :
    (∃ B : ℤ, ∀ g∈candidates, ∃ H, Axial g H ∧ H≤B) ↔
      ∃ T : Set ℚ, T.Finite ∧ ∀ g∈candidates, Hits T g := by
  rw [←finite_iff_bounded_gap]
  constructor
  · intro f
    let x (g : Grid ℤ) := comparison g 0 2
    let y (g : Grid ℤ) := comparison g 0 0
    refine ⟨x '' candidates ∪ y '' candidates,(f.image _).union (f.image _),?_⟩
    intro g hg
    exact Or.inl ⟨0,Or.inl ⟨g,hg,rfl⟩,Or.inr ⟨g,hg,rfl⟩⟩
  · rintro ⟨T,ft,all⟩
    exact (finite_hits curves sh ft).subset fun g hg => ⟨hg,all g hg⟩

#print axioms row_cubes
#print axioms finite_hits
#print axioms absolute_gap_iff
end OMA.SemiMagicCubes.WholeSquareTwoBandProportions
