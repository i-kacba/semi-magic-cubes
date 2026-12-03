import WholeSquareMixedCubicBandRatios
import WholeSquareTwoRectangleLines

/-! A finite menu of positive mixed cube classes on one complete band
implies finiteness of primitive sorted additive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBand

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareCanonicalFibres (FibreFinite rectangle_det)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquarePairedRectangleMenus (Perm rectangleIn crossRatio)
open WholeSquareTwoRectangleLines (finite_two_distinct)

def lo : I → I := ![1, 0, 0]
def hi : I → I := ![2, 2, 1]

def verticalGap (g : Grid ℤ) (i : I) : ℚ := (g (hi i) 0 : ℚ)^3 - (g (lo i) 0 : ℚ)^3
def horizontalGap (g : Grid ℤ) (j : I) : ℚ := (g 0 (hi j) : ℚ)^3 - (g 0 (lo j) : ℚ)^3
def mixed (g : Grid ℤ) (i j : I) : ℚ := verticalGap g i * horizontalGap g j
def InMenu (T : Set ℚ) (x : ℚ) : Prop := ∃ d ∈ T, raw d x

def HasBand (T : Set ℚ) (g : Grid ℤ) : Prop :=
  (∃ i : I, ∀ j : I, InMenu T (mixed g i j)) ∨
  (∃ j : I, ∀ i : I, InMenu T (mixed g i j))

def transpose (g : Grid ℤ) : Grid ℤ := fun i j => g j i

theorem mixed_transpose (g : Grid ℤ) (i j : I) : mixed (transpose g) i j = mixed g j i :=
  mul_comm _ _

private theorem transpose_mem {g : Grid ℤ} (hg : g ∈ candidates) : transpose g ∈ candidates :=
  ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩

private theorem ordered : ∀ i : I, lo i < hi i := by decide
private theorem permutations : ∀ i : I, ∃ p : Perm, p 0 = lo i ∧ p 1 = hi i ∧ p 2 = i := by decide

private def numerator (g : Grid ℤ) (i j : I) : ℚ := (g (lo i) (lo j) : ℚ) * g (hi i) (hi j)
private def denominator (g : Grid ℤ) (i j : I) : ℚ := (g (lo i) (hi j) : ℚ) * g (hi i) (lo j)
def ratio (g : Grid ℤ) (i j : I) : ℚ := numerator g i j / denominator g i j

private theorem pos {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) : 0 < (g i j : ℚ) := by
  exact_mod_cast hg.1.2.1 i j

theorem mixed_pos {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) : 0 < mixed g i j := by
  change 0 < ((g (hi i) 0 : ℚ)^3 - (g (lo i) 0 : ℚ)^3) *
    ((g 0 (hi j) : ℚ)^3 - (g 0 (lo j) : ℚ)^3)
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  exact mul_pos (sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ordered i))))
    (sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ordered j))))

theorem mixed_sum (g : Grid ℤ) (i : I) : mixed g i 2 + mixed g i 0 = mixed g i 1 := by
  change verticalGap g i * ((g 0 1 : ℚ)^3 - (g 0 0 : ℚ)^3) +
    verticalGap g i * ((g 0 2 : ℚ)^3 - (g 0 1 : ℚ)^3) =
    verticalGap g i * ((g 0 2 : ℚ)^3 - (g 0 0 : ℚ)^3)
  ring

private theorem determinant {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) :
    (denominator g i j)^3 - (numerator g i j)^3 = mixed g i j := by
  have add (p q : I) : (g p q : ℚ)^3 + (g 0 0 : ℚ)^3 = (g p 0 : ℚ)^3 + (g 0 q : ℚ)^3 := by
    exact_mod_cast hg.1.2.2.2.2 p q
  have rect : (g (hi i) (hi j) : ℚ)^3 + (g (lo i) (lo j) : ℚ)^3 =
      (g (hi i) (lo j) : ℚ)^3 + (g (lo i) (hi j) : ℚ)^3 := by
    linear_combination add (hi i) (hi j) + add (lo i) (lo j) -
      add (hi i) (lo j) - add (lo i) (hi j)
  have h : (g (lo i) (hi j) : ℚ)^3 - (g (lo i) (lo j) : ℚ)^3 = horizontalGap g j := by
    unfold horizontalGap
    linear_combination add (lo i) (hi j) - add (lo i) (lo j)
  have v : (g (hi i) (lo j) : ℚ)^3 - (g (lo i) (lo j) : ℚ)^3 = verticalGap g i := by
    unfold verticalGap
    linear_combination add (hi i) (lo j) - add (lo i) (lo j)
  unfold numerator denominator mixed
  rw [rectangle_det rect,h,v,mul_comm]

theorem ratio_range {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) :
    0 < ratio g i j ∧ ratio g i j < 1 := by
  have den : 0 < denominator g i j := mul_pos (pos hg _ _) (pos hg _ _)
  have det := determinant hg i j
  have powlt : (numerator g i j)^3 < (denominator g i j)^3 := by
    linarith only [det,mixed_pos hg i j]
  have lt := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp powlt
  exact ⟨div_pos (mul_pos (pos hg _ _) (pos hg _ _)) den,(div_lt_one den).mpr lt⟩

theorem ratio_cubic {g : Grid ℤ} (hg : g ∈ candidates) {d : ℚ} {i j : I}
    (h : raw d (mixed g i j)) : ∃ y : ℚ, 1 - (ratio g i j)^3 = d*y^3 := by
  obtain ⟨t,_,e⟩ := h
  have nz : denominator g i j ≠ 0 := (mul_pos (pos hg _ _) (pos hg _ _)).ne'
  refine ⟨t / denominator g i j,?_⟩
  calc
    1 - (ratio g i j)^3 =
        ((denominator g i j)^3 - (numerator g i j)^3)/(denominator g i j)^3 := by
      unfold ratio
      rw [div_pow]
      field_simp [nz]
    _ = _ := by rw [determinant hg i j,e,div_pow,mul_div_assoc]

theorem ratio_mul {g : Grid ℤ} (hg : g ∈ candidates) (i : I) :
    ratio g i 2 * ratio g i 0 = ratio g i 1 := by
  let a := lo i
  let b := hi i
  change ((g a 0 : ℚ)*g b 1/((g a 1 : ℚ)*g b 0)) *
    ((g a 1 : ℚ)*g b 2/((g a 2 : ℚ)*g b 1)) = (g a 0 : ℚ)*g b 2/((g a 2 : ℚ)*g b 0)
  field_simp [(pos hg a 1).ne',(pos hg a 2).ne',(pos hg b 0).ne',(pos hg b 1).ne']

theorem rectangle_hit {T : Set ℚ} {g : Grid ℤ} (hg : g ∈ candidates) {i j : I}
    (hit : ratio g i j ∈ T) : rectangleIn T g i j := by
  obtain ⟨ρ,ha,hb,hr⟩ := permutations i
  obtain ⟨κ,hc,hd,hs⟩ := permutations j
  refine ⟨ρ,κ,hr,hs,ratio g i j,⟨hit,ratio_range hg i j⟩,Or.inl ?_⟩
  simp only [crossRatio,ha,hb,hc,hd,ratio,numerator,denominator]

/-- Every complete band drawn from the coefficient menu contributes two
distinct marked rectangles, on either axis. -/
theorem finite_bands (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (positive : ∀ d ∈ T, 0 < d) :
    {g ∈ candidates | HasBand T g}.Finite := by
  let codes := {d : Ratios | (∀ j, d j ∈ T) ∧ ∃ k, ∀ l, l ≠ k → ¬ raw (d k) (d l)}
  have fc : codes.Finite := (Set.Finite.pi' fun _ : I => ft).subset fun _ hd => hd.1
  let U := ⋃ d ∈ codes, ⋃ j : I, (fun r : Ratios => r j) '' incidence d
  have fu : U.Finite := by
    apply fc.biUnion
    intro d hd
    obtain ⟨k,hk⟩ := hd.2
    exact Set.finite_iUnion fun j =>
      (finite_incidence C F (fun l => positive _ (hd.1 l)) hk).image _
  have row : {g ∈ candidates | ∃ i : I, ∀ j : I, InMenu T (mixed g i j)}.Finite := by
    apply (finite_two_distinct RF SF fu).subset
    rintro g ⟨hg,i,hit⟩
    change ∀ j, ∃ d ∈ T, raw d (mixed g i j) at hit
    choose d dm dr using hit
    have hc : d ∈ codes := ⟨dm,isolated_class (mixed_pos hg i) (mixed_sum g i) dr⟩
    have hi : ratio g i ∈ incidence d :=
      ⟨fun j => ⟨(ratio_range hg i j).1,(ratio_range hg i j).2,ratio_cubic hg (dr j)⟩,ratio_mul hg i⟩
    have mark (j : I) : rectangleIn U g i j :=
      rectangle_hit hg (Set.mem_iUnion₂.mpr ⟨d,hc,Set.mem_iUnion.mpr ⟨j,ratio g i,hi,rfl⟩⟩)
    exact ⟨hg,(i,0),(i,1),fun e => (by decide : (0:I) ≠ 1) (congrArg Prod.snd e),mark 0,mark 1⟩
  apply (row.union (row.image transpose)).subset
  rintro g ⟨hg,h|⟨j,h⟩⟩
  · exact Or.inl ⟨hg,h⟩
  · exact Or.inr ⟨transpose g,⟨transpose_mem hg,j,fun i => (mixed_transpose g j i).symm ▸ h i⟩,rfl⟩

theorem finite_iff_band_menu (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) (S : Set (Grid ℤ)) (sub : S ⊆ candidates) :
    S.Finite ↔ ∃ T : Set ℚ, T.Finite ∧ (∀ d ∈ T, 0 < d) ∧ ∀ g ∈ S, HasBand T g := by
  constructor
  · intro finite
    let T := ⋃ j : I, (fun g : Grid ℤ => mixed g 0 j) '' S
    refine ⟨T,Set.finite_iUnion fun j => finite.image _,?_,?_⟩
    · rintro d hd
      obtain ⟨j,g,hg,rfl⟩ := Set.mem_iUnion.mp hd
      exact mixed_pos (sub hg) 0 j
    · intro g hg
      exact Or.inl ⟨0,fun j => ⟨mixed g 0 j,Set.mem_iUnion.mpr ⟨j,g,hg,rfl⟩,
        1,one_ne_zero,by ring⟩⟩
  · rintro ⟨T,ft,positive,all⟩
    exact (finite_bands C F RF SF ft positive).subset fun g hg => ⟨sub hg,all g hg⟩

theorem absolute_gap_iff_band_menu (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) :
    (∃ B : ℤ, ∀ g ∈ candidates, ∃ H, Axial g H ∧ H ≤ B) ↔
      ∃ T : Set ℚ, T.Finite ∧ (∀ d ∈ T, 0 < d) ∧ ∀ g ∈ candidates, HasBand T g := by
  rw [← finite_iff_bounded_gap]
  exact finite_iff_band_menu C F RF SF candidates Set.Subset.rfl

#print axioms mixed_pos
#print axioms mixed_sum
#print axioms ratio_range
#print axioms ratio_cubic
#print axioms ratio_mul
#print axioms rectangle_hit
#print axioms finite_bands
#print axioms finite_iff_band_menu
#print axioms absolute_gap_iff_band_menu

end OMA.SemiMagicCubes.WholeSquareMixedCubicBand
