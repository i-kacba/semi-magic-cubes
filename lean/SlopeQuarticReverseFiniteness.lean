import SlopeQuarticReverseBranches
import WholeSquareProjectiveUniform

/-! Conditional kernel reduction from the genus-two rational-point theorem
to finiteness of primitive grids with bounded horizontal or vertical slopes. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

open ResearchClaims RowSlopeSquare SlopeQuarticFibers
open WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

def slope (g : Grid ℚ) (i : Fin 3) : ℚ := (g i 1-g i 0)/(g i 2-g i 0)
def gap (g : Grid ℚ) (j : Fin 3) : ℚ := g 0 j^3-g 0 0^3
def ratio (g : Grid ℚ) : ℚ := gap g 2/gap g 1

theorem rowgap {g : Grid ℚ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j^3-g i 0^3=gap g j := by unfold gap; linarith only [hg.2.2.2.2 i j]

theorem gap_pos {g : Grid ℚ} (hg : SortedRootGrid g) {j : Fin 3} (hj : 0<j) :
    0<gap g j := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (hg.2.2.1 0 hj))

theorem slope_range {g : Grid ℚ} (hg : SortedRootGrid g) (i : Fin 3) :
    0<slope g i ∧ slope g i<1 := by
  have a := hg.2.2.1 i (by decide : (0:Fin 3)<1)
  have b := hg.2.2.1 i (by decide : (1:Fin 3)<2)
  unfold slope
  exact ⟨div_pos (sub_pos.mpr a) (sub_pos.mpr (a.trans b)),
    (div_lt_one (sub_pos.mpr (a.trans b))).mpr (by linarith)⟩

theorem positive_row {g : Grid ℚ} (hg : SortedRootGrid g) (i : Fin 3) :
    HasRow (gap g 1) (gap g 1*ratio g) (slope g i) 1 := by
  have w : 0<g i 2-g i 0 := sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<2))
  have eq : gap g 1*ratio g=gap g 2 := by
    rw [ratio,mul_div_cancel₀ _ (gap_pos hg (by decide : (0:Fin 3)<1)).ne']
  refine ⟨g i 0,g i 2-g i 0,hg.2.1 i 0,w,?_,?_⟩
  · rw [slope,div_mul_cancel₀ _ w.ne',add_sub_cancel]
    linarith only [rowgap hg i 1]
  · rw [one_mul,add_sub_cancel,eq]
    linarith only [rowgap hg i 2]

theorem slopes_injective {g : Grid ℚ} (hg : SortedRootGrid g) : Function.Injective (slope g) := by
  intro i j e
  have x := root_slope_injective (hg.2.1 i 0) (hg.2.2.1 i (by decide : (0:Fin 3)<1))
    (hg.2.2.1 i (by decide : (1:Fin 3)<2)) (hg.2.1 j 0)
    (hg.2.2.1 j (by decide : (0:Fin 3)<1)) (hg.2.2.1 j (by decide : (1:Fin 3)<2))
    ((rowgap hg i 1).trans (rowgap hg j 1).symm)
    ((rowgap hg i 2).trans (rowgap hg j 2).symm) e
  exact (hg.2.2.2.1 0).injective x.1

theorem ordinates {g : Grid ℚ} (hg : SortedRootGrid g) (i : Fin 3) :
    ∃ y : ℚ, OnBranch (ratio g) (slope g i) y := by
  obtain ⟨y,_,p,_,_⟩ := (row_iff_quartic (gap_pos hg (by decide : (0:Fin 3)<1))
    (slope_range hg i).1 (slope_range hg i).2).mp (positive_row hg i)
  exact ⟨y,p⟩

theorem normalized_unique {g h : Grid ℚ} (hg : g ∈ normalized) (hh : h ∈ normalized)
    (qs : slope g=slope h) (rs : ratio g=ratio h) : g=h := by
  have gp := gap_pos hg.1 (by decide : (0:Fin 3)<1)
  have hp := gap_pos hh.1 (by decide : (0:Fin 3)<1)
  have row := positive_row hg.1 0
  rw [qs,rs] at row
  obtain ⟨y,d,py,dp,ed⟩ :=
    (row_iff_quartic gp (slope_range hh.1 0).1 (slope_range hh.1 0).2).mp row
  obtain ⟨z,f,pz,fp,ef⟩ :=
    (row_iff_quartic hp (slope_range hh.1 0).1 (slope_range hh.1 0).2).mp (positive_row hh.1 0)
  rw [← ordinate_unique py pz] at ef
  let c := d/f
  have cp : 0<c := div_pos dp fp
  have H : gap g 1=c^3*gap h 1 := by
    rw [← ed,← ef]
    dsimp [c]
    rw [div_pow]; field_simp [fp.ne']
  have K : gap g 2=c^3*gap h 2 := by
    have a : gap g 1*ratio g=gap g 2 := by rw [ratio,mul_div_cancel₀ _ gp.ne']
    have b : gap h 1*ratio h=gap h 2 := by rw [ratio,mul_div_cancel₀ _ hp.ne']
    rw [← a,← b,H,rs,mul_assoc]
  have rows (i : Fin 3) :
      g i 0=c*h i 0 ∧ g i 1=c*h i 1 ∧ g i 2=c*h i 2 := by
    have g1 := hg.1.2.2.1 i (by decide : (0:Fin 3)<1)
    have g2 := hg.1.2.2.1 i (by decide : (1:Fin 3)<2)
    have h1 := mul_lt_mul_of_pos_left (hh.1.2.2.1 i (by decide : (0:Fin 3)<1)) cp
    have h2 := mul_lt_mul_of_pos_left (hh.1.2.2.1 i (by decide : (1:Fin 3)<2)) cp
    refine root_slope_injective (hg.1.2.1 i 0) g1 g2 (mul_pos cp (hh.1.2.1 i 0))
      h1 h2 ?_ ?_ ?_
    · rw [mul_pow,mul_pow,← mul_sub,rowgap hg.1 i 1,rowgap hh.1 i 1,H]
    · rw [mul_pow,mul_pow,← mul_sub,rowgap hg.1 i 2,rowgap hh.1 i 2,K]
    · have e := congrFun qs i
      unfold slope at e
      rw [← mul_sub,← mul_sub,mul_div_mul_left _ _ cp.ne']
      exact e
  have c1 : c=1 := by have e := (rows 0).1; rw [hg.2,hh.2,mul_one] at e; exact e.symm
  funext i j
  have e := rows i
  simp only [c1,one_mul] at e
  fin_cases j
  · exact e.1
  · exact e.2.1
  · exact e.2.2

def squareRatios (q : Fin 3 → ℚ) : Set ℚ :=
  {k | ∃ y : ℚ, y^2 = ∏ i, D k (q i)}

theorem product_square {g : Grid ℚ} (hg : SortedRootGrid g) : ratio g ∈ squareRatios (slope g) := by
  choose y hy using ordinates hg
  refine ⟨∏ i, y i,?_⟩
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (hy i).2.2.2.2.2.1.trans (disc_eq _ _)

/-- External input, supplied by Faltings on the squarefree product sextic
of a triple with a nonempty common positive row window. -/
def SexticFiniteness : Prop :=
  ∀ q : Fin 3 → ℚ, Function.Injective q → (∀ i, 0<q i ∧ q i<1) →
    (∃ k : ℚ, ∀ i, 1<k*q i ∧ k*(q i)^3<1) → (squareRatios q).Finite

theorem fixed_slopes_finite (F : SexticFiniteness) (q : Fin 3 → ℚ) :
    {g ∈ normalized | slope g=q}.Finite := by
  by_cases used : ( {g ∈ normalized | slope g=q} : Set (Grid ℚ)).Nonempty
  · obtain ⟨g,hg,e⟩ := used
    have ws : ∃ k : ℚ, ∀ i, 1<k*q i ∧ k*(q i)^3<1 := by
      rw [←e]
      exact ⟨ratio g,fun i => let ⟨_,h⟩ := ordinates hg.1 i; ⟨h.2.2.1,h.2.2.2.1⟩⟩
    have fin := F q (e ▸ slopes_injective hg.1) (e ▸ slope_range hg.1) ws
    apply Set.Finite.of_injOn (f := ratio) (ht := fin)
    · rintro h ⟨hh,rfl⟩; exact product_square hh.1
    · rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ eq
      exact normalized_unique ha hb (ea.trans eb.symm) eq
  · rw [Set.not_nonempty_iff_eq_empty.mp used]
    exact Set.finite_empty

theorem slope_menu_finite (F : SexticFiniteness) {S : Set ℚ} (fin : S.Finite) :
    {g ∈ normalized | ∀ i, slope g i ∈ S}.Finite := by
  have qs : {q : Fin 3 → ℚ | ∀ i, q i ∈ S}.Finite := Set.Finite.pi' fun _ => fin
  apply (qs.biUnion fun q _ => fixed_slopes_finite F q).subset
  rintro g ⟨hg,sm⟩
  exact Set.mem_iUnion₂.mpr ⟨slope g,sm,hg,rfl⟩

def smallSlopes (B : ℕ) : Set ℚ := {q | 0<q ∧ q<1 ∧ q.den≤B}

theorem small_slopes_finite (B : ℕ) : (smallSlopes B).Finite := by
  apply Set.Finite.of_injOn (f := fun q : ℚ => (q.num,q.den))
    (ht := (Set.finite_Icc (0:ℤ) (B:ℤ)).prod (Set.finite_Icc (0:ℕ) B))
  · rintro q ⟨p,h,b⟩
    have dn : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
    have n : q.num<q.den := by
      have h' := (div_lt_one dn).mp (by rwa [Rat.num_div_den])
      exact_mod_cast h'
    exact ⟨⟨(Rat.num_pos.mpr p).le,n.le.trans (by exact_mod_cast b)⟩,⟨Nat.zero_le _,b⟩⟩
  · rintro a _ b _ eq
    simp only [Prod.mk.injEq] at eq
    rw [← Rat.num_div_den a,← Rat.num_div_den b,eq.1,eq.2]

def bounded (B : ℕ) : Set (Grid ℤ) := {g ∈ candidates |
  (∀ i, (slope (normalize g) i).den≤B) ∨ (∀ i, (slope (tr (normalize g)) i).den≤B)}

theorem ordinary_slopes {g : Grid ℤ} (hg : g ∈ candidates) :
    slope (normalize g)=slope (fun i j => (g i j : ℚ)) ∧
    slope (tr (normalize g))=slope (fun i j => (g j i : ℚ)) := by
  have nz : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  constructor <;> funext i <;>
    simp only [slope,tr,WholeSquareProjectiveUniform.normalize,← sub_div,div_div_div_cancel_right₀ nz]

theorem bounded_finite (F : SexticFiniteness) (B : ℕ) : (bounded B).Finite := by
  let A := {g ∈ normalized | ∀ i, slope g i ∈ smallSlopes B}
  have af : A.Finite := slope_menu_finite F (small_slopes_finite B)
  have both : (A ∪ tr '' A).Finite := af.union (af.image tr)
  apply Set.Finite.of_injOn (f := normalize) (ht := both)
  · rintro g ⟨hg,h|h⟩
    · exact Or.inl ⟨normalize_mem hg,fun i => ⟨(slope_range (normalize_mem hg).1 i).1,
        (slope_range (normalize_mem hg).1 i).2,h i⟩⟩
    · have ht := tr_normalized (normalize_mem hg)
      exact Or.inr ⟨tr (normalize g),⟨ht,fun i => ⟨(slope_range ht.1 i).1,
        (slope_range ht.1 i).2,h i⟩⟩,rfl⟩
  · exact normalize_inj.mono (fun _ hg => hg.1)

theorem bounded_iff_finite (F : SexticFiniteness) :
    candidates.Finite ↔ ∃ B, candidates ⊆ bounded B := by
  constructor
  · intro f
    let M := (⋃ i : Fin 3, (fun g : Grid ℤ => (slope (normalize g) i).den) '' candidates)
    have fin : M.Finite := Set.finite_iUnion fun i => f.image _
    obtain ⟨B,hB⟩ := fin.bddAbove
    exact ⟨B,fun g hg => ⟨hg,Or.inl (fun i => hB (Set.mem_iUnion.mpr ⟨i,g,hg,rfl⟩))⟩⟩
  · rintro ⟨B,hB⟩; exact (bounded_finite F B).subset hB

#print axioms slope_range
#print axioms slopes_injective
#print axioms normalized_unique
#print axioms product_square
#print axioms fixed_slopes_finite
#print axioms slope_menu_finite
#print axioms small_slopes_finite
#print axioms ordinary_slopes
#print axioms bounded_finite
#print axioms bounded_iff_finite

end OMA.SemiMagicCubes.SlopeQuarticReverse

