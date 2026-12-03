import WholeSquareFiveMixedClasses
import WholeSquareMixedPhaseInvariant

/-! The cubic class of the six-gap product completes any transversal
with two marked entries. Combine this with the rectangle completion. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicTransversals

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi mixed verticalGap horizontalGap InMenu HasBand
  SplitCover SexticFiniteness)
open WholeSquareMixedCubicMarks (I Flags count reach band menu menu_finite represented reach_represents)
open WholeSquareMixedCubicGrid (marked)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareMixedCubicBlock (EllipticCosetPairing)

def delta (g : Grid ℤ) : ℚ := (∏ i, verticalGap g i) * ∏ j, horizontalGap g j

theorem delta_eq (g : Grid ℤ) : delta g = (SixGaps.gapProduct g : ℚ) := by
  simp only [delta,SixGaps.gapProduct,Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose]
  push_cast
  dsimp [verticalGap,horizontalGap,lo,hi,indexPair]
  ring

open WholeSquareHessePhaseResultant (evenScore oddScore evenPerm oddPerm sym2)
open WholeSquareProjectiveTransversalFiniteness (transversalContent projectiveCoordinate content_dvd)
open WholeSquareMixedPhaseInvariant (invariant)

/-- The six-gap identity for the actual primitive grid has no extra
normalization assumption. -/
theorem gap_score_identity {g : Grid ℤ} (hg : g∈candidates) :
    SixGaps.gapProduct g=(transversalContent g:ℤ)^6*invariant (evenScore g) (oddScore g) := by
  let H : ℤ := transversalContent g
  have scale (σ : Equiv.Perm I) : H*projectiveCoordinate g σ=WholeSquareCanonicalPrimitive.transProd g σ := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (content_dvd _ _)
  have scaled (a b : I → ℤ) :
      H^6*invariant a b=invariant (fun i => H*a i) (fun i => H*b i) := by
    unfold invariant sym2
    ring
  change _=H^6*invariant _ _
  rw [scaled]
  simp only [invariant,sym2,evenScore,oddScore,scale]
  change _=((g 0 0*g 1 1*g 2 2)^3*(g 0 1*g 1 2*g 2 0)^3+
    (g 0 0*g 1 1*g 2 2)^3*(g 0 2*g 1 0*g 2 1)^3+
    (g 0 1*g 1 2*g 2 0)^3*(g 0 2*g 1 0*g 2 1)^3)-
    ((g 0 0*g 1 2*g 2 1)^3*(g 0 1*g 1 0*g 2 2)^3+
    (g 0 0*g 1 2*g 2 1)^3*(g 0 2*g 1 1*g 2 0)^3+
    (g 0 1*g 1 0*g 2 2)^3*(g 0 2*g 1 1*g 2 0)^3)
  have cell (i j : I) : (g i j)^3=(g i 0)^3+(g 0 j)^3-(g 0 0)^3 := by
    linarith only [hg.1.2.2.2.2 i j]
  simp only [SixGaps.gapProduct,Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose,mul_pow]
  dsimp [indexPair]
  rw [cell 1 1,cell 1 2,cell 2 1,cell 2 2]
  ring

theorem score_rep {D : Set ℚ} {g : Grid ℤ} (hg : g∈candidates)
    (h : InMenu D ((invariant (evenScore g) (oddScore g) : ℤ) : ℚ)) :
    InMenu D (delta g) := by
  obtain ⟨d,hd,z,zn,ez⟩ := h
  have hp := WholeSquareProjectiveTransversalFiniteness.content_pos hg.1.2.1
  have hn : (transversalContent g:ℚ)≠0 := by exact_mod_cast hp.ne'
  refine ⟨d,hd,(transversalContent g:ℚ)^2*z,mul_ne_zero (pow_ne_zero _ hn) zn,?_⟩
  rw [delta_eq,gap_score_identity hg]
  push_cast
  rw [ez]
  ring

def complete (f : Flags) (i j : I) : Bool :=
  f i j || (f (lo i) (lo j) && f (hi i) (hi j)) ||
    (f (lo i) (hi j) && f (hi i) (lo j))

def collinearPair (f : Flags) : Prop :=
  (∃ i : I, ∃ j k : I, j≠k ∧ f i j=true ∧ f i k=true) ∨
    ∃ j : I, ∃ i k : I, i≠k ∧ f i j=true ∧ f k j=true

private abbrev Triple := Bool × Bool × Bool
private def row (t : Triple) : I → Bool := ![t.1,t.2.1,t.2.2]
private def table (a b c : Triple) : Flags := ![row a,row b,row c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables : ∀ a b c : Triple, let f := table a b c
    3≤count f → (4≤count f ∨ collinearPair f) → band f ∨ 5≤count (complete (reach f)) := by
  unfold collinearPair band
  decide +kernel

/-- Three marks sharing at least one row or column, or any four marks. -/
theorem placement (f : Flags) (n : 3≤count f) (p : 4≤count f ∨ collinearPair f) :
    band f ∨ 5≤count (complete (reach f)) := by
  let t (i : I) : Triple := (f i 0,f i 1,f i 2)
  have e : table (t 0) (t 1) (t 2)=f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [e] using tables (t 0) (t 1) (t 2) (e ▸ n) (e ▸ p)

theorem matching_fixed (σ : Equiv.Perm I) :
    let f : Flags := fun i j => decide (σ i=j)
    complete (reach f)=f ∧ count f=3 ∧ ¬band f := by
  revert σ
  unfold band
  decide +kernel

private def permutation (k : Fin 6) : Equiv.Perm I :=
  ![1,Equiv.addRight 1,Equiv.addRight 2,Equiv.swap 0 1,Equiv.swap 1 2,Equiv.swap 0 2] k

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem match_tables : ∀ a b c : Triple, let f := table a b c
    count f=3 → ¬collinearPair f → ∃ k : Fin 6, ∀ i j, f i j=decide (permutation k i=j) := by
  unfold collinearPair
  decide +kernel

theorem three_disjoint (f : Flags) (n : count f=3) (p : ¬collinearPair f) :
    ∃ σ : Equiv.Perm I, ∀ i j, f i j=decide (σ i=j) := by
  let t (i : I) : Triple := (f i 0,f i 1,f i 2)
  have e : table (t 0) (t 1) (t 2)=f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨k,h⟩ := match_tables (t 0) (t 1) (t 2) (e ▸ n) (e ▸ p)
  exact ⟨permutation k,e ▸ h⟩

def enlarged (D S : Set ℚ) : Set ℚ :=
  S ∪ (fun t : ℚ × ℚ × ℚ => t.1 / (t.2.1*t.2.2)) '' (D ×ˢ (S ×ˢ S))

private theorem complement_product (a : I → ℚ) (i : I) :
    a (lo i)*a (hi i)*a i=∏ k,a k := by
  rw [Fin.prod_univ_three]
  fin_cases i <;> dsimp [lo,hi] <;> ring

private theorem matching_products (g : Grid ℤ) (i j : I) :
    mixed g (lo i) (lo j)*mixed g (hi i) (hi j)*mixed g i j=delta g ∧
    mixed g (lo i) (hi j)*mixed g (hi i) (lo j)*mixed g i j=delta g := by
  rw [delta,←complement_product (verticalGap g) i,←complement_product (horizontalGap g) j]
  unfold mixed
  constructor <;> ring

private theorem complement_rep {D S : Set ℚ} {t a b x : ℚ}
    (ht : represented D t) (ha : represented S a) (hb : represented S b)
    (an : a≠0) (bn : b≠0) (e : a*b*x=t) : represented (enlarged D S) x := by
  obtain ⟨d,hd,z,zn,ez⟩ := ht
  obtain ⟨u,hu,v,vn,ev⟩ := ha
  obtain ⟨w,hw,q,qn,eq⟩ := hb
  have un : u≠0 := by intro h; simp [h] at ev; exact an ev
  have wn : w≠0 := by intro h; simp [h] at eq; exact bn eq
  refine ⟨d/(u*w),Or.inr ⟨(d,u,w),⟨hd,hu,hw⟩,rfl⟩,z/(v*q),
    div_ne_zero zn (mul_ne_zero vn qn),?_⟩
  rw [div_pow,mul_pow,div_mul_div_comm,eq_div_iff (by positivity)]
  rw [ev,eq,ez] at e
  linear_combination e

theorem complete_rep {D S : Set ℚ} {g : Grid ℤ} (hg : g∈candidates)
    (hd : represented D (delta g)) {f : Flags} (marks : marked S g f) :
    marked (enlarged D S) g (complete f) := by
  intro i j h
  simp only [complete,Bool.or_eq_true,Bool.and_eq_true] at h
  have nz (k l : I) := (WholeSquareMixedCubicBand.mixed_pos hg k l).ne'
  rcases h with (old|⟨a,b⟩)|⟨a,b⟩
  · obtain ⟨d,hd',rest⟩ := marks _ _ old
    exact ⟨d,Or.inl hd',rest⟩
  · exact complement_rep hd (marks _ _ a) (marks _ _ b) (nz _ _) (nz _ _) (matching_products g i j).1
  · exact complement_rep hd (marks _ _ a) (marks _ _ b) (nz _ _) (nz _ _) (matching_products g i j).2

theorem finite_three (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {D T : Set ℚ} (fd : D.Finite) (ft : T.Finite)
    (dp : ∀ d ∈ D, 0<d) (tp : ∀ t ∈ T, 0<t) :
    {g ∈ candidates | InMenu D (delta g) ∧ ∃ f : Flags, marked T g f ∧
      3≤count f ∧ (4≤count f ∨ collinearPair f)}.Finite := by
  let S := menu T
  have fs : S.Finite := menu_finite ft
  have sp : ∀ s ∈ S, 0<s := by
    rintro s (old|⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,rfl⟩)
    · exact tp _ old
    · exact div_pos (mul_pos (tp _ ha) (tp _ hc)) (tp _ hb)
  have fe : (enlarged D S).Finite := fs.union ((fd.prod (fs.prod fs)).image _)
  have ep : ∀ s ∈ enlarged D S, 0<s := by
    rintro s (old|⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,rfl⟩)
    · exact sp _ old
    · exact div_pos (dp _ ha) (mul_pos (sp _ hb) (sp _ hc))
  apply ((WholeSquareMixedCubicBand.finite_bands C F RF SF ft tp).union
    (WholeSquareFiveMixedClasses.finite_five C F E RF SF fe ep)).subset
  rintro g ⟨hg,hd,f,m,n,p⟩
  rcases placement f n p with (⟨i,r⟩|⟨j,c⟩)|many
  · exact Or.inl ⟨hg,Or.inl ⟨i,fun j => m i j (r j)⟩⟩
  · exact Or.inl ⟨hg,Or.inr ⟨j,fun i => m i j (c i)⟩⟩
  · have ord : ∀ i : I, lo i < hi i := by decide
    have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have vp (i : I) : 0<verticalGap g i :=
      sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ord i)))
    have hp (j : I) : 0<horizontalGap g j :=
      sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ord j)))
    exact Or.inr ⟨hg,_,complete_rep hg hd (reach_represents vp hp m),many⟩

/-- On every score-invariant slice, the only possible three surviving
marks away from a finite set form a whole transversal. -/
theorem outside_finite (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {D T : Set ℚ} (fd : D.Finite) (ft : T.Finite)
    (dp : ∀ d ∈ D, 0<d) (tp : ∀ t ∈ T, 0<t) :
    ∃ B : Set (Grid ℤ), B.Finite ∧ ∀ g ∈ candidates, g∉B →
      InMenu D ((invariant (evenScore g) (oddScore g) : ℤ) : ℚ) →
      ∀ f : Flags, marked T g f → count f≤2 ∨
        ∃ σ : Equiv.Perm I, ∀ i j, f i j=decide (σ i=j) := by
  refine ⟨_,finite_three C F E RF SF fd ft dp tp,?_⟩
  intro g hg outside inD f marks
  by_cases small : count f≤2
  · exact Or.inl small
  · have n : 3≤count f := by omega
    have p : ¬(4≤count f ∨ collinearPair f) :=
      fun h => outside ⟨hg,score_rep hg inD,f,marks,n,h⟩
    exact Or.inr (three_disjoint f (by have := fun h => p (Or.inl h); omega)
      (fun h => p (Or.inr h)))

#print axioms delta_eq
#print axioms gap_score_identity
#print axioms score_rep
#print axioms placement
#print axioms matching_fixed
#print axioms three_disjoint
#print axioms complete_rep
#print axioms finite_three
#print axioms outside_finite
end OMA.SemiMagicCubes.WholeSquareMixedCubicTransversals
