import WholeSquareMixedCubicGrid
import WholeSquareMixedCubicBlock

/-! Any five scattered mixed cubic classes in a fixed menu. -/
namespace OMA.SemiMagicCubes.WholeSquareFiveMixedClasses

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicMarks (Flags count blockAndPoint)
open WholeSquareMixedCubicBand (mixed mixed_pos SplitCover SexticFiniteness)
open WholeSquareMixedCubicGrid (marked marked_finite)
open WholeSquareMixedCubicBlockRatios (mark)
open WholeSquareMixedCubicBlock (EllipticCosetPairing finite_five_mixed_classes)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

private theorem mark_in_block : ∀ i j k, (mark i j k).1=i ↔ (mark i j k).2=j := by decide

private theorem mixed_eq (g : Grid ℤ) (i j : Fin 3) :
    WholeSquareMixedCubicBlockRatios.mixed g (i,j)=mixed g i j := by
  fin_cases i <;> fin_cases j <;> exact mul_comm _ _

theorem finite_five (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (pos : ∀ t ∈ T, 0<t) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ 5≤count f}.Finite := by
  apply ((marked_finite C F RF SF ft pos).union (finite_five_mixed_classes E RF SF ft pos)).subset
  rintro g ⟨hg,f,m,many⟩
  by_cases ex : count f=5 ∧ blockAndPoint f
  · obtain ⟨i,j,pattern⟩ := ex.2
    have card (k : Fin 5) := m _ _ ((pattern _ _).mpr (mark_in_block i j k))
    choose d hd z zn eq using card
    refine Or.inr ⟨hg,i,j,d,hd,fun k => ⟨z k,?_,?_⟩⟩
    · have h : 0<d k*(z k)^3 := eq k ▸ mixed_pos hg _ _
      have p := pos_of_mul_pos_right h (pos _ (hd k)).le
      exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using p)
    · exact (mixed_eq g _ _).trans (eq k)
  · exact Or.inl ⟨hg,f,m,many,ex⟩

theorem finite_iff_five (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) (A : Set (Grid ℤ)) (sub : A ⊆ candidates) :
    A.Finite ↔ ∃ T : Set ℚ, T.Finite ∧ (∀ t ∈ T, 0<t) ∧
      ∀ g ∈ A, ∃ f : Flags, marked T g f ∧ 5≤count f := by
  constructor
  · intro fa
    let T := ⋃ i : Fin 3, ⋃ j : Fin 3, (fun g : Grid ℤ => mixed g i j) '' A
    have ft : T.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => fa.image _
    refine ⟨T,ft,?_,?_⟩
    · intro t ht
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
      obtain ⟨j,g,hg,rfl⟩ := Set.mem_iUnion.mp hi
      exact mixed_pos (sub hg) i j
    · intro g hg
      refine ⟨fun _ _ => true,?_,by decide⟩
      intro i j _
      exact ⟨mixed g i j,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,g,hg,rfl⟩⟩,
        1,one_ne_zero,by ring⟩
  · rintro ⟨T,ft,pos,all⟩
    exact (finite_five C F E RF SF ft pos).subset fun g hg => ⟨sub hg,all g hg⟩

theorem five_bounded (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) (B : ℕ) :
    {g ∈ candidates | ∃ f : Flags, 5≤count f ∧ ∀ i j, f i j=true →
      ∃ c : ℕ, 0<c ∧ c≤B ∧ WholeSquareTwistCouplingBounds.raw (c:ℚ) (mixed g i j)}.Finite := by
  let T := (fun n : ℕ => (n:ℚ)) '' Set.Icc (1:ℕ) B
  have ft : T.Finite := (Set.finite_Icc _ _).image _
  have pt : ∀ t ∈ T, 0<t := by
    rintro _ ⟨n,hn,rfl⟩
    change 0<(n:ℚ)
    exact_mod_cast (show 0<n from hn.1)
  apply (finite_five C F E RF SF ft pt).subset
  rintro g ⟨hg,f,many,all⟩
  refine ⟨hg,f,?_,many⟩
  intro i j ij
  obtain ⟨c,cp,cb,rep⟩ := all i j ij
  exact ⟨(c:ℚ),⟨c,⟨cp,cb⟩,rfl⟩,rep⟩

#print axioms five_bounded
#print axioms finite_iff_five
#print axioms finite_five
end OMA.SemiMagicCubes.WholeSquareFiveMixedClasses
