import WholeSquareMixedCubicMarks
import WholeSquareMixedCubicBand

/-! Finiteness for scattered mixed cube classes, by completing a band. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicGrid

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicMarks (Flags count blockAndPoint menu menu_finite covered_band)
open WholeSquareMixedCubicBand
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def marked (T : Set ℚ) (g : Grid ℤ) (f : Flags) :=
  ∀ i j, f i j=true → InMenu T (mixed g i j)

theorem marked_finite (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (pos : ∀ t ∈ T, 0<t) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ 5≤count f ∧
      ¬ (count f=5 ∧ blockAndPoint f)}.Finite := by
  have pm : ∀ t ∈ menu T, 0<t := by
    rintro t (ht|⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,rfl⟩)
    · exact pos t ht
    · exact div_pos (mul_pos (pos a ha) (pos c hc)) (pos b hb)
  apply (finite_bands C F RF SF (menu_finite ft) pm).subset
  rintro g ⟨hg,f,m,many,except⟩
  have ord : ∀ i : Fin 3, lo i < hi i := by decide
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have vp (i : Fin 3) : 0<verticalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ord i)))
  have hp (j : Fin 3) : 0<horizontalGap g j :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ord j)))
  rcases covered_band vp hp m many with row|col|bad
  · exact ⟨hg,Or.inl row⟩
  · exact ⟨hg,Or.inr col⟩
  · exact (except bad).elim

theorem six_finite (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (pos : ∀ t ∈ T, 0<t) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ 6≤count f}.Finite := by
  apply (marked_finite C F RF SF ft pos).subset
  rintro g ⟨hg,f,m,many⟩
  exact ⟨hg,f,m,by omega,fun e => (show count f≠5 by omega) e.1⟩

theorem six_bounded (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite)
    (SF : ShiftFiniteness) (B : ℕ) :
    {g ∈ candidates | ∃ f : Flags, 6≤count f ∧ ∀ i j, f i j=true →
      ∃ c : ℕ, 0<c ∧ c≤B ∧ WholeSquareTwistCouplingBounds.raw (c:ℚ) (mixed g i j)}.Finite := by
  let T := (fun n : ℕ => (n:ℚ)) '' Set.Icc (1:ℕ) B
  have ft : T.Finite := (Set.finite_Icc _ _).image _
  have pt : ∀ t ∈ T, 0<t := by
    rintro _ ⟨n,hn,rfl⟩
    change 0<(n:ℚ)
    exact_mod_cast (show 0<n from hn.1)
  apply (six_finite C F RF SF ft pt).subset
  rintro g ⟨hg,f,many,all⟩
  refine ⟨hg,f,?_,many⟩
  intro i j ij
  obtain ⟨c,cp,cb,rep⟩ := all i j ij
  exact ⟨(c:ℚ),⟨c,⟨cp,cb⟩,rfl⟩,rep⟩

#print axioms six_bounded
#print axioms marked_finite
#print axioms six_finite
end OMA.SemiMagicCubes.WholeSquareMixedCubicGrid
