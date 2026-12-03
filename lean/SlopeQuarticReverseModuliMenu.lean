import SlopeQuarticReverseModuli

/-! From the genus of a fixed marked-moduli level to primitive grids. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

open ResearchClaims SlopeQuarticFibers
open WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

def moduliPairs (j : ℚ) : Set (ℚ × ℚ) :=
  {p | 0<p.1 ∧ p.1<p.2 ∧ p.2<1 ∧ p.2^3<p.1 ∧ jMark p.1 p.2=j}

/-- External input from Faltings and the genus computation for every component
of each nondegenerate level. -/
def LevelFiniteness : Prop := ∀ j : ℚ, j≠0 → j≠1 → (moduliPairs j).Finite

theorem compatible_slope_pair {g : Grid ℚ} (hg : SortedRootGrid g) {i j : Fin 3}
    (lt : slope g i<slope g j) :
    0<slope g i ∧ slope g i<slope g j ∧ slope g j<1 ∧ (slope g j)^3<slope g i := by
  obtain ⟨_,pa⟩ := ordinates hg i
  obtain ⟨_,pb⟩ := ordinates hg j
  have kp : 0<ratio g := div_pos (gap_pos hg (by decide : (0:Fin 3)<2))
    (gap_pos hg (by decide : (0:Fin 3)<1))
  exact ⟨pa.1,lt,pb.2.1,lt_of_mul_lt_mul_left (pb.2.2.2.1.trans pa.2.2.1) kp.le⟩

def hitsMenu (g : Grid ℚ) (T : Set ℚ) : Prop :=
  ∃ i j : Fin 3, slope g i<slope g j ∧ jMark (slope g i) (slope g j) ∈ T

theorem normalized_menu_finite (F : PairFiniteness) (S : ShiftFiniteness)
    (L : LevelFiniteness) {T : Set ℚ} (tf : T.Finite) :
    {g ∈ normalized | hitsMenu g T}.Finite := by
  let T' := {j ∈ T | j ≠ 0 ∧ j ≠ 1}
  have tf' : T'.Finite := tf.subset (fun _ x => x.1)
  let A := ⋃ j ∈ T', moduliPairs j
  have af : A.Finite := tf'.biUnion (fun j jm => L j jm.2.1 jm.2.2)
  let B := {p ∈ A | p.1 < p.2}
  have bf : B.Finite := af.subset (fun _ x => x.1)
  apply (Set.finite_iUnion fun i : Fin 3 => Set.finite_iUnion fun j : Fin 3 =>
    bf.biUnion fun p h => fixed_pair_finite F S i j h.2).subset
  rintro h ⟨hh,i,j,lt,hit⟩
  obtain ⟨a0,ab,b1,w⟩ := compatible_slope_pair hh.1 lt
  obtain ⟨j0,j1⟩ := compatible_j a0 ab b1 w
  have z : (slope h i,slope h j) ∈ B := ⟨Set.mem_iUnion₂.mpr
    ⟨jMark (slope h i) (slope h j),⟨hit,j0,j1⟩,a0,ab,b1,w,rfl⟩,lt⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr
    ⟨(slope h i,slope h j),z,hh,rfl,rfl⟩⟩⟩

def primitiveMenu (T : Set ℚ) : Set (Grid ℤ) := {g ∈ candidates |
  hitsMenu (normalize g) T ∨ hitsMenu (tr (normalize g)) T}

theorem primitive_menu_finite (F : PairFiniteness) (S : ShiftFiniteness)
    (L : LevelFiniteness) {T : Set ℚ} (tf : T.Finite) : (primitiveMenu T).Finite := by
  let A := {g ∈ normalized | hitsMenu g T}
  have af : A.Finite := normalized_menu_finite F S L tf
  apply Set.Finite.of_injOn (f := normalize) (ht := af.union (af.image tr))
  · rintro g ⟨hg,h|h⟩
    · exact Or.inl ⟨normalize_mem hg,h⟩
    · exact Or.inr ⟨tr (normalize g),⟨tr_normalized (normalize_mem hg),h⟩,rfl⟩
  · exact normalize_inj.mono (fun _ hg => hg.1)

#print axioms compatible_slope_pair
#print axioms normalized_menu_finite
#print axioms primitive_menu_finite

end OMA.SemiMagicCubes.SlopeQuarticReverse
