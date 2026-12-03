import WholeSquareHeronGlobalMenu
import WholeSquareCanonicalPrimitive

/-! The line cubic and the parameter dependence of the off-exceptional finiteness input. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDefectTransfer

open WholeSquareHeronGlobalMenu (Square raw raw_ne_zero)

def lineCubic {R : Type*} [CommRing R] (a b c x : R) :=
  c^3*(x^3+1)-(a*x+b)^3

def lineTrace {R : Type*} [CommRing R] (a b c : R) :=
  b^3*(c^3+a^3)-(c^3-a^3)^2

/-- Cleared Cardano change of variable. Inverting it requires c(C-A) nonzero. -/
theorem cleared_line_cardano {R : Type*} [CommRing R] (a b c x : R) :
    let w := (c^3-a^3)*x-a^2*b
    w^3-3*(a*b^2*c)*c^2*w-c^3*lineTrace a b c =
      (c^3-a^3)^2*lineCubic a b c x := by
  dsimp [lineCubic,lineTrace]
  ring

theorem line_root_iff {F : Type*} [Field F] (a b c x : F)
    (cn : c ≠ 0) (sep : c^3-a^3 ≠ 0) :
    let t := ((c^3-a^3)*x-a^2*b)/c
    lineCubic a b c x = 0 ↔ t^3-3*(a*b^2*c)*t-lineTrace a b c = 0 := by
  let t := ((c^3-a^3)*x-a^2*b)/c
  have eq : c^3*(t^3-3*(a*b^2*c)*t-lineTrace a b c) =
      (c^3-a^3)^2*lineCubic a b c x := by
    calc
      _ = ((c^3-a^3)*x-a^2*b)^3 - 3*(a*b^2*c)*c^2*((c^3-a^3)*x-a^2*b) -
            c^3*lineTrace a b c := by dsimp [t]; field_simp
      _ = _ := cleared_line_cardano a b c x
  change _ ↔ t^3-3*(a*b^2*c)*t-lineTrace a b c = 0
  constructor
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ cn)
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ sep)

/-- The discriminant of the line cubic near the chosen affine coordinate. -/
theorem line_discriminant {R : Type*} [CommRing R] (a b c : R) :
    let A := c^3-a^3
    let B := -3*a^2*b
    let C := -3*a*b^2
    let D := c^3-b^3
    B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D =
      -27*c^6*((a^3+b^3-c^3)^2-4*a^3*b^3) := by
  dsimp
  ring

def inSquareClass (g : Square) (d : ℚ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ (raw g.val : ℚ) = d*q^2

/-- Affine projective coordinates on the chart containing all positive root grids. -/
def projectiveRoots (g : Square) (i j : WholeSquareUnitaryCubes.I) : ℚ :=
  (g.val i j : ℚ) / (g.val 0 0 : ℚ)

theorem projectiveRoots_injective : Function.Injective projectiveRoots := by
  intro g h same
  obtain ⟨_,hg⟩ := g.property.2
  obtain ⟨_,hh⟩ := h.property.2
  have gn : (g.val 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.pos 0 0).ne'
  have hn : (h.val 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hh.pos 0 0).ne'
  have eq (i j : WholeSquareUnitaryCubes.I) :
      g.val i j * h.val 0 0 = h.val i j * g.val 0 0 := by
    have ratio := congrFun (congrFun same i) j
    exact_mod_cast (div_eq_div_iff gn hn).mp ratio
  have gh : g.val 0 0 ∣ h.val 0 0 := WholeSquareCanonicalPrimitive.primitive_cancel
    g.property.1 hg.pos (hg.pos 0 0)
    (fun i j => ⟨h.val i j, by simpa only [mul_comm] using eq i j⟩)
  have hg' : h.val 0 0 ∣ g.val 0 0 := WholeSquareCanonicalPrimitive.primitive_cancel
    h.property.1 hh.pos (hh.pos 0 0)
    (fun i j => ⟨g.val i j, by simpa only [mul_comm] using (eq i j).symm⟩)
  have base : g.val 0 0 = h.val 0 0 :=
    le_antisymm (Int.le_of_dvd (hh.pos 0 0) gh) (Int.le_of_dvd (hg.pos 0 0) hg')
  apply Subtype.ext
  funext i j
  exact mul_right_cancel₀ (hh.pos 0 0).ne' (by simpa only [base] using eq i j)

/-- The projective finiteness result, transported to primitive labelled grids,
is an explicit premise. J and the union of the six defect supports are inputs. -/
theorem finite_iff_uniform_defect_data (J : Set Square) (defects : Square → Finset ℕ)
    (fixed : ∀ (d : ℚ), d ≠ 0 → ∀ T : Finset ℕ,
      {g : Square | g ∉ J ∧ inSquareClass g d ∧ defects g ⊆ T}.Finite) :
    Finite Square ↔ J.Finite ∧ ∃ (M : Finset ℚ) (T : Finset ℕ),
      ∀ g : Square, g ∉ J → ∃ d ∈ M, d ≠ 0 ∧ inSquareClass g d ∧ defects g ⊆ T := by
  classical
  constructor
  · intro fin
    let _ := Fintype.ofFinite Square
    refine ⟨Set.toFinite _, Finset.univ.image (fun g : Square => (raw g.val : ℚ)),
      Finset.univ.biUnion defects,fun g _ => ?_⟩
    refine ⟨(raw g.val : ℚ),Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by exact_mod_cast raw_ne_zero g, ⟨1,one_ne_zero,by simp⟩,?_⟩
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hp⟩
  · rintro ⟨fj,M,T,cover⟩
    let M' := M.filter (· ≠ 0)
    let fibre (d : ℚ) := {g : Square | g ∉ J ∧ inSquareClass g d ∧ defects g ⊆ T}
    have fs : (⋃ d ∈ (M' : Set ℚ), fibre d).Finite :=
      M'.finite_toSet.biUnion fun d hd => fixed d (Finset.mem_filter.mp hd).2 T
    have fu : (Set.univ : Set Square).Finite := (fj.union fs).subset (by
      intro g _
      by_cases hj : g ∈ J
      · exact Or.inl hj
      · obtain ⟨d,hd,dn,hg,ht⟩ := cover g hj
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,dn⟩,hj,hg,ht⟩))
    exact Set.finite_univ_iff.mp fu

#print axioms cleared_line_cardano
#print axioms line_root_iff
#print axioms line_discriminant
#print axioms finite_iff_uniform_defect_data

/-- The off-exceptional geometric input need only count projective images. -/
theorem finite_iff_projective_defect_data (J : Set Square) (defects : Square → Finset ℕ)
    (fixed : ∀ (d : ℚ), d ≠ 0 → ∀ T : Finset ℕ,
      (projectiveRoots '' {g : Square | g ∉ J ∧ inSquareClass g d ∧ defects g ⊆ T}).Finite) :
    Finite Square ↔ J.Finite ∧ ∃ (M : Finset ℚ) (T : Finset ℕ),
      ∀ g : Square, g ∉ J → ∃ d ∈ M, d ≠ 0 ∧ inSquareClass g d ∧ defects g ⊆ T :=
  finite_iff_uniform_defect_data J defects (fun d hd T =>
    Set.Finite.of_finite_image (fixed d hd T) projectiveRoots_injective.injOn)

#print axioms projectiveRoots_injective
#print axioms finite_iff_projective_defect_data

/-- In the reviewed four-distinct-values theorem every element of Square is
on the admissible locus. Fixed-parameter projective finiteness is the written input. -/
theorem finite_iff_global_projective_defect_data (defects : Square → Finset ℕ)
    (fixed : ∀ (d : ℚ), d ≠ 0 → ∀ T : Finset ℕ,
      (projectiveRoots '' {g : Square | inSquareClass g d ∧ defects g ⊆ T}).Finite) :
    Finite Square ↔ ∃ (M : Finset ℚ) (T : Finset ℕ),
      ∀ g : Square, ∃ d ∈ M, d ≠ 0 ∧ inSquareClass g d ∧ defects g ⊆ T := by
  have f := finite_iff_projective_defect_data ∅ defects
    (fun d hd T => by simpa using fixed d hd T)
  simpa using f

#print axioms finite_iff_global_projective_defect_data

/-- Sum a projective-point bound over a finite menu of square classes with a
common support. Distinct representatives of one class are permitted in M. -/
theorem projective_defect_menu_count (defects : Square → Finset ℕ)
    (M : Finset ℚ) (T : Finset ℕ) (C : ℕ) (r : ℚ → ℕ)
    (covered : Set Square)
    (cover : ∀ g ∈ covered, ∃ d ∈ M, inSquareClass g d ∧ defects g ⊆ T)
    (fixed : ∀ d ∈ M, let S := {g : Square | inSquareClass g d ∧ defects g ⊆ T}
      (projectiveRoots '' S).Finite ∧ (projectiveRoots '' S).ncard ≤ C^(1+r d)) :
    covered.Finite ∧ covered.ncard ≤ ∑ d ∈ M, C^(1+r d) := by
  classical
  let fibre (d : ℚ) := {g : Square | inSquareClass g d ∧ defects g ⊆ T}
  have f (d : ℚ) (hd : d ∈ M) : (fibre d).Finite :=
    Set.Finite.of_finite_image (fixed d hd).1 projectiveRoots_injective.injOn
  have allFin := M.finite_toSet.biUnion f
  have sub : covered ⊆ ⋃ d ∈ (M : Set ℚ), fibre d := by
    intro g hg
    obtain ⟨d,hd,hc⟩ := cover g hg
    exact Set.mem_iUnion₂.mpr ⟨d,hd,hc⟩
  refine ⟨allFin.subset sub, (Set.ncard_le_ncard sub allFin).trans ?_⟩
  apply (M.set_ncard_biUnion_le fibre).trans
  exact Finset.sum_le_sum fun d hd => by
    rw [← Set.ncard_image_of_injective (fibre d) projectiveRoots_injective]
    exact (fixed d hd).2

#print axioms projective_defect_menu_count

end OMA.SemiMagicCubes.WholeSquareHeronDefectTransfer

