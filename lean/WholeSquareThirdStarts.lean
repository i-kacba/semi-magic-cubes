import WholeSquareSumsetAmplification
import WholeSquareCanonicalPrimitive

/-! Exact counting by third starts and by primitive integral root grids. -/
namespace OMA.SemiMagicCubes.WholeSquareThirdStarts

open ResearchClaims PrimitiveRoots
open scoped BigOperators

abbrev I := Fin 3

def BoundedGrids (N : ℤ) := {g : Grid ℤ // SortedRootGrid g ∧ g 2 2 ≤ N}

/-- Starts are cube values. Each witness is an integer root bounded by the same cutoff. -/
@[ext] structure StartTriple (N : ℤ) where
  p : ℤ
  q : ℤ
  a : I → ℤ
  shifts : 0 < p ∧ p < q
  sorted : StrictMono a
  boundedCubes : ∀ i j : I, ∃ r : ℤ, 0 < r ∧ r ≤ N ∧
    r^3 = a i + (![0, p, q] : I → ℤ) j

private theorem cubeMono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem shiftsMono {p q : ℤ} (h : 0 < p ∧ p < q) :
    StrictMono (![0, p, q] : I → ℤ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exacts [h.1, h.2]

private theorem root_le_top {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (Fin.le_last j)).trans
    ((hg.2.2.2.1 2).monotone (Fin.le_last i))

def toStartTriple {N : ℤ} (G : BoundedGrids N) : StartTriple N where
  p := G.val 0 1^3 - G.val 0 0^3
  q := G.val 0 2^3 - G.val 0 0^3
  a i := G.val i 0^3
  shifts := ⟨sub_pos.mpr (cubeMono (G.property.1.2.2.1 0 (by decide))),
    sub_lt_sub_right (cubeMono (G.property.1.2.2.1 0 (by decide))) _⟩
  sorted := cubeMono.comp (G.property.1.2.2.2.1 0)
  boundedCubes i j := ⟨G.val i j, G.property.1.2.1 i j,
    (root_le_top G.property.1 i j).trans G.property.2, by
      have h := G.property.1.2.2.2.2 i j
      fin_cases j <;> simp at h ⊢ <;> linarith only [h]⟩

private noncomputable def roots {N : ℤ} (T : StartTriple N) (i j : I) : ℤ :=
  Classical.choose (T.boundedCubes i j)

private theorem rootSpec {N : ℤ} (T : StartTriple N) (i j : I) :
    0 < roots T i j ∧ roots T i j ≤ N ∧
    roots T i j^3 = T.a i + (![0,T.p,T.q] : I → ℤ) j :=
  Classical.choose_spec (T.boundedCubes i j)

noncomputable def fromStartTriple {N : ℤ} (T : StartTriple N) : BoundedGrids N := by
  let offsets : I → ℤ := ![0,T.p,T.q]
  have e (i j : I) : roots T i j^3 = T.a i + offsets j := (rootSpec T i j).2.2
  have p (i j : I) : 0 < roots T i j := (rootSpec T i j).1
  have om := shiftsMono T.shifts
  refine ⟨roots T, ⟨?_, p, ?_, ?_, ?_⟩, (rootSpec T 2 2).2.1⟩
  · have eq (i j : I) : (roots T i j : ℚ)^3 = (T.a i : ℚ) + (offsets j : ℚ) := by
      exact_mod_cast e i j
    have ai : Function.Injective (fun i : I => (T.a i : ℚ)) := by
      intro i k h
      change (T.a i : ℚ) = (T.a k : ℚ) at h
      exact T.sorted.injective (by exact_mod_cast h)
    have oi : Function.Injective (fun j : I => (offsets j : ℚ)) := by
      intro j l h
      change (offsets j : ℚ) = (offsets l : ℚ) at h
      show j = l
      exact om.injective (show offsets j = offsets l by exact_mod_cast h)
    have inj := CubeProgressions.translated_cells_injective
      (fun i : I => (T.a i : ℚ)) (fun j : I => (offsets j : ℚ)) ai oi
      (fun i j => ⟨(roots T i j : ℚ), eq i j⟩)
      (fun i j => by rw [← eq]; exact pow_ne_zero 3 (by exact_mod_cast (p i j).ne'))
    intro i k j l h
    have he : (T.a i : ℚ) + (offsets j : ℚ) = (T.a k : ℚ) + (offsets l : ℚ) := by
      rw [← eq, ← eq, h]
    exact Prod.mk.inj (inj (a₁ := (i,j)) (a₂ := (k,l)) he)
  · intro i j k h
    apply cubeMono.lt_iff_lt.mp
    rw [e, e]
    exact add_lt_add_right (om h) (T.a i)
  · intro j i k h
    apply cubeMono.lt_iff_lt.mp
    rw [e, e]
    exact add_lt_add_left (T.sorted h) (offsets j)
  · intro i j
    simp only [e]
    ring

/-- This counts every bounded sorted grid exactly once, with its own offset pair. -/
noncomputable def startTripleEquiv (N : ℤ) : BoundedGrids N ≃ StartTriple N where
  toFun := toStartTriple
  invFun := fromStartTriple
  left_inv G := by
    apply Subtype.ext
    funext i j
    apply cubeMono.injective
    change roots (toStartTriple G) i j^3 = G.val i j^3
    rw [(rootSpec (toStartTriple G) i j).2.2]
    have h := G.property.1.2.2.2.2 i j
    fin_cases j <;> simp [toStartTriple] at h ⊢ <;> linarith only [h]
  right_inv T := by
    have e (i j : I) := (rootSpec T i j).2.2
    have a (i : I) : roots T i 0^3 = T.a i := by simpa using e i 0
    have p : roots T 0 1^3 - roots T 0 0^3 = T.p := by
      rw [a]
      have h : roots T 0 1^3 = T.a 0 + T.p := e 0 1
      omega
    have q : roots T 0 2^3 - roots T 0 0^3 = T.q := by
      rw [a]
      have h : roots T 0 2^3 = T.a 0 + T.q := e 0 2
      omega
    apply StartTriple.ext
    · exact p
    · exact q
    · exact funext a

def PrimitiveScales (N : ℤ) :=
  {S : ℤ × Grid ℤ // 0 < S.1 ∧ SortedRootGrid S.2 ∧ Primitive S.2 ∧
    S.1 * S.2 2 2 ≤ N}

private def scale {N : ℤ} (S : PrimitiveScales N) : BoundedGrids N :=
  ⟨fun i j => S.val.1 * S.val.2 i j, (sorted_scale_iff S.property.1).mpr S.property.2.1,
    S.property.2.2.2⟩

theorem primitive_scale_unique {u v : Grid ℤ} (hu : SortedRootGrid u) (hv : SortedRootGrid v)
    (pu : Primitive u) (pv : Primitive v) {d e : ℤ} (dp : 0 < d) (ep : 0 < e)
    (eq : ∀ i j, d * u i j = e * v i j) : d = e ∧ u = v := by
  have de := WholeSquareCanonicalPrimitive.primitive_cancel pv hv.2.1 dp (fun i j => ⟨u i j, (eq i j).symm⟩)
  have ed := WholeSquareCanonicalPrimitive.primitive_cancel pu hu.2.1 ep (fun i j => ⟨v i j, eq i j⟩)
  have same := le_antisymm (Int.le_of_dvd ep de) (Int.le_of_dvd dp ed)
  subst e
  exact ⟨rfl, funext fun i => funext fun j => mul_left_cancel₀ dp.ne' (eq i j)⟩

/-- Primitive representatives with the allowed integer scales index all bounded grids. -/
noncomputable def primitiveScaleEquiv (N : ℤ) : PrimitiveScales N ≃ BoundedGrids N := by
  refine Equiv.ofBijective scale ⟨?_, ?_⟩
  · intro S T h
    have e := primitive_scale_unique S.property.2.1 T.property.2.1 S.property.2.2.1
      T.property.2.2.1 S.property.1 T.property.1
      (fun i j => congrArg (fun G : BoundedGrids N => G.val i j) h)
    exact Subtype.ext (Prod.ext e.1 e.2)
  · intro G
    obtain ⟨d,u,dp,hu,pu,eq⟩ := primitive_factor G.property.1
    refine ⟨⟨(d,u),dp,hu,pu,?_⟩, Subtype.ext (funext fun i => funext fun j => (eq i j).symm)⟩
    simpa only [← eq] using G.property.2

def PrimitiveGrids (N : ℤ) := {G : BoundedGrids N // Primitive G.val}

private theorem finiteGrids (N : ℤ) : Finite (BoundedGrids N) := by
  let f (G : BoundedGrids N) (i j : I) : Fin (N.toNat + 1) :=
    ⟨(G.val i j).toNat, by
      have h := (root_le_top G.property.1 i j).trans G.property.2
      omega⟩
  apply Finite.of_injective f
  intro G H eq
  apply Subtype.ext
  funext i j
  have e := congrArg (fun x => (x i j).val) eq
  change (G.val i j).toNat = (H.val i j).toNat at e
  have gp := G.property.1.2.1 i j
  have hp := H.property.1.2.1 i j
  omega

private theorem finitePrimitive (N : ℤ) : Finite (PrimitiveGrids N) := by
  let _ := finiteGrids N
  exact Finite.of_injective Subtype.val Subtype.val_injective

@[instance_reducible] noncomputable def primitiveFintype (N : ℤ) : Fintype (PrimitiveGrids N) := by
  letI := finitePrimitive N
  exact Fintype.ofFinite _

/-- The admissible scales on the primitive ray of height z are exactly 1 through N / z. -/
noncomputable def primitiveRayEquiv (N : ℤ) :
    (Σ G : PrimitiveGrids N, Fin (N / G.val.val 2 2).toNat) ≃ PrimitiveScales N := by
  let f (S : Σ G : PrimitiveGrids N, Fin (N / G.val.val 2 2).toNat) : PrimitiveScales N := by
    rcases S with ⟨G,i⟩
    have zp := G.val.property.1.2.1 2 2
    have hi := i.isLt
    refine ⟨((i.val : ℤ) + 1,G.val.val), by omega,G.val.property.1,G.property,?_⟩
    apply (Int.le_ediv_iff_mul_le zp).mp
    omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨G,i⟩ ⟨H,j⟩ h
    have eq : G = H := Subtype.ext (Subtype.ext
      (congrArg (fun S : PrimitiveScales N => S.val.2) h))
    subst H
    have e := congrArg (fun S : PrimitiveScales N => S.val.1) h
    change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at e
    have ij : i = j := Fin.ext (by omega)
    cases ij
    rfl
  · rintro ⟨⟨d,u⟩,dp,hu,pu,cap⟩
    have zp := hu.2.1 2 2
    have dz : d ≤ N / u 2 2 := (Int.le_ediv_iff_mul_le zp).mpr cap
    have zN : u 2 2 ≤ N := by
      have one : (1 : ℤ) ≤ d := dp
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right one zp.le).trans cap
    let G : PrimitiveGrids N := ⟨⟨u,hu,zN⟩,pu⟩
    have h : (d-1).toNat < (N / u 2 2).toNat := by omega
    refine ⟨⟨G,⟨(d-1).toNat,h⟩⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    change ((d-1).toNat : ℤ) + 1 = d
    omega

/-- Each primitive grid contributes the integer part of N divided by its root height. -/
theorem all_count_eq_primitive_sum (N : ℤ) :
    letI := primitiveFintype N
    Nat.card (BoundedGrids N) = ∑ G : PrimitiveGrids N, (N / G.val.val 2 2).toNat := by
  let _ := primitiveFintype N
  rw [← Nat.card_congr ((primitiveRayEquiv N).trans (primitiveScaleEquiv N)), Nat.card_sigma]
  simp

/-- The count of bounded start triples is the weighted count of primitive representatives.
Each primitive representative has as many copies as admissible positive integer scales. -/
theorem triple_count_eq_primitive_sum (N : ℤ) :
    letI := primitiveFintype N
    Nat.card (StartTriple N) = ∑ G : PrimitiveGrids N, (N / G.val.val 2 2).toNat := by
  let _ := primitiveFintype N
  exact (Nat.card_congr (startTripleEquiv N)).symm.trans (all_count_eq_primitive_sum N)

section Marks

variable {α : Type*} [DecidableEq α]

/-- The pair and the new third start all lie in the same finite fiber. -/
def PairWithThird (s : Finset α) :=
  {m : Finset α × α // m.1 ⊆ s ∧ m.1.card = 2 ∧ m.2 ∈ s ∧ m.2 ∉ m.1}

/-- A triple, with the start that was added to the pair distinguished. -/
def TripleWithMark (s : Finset α) :=
  {m : Finset α × α // m.1 ⊆ s ∧ m.1.card = 3 ∧ m.2 ∈ m.1}

def markEquiv (s : Finset α) : PairWithThird s ≃ TripleWithMark s where
  toFun m :=
    ⟨(insert m.val.2 m.val.1,m.val.2), Finset.insert_subset_iff.mpr
      ⟨m.property.2.2.1,m.property.1⟩,
      by rw [Finset.card_insert_of_notMem m.property.2.2.2,m.property.2.1],
      Finset.mem_insert_self _ _⟩
  invFun m :=
    ⟨(m.val.1.erase m.val.2,m.val.2), (Finset.erase_subset _ _).trans m.property.1,
      by rw [Finset.card_erase_of_mem m.property.2.2,m.property.2.1],
      m.property.1 m.property.2.2, Finset.notMem_erase _ _⟩
  left_inv m := Subtype.ext (Prod.ext (by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact (h h').elim
      · exact h'
    · exact fun h => ⟨fun e => m.property.2.2.2 (e ▸ h),Or.inr h⟩) rfl)
  right_inv m := Subtype.ext (Prod.ext (Finset.insert_erase m.property.2.2) rfl)

end Marks

theorem pair_weight (t : ℕ) : t.choose 2 * (t - 2) = 3 * t.choose 3 := by
  simpa [Nat.mul_comm] using (Nat.choose_mul (n := t) (k := 3) (s := 2) (by decide)).symm

#print axioms pair_weight
#print axioms markEquiv
#print axioms primitiveRayEquiv
#print axioms all_count_eq_primitive_sum
#print axioms triple_count_eq_primitive_sum
#print axioms startTripleEquiv
#print axioms primitive_scale_unique
#print axioms primitiveScaleEquiv
#print axioms CubeProgressions.translated_cells_injective
#print axioms WholeSquareCanonicalPrimitive.primitive_cancel
#print axioms PrimitiveRoots.primitive_factor
#print axioms PrimitiveRoots.sorted_scale_iff
#print axioms semiMagic_iff_sortedRootGrid
#print axioms WholeSquareSumsetAmplification.offsets_linear_growth
#print axioms WholeSquareSumsetAmplification.gap_step_injective
#print axioms WholeSquareArrangementCross.cycle_coordinates
#print axioms WholeSquareArrangementCross.cycle_cube_equation

end OMA.SemiMagicCubes.WholeSquareThirdStarts
