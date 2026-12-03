import WholeSquareHeronCrossBoundary
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The finite phase-blind certificate for simultaneous three-arm cross relations. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCrossRank

abbrev Slot := Fin 9
abbrev Omission := Fin 4
abbrev Row (F : Type*) := Slot → F
abbrev ResidueRow := Row (ZMod 3)

/-- For each cross, discard one of its four arms. Row coefficients are
`+1` and column coefficients are `-1` after Eisenstein reduction. -/
def circuit (q : Slot) (missing : Omission) (j : Slot) : ZMod 3 :=
  if j = q then 0
  else if j.val / 3 = q.val / 3 then
    if missing.val = (if j.val % 3 < q.val % 3 then j.val % 3 else j.val % 3-1) then 0 else 1
  else if j.val % 3 = q.val % 3 then
    if missing.val = (2 + if j.val / 3 < q.val / 3 then j.val / 3 else j.val / 3-1) then 0 else -1
  else 0

def pivot (j : Slot) : List ResidueRow → Option ResidueRow
  | [] => none
  | p :: ps => if p j = 0 then pivot j ps else some p

private theorem pivot_sound {j : Slot} {rows : List ResidueRow} {p : ResidueRow}
    (h : pivot j rows = some p) : p ∈ rows ∧ p j ≠ 0 := by
  induction rows with
  | nil => simp [pivot] at h
  | cons r rs ih =>
    by_cases hz : r j = 0
    · have h' : pivot j rs = some p := by simpa [pivot, hz] using h
      exact ⟨List.mem_cons_of_mem _ (ih h').1, (ih h').2⟩
    · have eq : r = p := by simpa [pivot, hz] using h
      subst p
      exact ⟨by simp, hz⟩

/-- Cross multiplication also works over the source integral ring,
so a successful residue pivot can be lifted without dividing by it. -/
def eliminate {R : Type*} [Ring R] (j : Slot) (p v : Row R) : Row R :=
  fun i ↦ p j * v i - v j * p i

def pivotCount : List Slot → List ResidueRow → ℕ
  | [], _ => 0
  | j :: js, rows =>
    match pivot j rows with
    | none => pivotCount js rows
    | some p => 1 + pivotCount js (rows.map (eliminate j p))

def rowSpan {F : Type*} [Field F] (rows : List (Row F)) : Submodule F (Row F) :=
  Submodule.span F { v | v ∈ rows }

private theorem mapped_eliminate {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (j : Slot) (p : Row R) (rows : List (Row R)) :
    (rows.map (eliminate j p)).map (fun v ↦ f ∘ v) =
      (rows.map (fun v ↦ f ∘ v)).map (eliminate j (f ∘ p)) := by
  simp only [List.map_map]
  congr 1
  funext v i
  simp [Function.comp_def, eliminate]

private theorem span_eliminate_lt {F : Type*} [Field F] {rows : List (Row F)}
    {j : Slot} {p : Row F} (hp : p ∈ rows) (nz : p j ≠ 0) :
    rowSpan (rows.map (eliminate j p)) < rowSpan rows := by
  have lower : rowSpan (rows.map (eliminate j p)) ≤ rowSpan rows := by
    refine Submodule.span_le.mpr ?_
    intro u hu
    change u ∈ rows.map (eliminate j p) at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    change p j • v - v j • p ∈ rowSpan rows
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span hv))
      (Submodule.smul_mem _ _ (Submodule.subset_span hp))
  have zero : rowSpan (rows.map (eliminate j p)) ≤ (LinearMap.proj j : Row F →ₗ[F] F).ker := by
    refine Submodule.span_le.mpr ?_
    intro u hu
    change u ∈ rows.map (eliminate j p) at hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    change p j*v j-v j*p j=0
    ring
  exact lt_of_le_of_ne lower (fun eq ↦ nz (zero (eq.symm ▸ Submodule.subset_span hp)))

/-- The residue computation lower-bounds the characteristic-zero span
for any integral model admitting the specified residue map. -/
theorem residue_pivots_le_span {R F : Type*} [CommRing R] [Field F]
    (red : R →+* ZMod 3) (lift : R →+* F) (injective : Function.Injective lift)
    (cols : List Slot) (rows : List (Row R)) :
    pivotCount cols (rows.map (fun v ↦ red ∘ v)) ≤
      Module.finrank F (rowSpan (rows.map (fun v ↦ lift ∘ v))) := by
  induction cols generalizing rows with
  | nil => simp [pivotCount]
  | cons j js ih =>
    cases h : pivot j (rows.map (fun v ↦ red ∘ v)) with
    | none => simpa [pivotCount, h] using ih rows
    | some u =>
      obtain ⟨mem, nz⟩ := pivot_sound h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have pn : p j ≠ 0 := by
        intro e
        apply nz
        simp [e]
      have ln : lift (p j) ≠ 0 := fun e ↦ pn (injective (e.trans (map_zero lift).symm))
      have hm : (lift ∘ p : Row F) ∈ rows.map (fun v ↦ lift ∘ v) :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      have lt := span_eliminate_lt (j := j) hm ln
      have step := Submodule.finrank_lt_finrank_of_lt lt
      have tail := ih (rows.map (eliminate j p))
      rw [mapped_eliminate red, mapped_eliminate lift] at tail
      simp only [pivotCount, h]
      omega

/-- Stop extending a prefix as soon as its six independent rows are certified. -/
def closes : List Slot → List ResidueRow → Bool
  | [], rows => decide (6 ≤ pivotCount (List.finRange 9) rows)
  | j :: js, rows =>
    if 6 ≤ pivotCount (List.finRange 9) rows then true
    else (List.finRange 4).all (fun k ↦ closes js (rows ++ [circuit j k]))

private theorem closes_sound {R F : Type*} [CommRing R] [Field F]
    (red : R →+* ZMod 3) (lift : R →+* F) (inj : Function.Injective lift)
    (A : Slot → Row R) (pick : Slot → Omission)
    (residues : ∀ i, red ∘ A i = circuit i (pick i))
    (centres : List Slot) (rows : List (Row R))
    (cert : closes centres (rows.map (fun v ↦ red ∘ v)) = true) :
    6 ≤ Module.finrank F (rowSpan ((rows ++ centres.map A).map (fun v ↦ lift ∘ v))) := by
  induction centres generalizing rows with
  | nil =>
    have h : 6 ≤ pivotCount (List.finRange 9) (rows.map (fun v ↦ red ∘ v)) := by
      simpa [closes] using cert
    rw [List.map_nil, List.append_nil]
    exact h.trans (residue_pivots_le_span red lift inj _ rows)
  | cons j js ih =>
    by_cases h : 6 ≤ pivotCount (List.finRange 9) (rows.map (fun v ↦ red ∘ v))
    · apply (h.trans (residue_pivots_le_span red lift inj _ rows)).trans
      apply Submodule.finrank_mono
      refine Submodule.span_mono ?_
      intro v hv
      simp only [Set.mem_ofPred_eq, List.map_append, List.mem_append] at hv ⊢
      exact Or.inl hv
    · simp only [closes, if_neg h, List.all_eq_true] at cert
      have tail := cert (pick j) (by simp)
      have found := ih (rows ++ [A j]) (by simpa [residues] using tail)
      rw [List.append_assoc, List.singleton_append] at found
      rw [List.map_cons]
      exact found

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Complete symbolic check of the four omissions at each of the nine crosses. -/
theorem all_omissions_close : closes (List.finRange 9) [] = true := by
  decide +kernel

/-- The nine primitive three-arm relations cannot annihilate a rank-four
matrix of slot forms. The only required arithmetic input is the source
integral model and its specified reduction. -/
theorem no_three_arm_system_of_rank_four {R F : Type*} [CommRing R] [Field F]
    (red : R →+* ZMod 3) (lift : R →+* F) (inj : Function.Injective lift)
    (A : Matrix Slot Slot R) (B : Matrix Slot (Fin 4) F)
    (pick : Slot → Omission) (residues : ∀ i, red ∘ A i = circuit i (pick i))
    (rankB : B.rank = 4) (relations : A.map lift * B = 0) : False := by
  have rk := closes_sound red lift inj A pick residues (List.finRange 9) [] all_omissions_close
  have spanEq : rowSpan (((List.finRange 9).map A).map (fun v ↦ lift ∘ v)) =
      Submodule.span F (Set.range (A.map lift).row) := by
    unfold rowSpan
    congr 1
    ext v
    constructor
    · intro h
      obtain ⟨r, hr, e⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact ⟨i, e⟩
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨A i, List.mem_map.mpr ⟨i, by simp, rfl⟩, rfl⟩
  rw [List.nil_append, spanEq, ← Matrix.rank_eq_finrank_span_row] at rk
  have bound := Matrix.rank_add_rank_le_card_of_mul_eq_zero relations
  rw [rankB] at bound
  simp only [Fintype.card_fin] at bound
  omega

#print axioms residue_pivots_le_span
#print axioms all_omissions_close
#print axioms no_three_arm_system_of_rank_four

end OMA.SemiMagicCubes.WholeSquareHeronCrossRank
