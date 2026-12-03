import WholeSquarePairedRectangleMenus
import WholeSquareTwistCouplingBounds

/-! Any two distinct rectangles with ratios in a finite menu give a complete
marked line. Genus-two shift finiteness handles the remaining translations. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoRectangleLines

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquarePairedRectangleMenus
open WholeSquareProjectiveUniform (normalize normalize_mem normalize_inj tr tr_normalized normalized ShiftFiniteness)
open WholeSquareTwistCouplingBounds (colKey finite_key_fiber)
open WholeSquareProjectiveSectionSupport (ratioMenu finite_ratio_menu)

abbrev I := Fin 3
abbrev Cell := I × I

private def flip {A : Type} (g : Grid A) : Grid A := fun i j => g j i

private theorem flip_candidate {g : Grid ℤ} (hg : g ∈ candidates) : flip g ∈ candidates :=
  ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩

private theorem flip_rect {g : Grid ℤ} {T : Set ℚ} {i j : I} (h : rectangleIn T g i j) :
    rectangleIn T (flip g) j i := by
  obtain ⟨ρ,κ,hr,hc,hit⟩ := h
  refine ⟨κ,ρ,hc,hr,?_⟩
  simpa only [crossRatio,flip,mul_comm] using hit

private def rowHits (V : Set ℚ) (g : Grid ℤ) : Prop :=
  ∃ r z : I, ∀ t : I, (g r t:ℚ)/g r z ∈ V

private theorem spare : ∀ i k : I, ∃ r : I, r≠i ∧ r≠k := by decide
private theorem choose_two : ∀ i r : I, r≠i → ∃ ρ : Perm, ρ 0=r ∧ ρ 2=i := by decide
private theorem choose_three : ∀ j z t : I, z≠j → t≠j → t≠z →
    ∃ κ : Perm, κ 0=z ∧ κ 1=t ∧ κ 2=j := by decide

private theorem join_rows {T V : Set ℚ} (one : (1:ℚ) ∈ V)
    (edge : ∀ g ∈ candidates, ∀ ρ κ : Perm, admissible T (crossRatio g ρ κ 1) →
      atPivot g ρ κ 0 1 ∈ V ∧ atPivot g ρ κ 1 0 ∈ V)
    {g : Grid ℤ} (hg : g ∈ candidates) {i j k l : I} (jl : j≠l)
    (h : rectangleIn T g i j) (h' : rectangleIn T g k l) : rowHits V g := by
  obtain ⟨r,ri,rk⟩ := spare i k
  obtain ⟨z,zj,zl⟩ := spare j l
  refine ⟨r,z,?_⟩
  intro t
  by_cases tz : t=z
  · rw [tz,div_self (by exact_mod_cast (hg.1.2.1 r z).ne')]
    exact one
  have within {i j : I} (ri : r≠i) (zj : z≠j) (tj : t≠j) (hit : rectangleIn T g i j) :
      (g r t:ℚ)/g r z ∈ V := by
    obtain ⟨ρ,r0,r2⟩ := choose_two i r ri
    obtain ⟨κ,c0,c1,c2⟩ := choose_three j z t zj tj tz
    simpa only [atPivot,r0,c1,c0] using (edge g hg ρ κ (rectangle_in_all hit ρ κ r2 c2)).1
  by_cases tj : t=j
  · exact within rk zl (tj ▸ jl) h'
  · exact within ri zj tj h

private theorem row_finite (sh : ShiftFiniteness) {V : Set ℚ} (fv : V.Finite) :
    {g ∈ candidates | rowHits V g}.Finite := by
  let X := {x : I → ℚ | ∀ j, x j ∈ V}
  have fx : X.Finite := Set.Finite.pi' fun _ => fv
  let keys := (fun x : I → ℚ => fun j => x j / x 0) '' X
  have fk : keys.Finite := fx.image _
  let charts := ⋃ k ∈ keys, ⋃ r : I, {q ∈ normalized | colKey r q=k}
  have fc : charts.Finite := fk.biUnion fun k _ => Set.finite_iUnion fun r => finite_key_fiber sh r k
  apply Set.Finite.of_injOn (f:=normalize) (ht:=fc.image tr)
  · rintro g ⟨hg,r,z,terms⟩
    let x (t : I) := (g r t:ℚ)/g r z
    have key : colKey r (tr (normalize g)) = fun j => x j / x 0 := by
      funext j
      simp only [colKey,tr,WholeSquareProjectiveUniform.normalize,x,
        div_div_div_cancel_right₀ (show (g 0 0:ℚ)≠0 by exact_mod_cast (hg.1.2.1 0 0).ne'),
        div_div_div_cancel_right₀ (show (g r z:ℚ)≠0 by exact_mod_cast (hg.1.2.1 r z).ne')]
    exact ⟨tr (normalize g),Set.mem_iUnion₂.mpr ⟨_,⟨x,terms,rfl⟩,
      Set.mem_iUnion.mpr ⟨r,tr_normalized (normalize_mem hg),key⟩⟩,rfl⟩
  · exact normalize_inj.mono (fun _ hg => hg.1)

/-- Both marks can omit the same row or the same column. A shared row
or column through the two rectangles supplies a complete projective line. -/
theorem finite_two_distinct (curves : FibreFinite) (sh : ShiftFiniteness)
    {T : Set ℚ} (ft : T.Finite) :
    {g ∈ candidates | ∃ x y : Cell, x≠y ∧ rectangleIn T g x.1 x.2 ∧
      rectangleIn T g y.1 y.2}.Finite := by
  obtain ⟨V,fv,one,edge⟩ := finite_edge_menu curves ft
  have fr := row_finite sh fv
  apply (fr.union (fr.image flip)).subset
  rintro g ⟨hg,⟨i,j⟩,⟨k,l⟩,ne,h,h'⟩
  by_cases jl : j=l
  · have ik : i≠k := fun eq => ne (Prod.ext eq jl)
    exact Or.inr ⟨flip g,⟨flip_candidate hg,
      join_rows one edge (flip_candidate hg) ik (flip_rect h) (flip_rect h')⟩,rfl⟩
  · exact Or.inl ⟨hg,join_rows one edge hg jl h h'⟩

/-- All but at most one rectangle must escape each fixed fourth-power
cofactor bound, apart from finitely many primitive grids. -/
theorem at_most_one (DG : WholeSquareIdentityPowers.DarmonGranville) (curves : FibreFinite)
    (sh : ShiftFiniteness) (B : ℕ) :
    ∃ E : Set (Grid ℤ), E.Finite ∧ ∀ g ∈ candidates, g∉E → ∀ x y : Cell,
      rectangleIn (ratioMenu B) g x.1 x.2 → rectangleIn (ratioMenu B) g y.1 y.2 → x=y := by
  refine ⟨_,finite_two_distinct curves sh (finite_ratio_menu DG B),?_⟩
  intro g hg outside x y hx hy
  by_contra ne
  exact outside ⟨hg,x,y,ne,hx,hy⟩

#print axioms finite_two_distinct
#print axioms at_most_one
end OMA.SemiMagicCubes.WholeSquareTwoRectangleLines
