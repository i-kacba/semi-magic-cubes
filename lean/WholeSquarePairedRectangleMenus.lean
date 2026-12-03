import WholeSquareProjectiveSectionSupport
import WholeSquareProjectiveSupportFiniteness

/-! Any two rectangles sharing exactly one cell determine the primitive grid
once their shapes are fixed. Their sorted ratios may use opposite orientations. -/
namespace OMA.SemiMagicCubes.WholeSquarePairedRectangleMenus
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareProjectiveUniform (normalize normalize_inj)
open WholeSquareProjectiveSectionSupport

abbrev Perm := Equiv.Perm (Fin 3)

def atPivot (g : Grid ℤ) (ρ κ : Perm) (i j : Fin 3) : ℚ :=
  (g (ρ i) (κ j):ℚ) / g (ρ 0) (κ 0)

def crossRatio (g : Grid ℤ) (ρ κ : Perm) (j : Fin 3) : ℚ :=
  (g (ρ 0) (κ 0):ℚ)*g (ρ j) (κ j)/((g (ρ 0) (κ j):ℚ)*g (ρ j) (κ 0))

def admissible (T : Set ℚ) (r : ℚ) : Prop :=
  ∃ t ∈ T ∩ Set.Ioo 0 1, r=t ∨ r⁻¹=t

private def pairs (T : Set ℚ) : Set (ℚ × ℚ) :=
  ⋃ t ∈ T ∩ Set.Ioo 0 1,
    fibre t ∪ ((fun p : ℚ × ℚ => (p.1⁻¹,t*p.2)) '' fibre t)

private theorem pairs_finite (F : FibreFinite) {T : Set ℚ} (finite : T.Finite) :
    (pairs T).Finite := by
  apply (finite.subset Set.inter_subset_left).biUnion
  intro t ht
  have f := F t ht.2.1 ht.2.2
  exact f.union (f.image _)

private theorem all_rectangles {g : Grid ℤ} (hg : g ∈ candidates) (i k j l : Fin 3) :
    (g i j)^3+(g k l)^3=(g i l)^3+(g k j)^3 := by
  have h := hg.1.2.2.2.2
  linear_combination h i j+h k l-h i l-h k j

private theorem lift_pair {a b c d : ℚ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (eq : d^3+a^3=c^3+b^3) : (b/a,c/a) ∈ fibre (a*d/(b*c)) := by
  change (c/a)^3*((a*d/(b*c)*(b/a))^3-1)=(b/a)^3-1
  have e : a*d/(b*c)*(b/a)=d/c := by field_simp [bp.ne',cp.ne',ap.ne']
  rw [e]
  field_simp [ap.ne',cp.ne']
  first | linear_combination c^3*eq | linear_combination eq

private theorem pair_mem {g : Grid ℤ} (hg : g ∈ candidates) (ρ κ : Perm)
    {T : Set ℚ} (j : Fin 3) (mem : admissible T (crossRatio g ρ κ j)) :
    (atPivot g ρ κ 0 j,atPivot g ρ κ j 0) ∈ pairs T := by
  let a : ℚ := g (ρ 0) (κ 0)
  let b : ℚ := g (ρ 0) (κ j)
  let c : ℚ := g (ρ j) (κ 0)
  let d : ℚ := g (ρ j) (κ j)
  have ap : 0<a := by dsimp [a]; exact_mod_cast hg.1.2.1 (ρ 0) (κ 0)
  have bp : 0<b := by dsimp [b]; exact_mod_cast hg.1.2.1 (ρ 0) (κ j)
  have cp : 0<c := by dsimp [c]; exact_mod_cast hg.1.2.1 (ρ j) (κ 0)
  have dp : 0<d := by dsimp [d]; exact_mod_cast hg.1.2.1 (ρ j) (κ j)
  have eq : d^3+a^3=c^3+b^3 := by
    dsimp [a,b,c,d]
    exact_mod_cast all_rectangles hg (ρ j) (ρ 0) (κ j) (κ 0)
  obtain ⟨t,ht,ori⟩ := mem
  change a*d/(b*c)=t ∨ (a*d/(b*c))⁻¹=t at ori
  refine Set.mem_iUnion₂.mpr ⟨t,ht,?_⟩
  rcases ori with h | h
  · rw [←h]
    exact Or.inl (lift_pair ap bp cp eq)
  · have tdef : t=b*c/(a*d) := by rw [←h,inv_div]
    refine Or.inr ⟨(a/b,d/b),?_,?_⟩
    · rw [tdef]
      apply lift_pair bp ap dp
      linarith only [eq]
    · change ((a/b)⁻¹,t*(d/b))=(b/a,c/a)
      rw [inv_div,tdef]
      congr 1
      field_simp [ap.ne',bp.ne',dp.ne']

private def axisKey (g : Grid ℤ) (ρ κ : Perm) :=
  ((atPivot g ρ κ 0 1,atPivot g ρ κ 1 0),(atPivot g ρ κ 0 2,atPivot g ρ κ 2 0))

private theorem axis_inj (ρ κ : Perm) : Set.InjOn (fun g => axisKey g ρ κ) candidates := by
  intro g hg h hh eq
  have pivot {v : Grid ℤ} (hv : v ∈ candidates) : atPivot v ρ κ 0 0 = 1 :=
    div_self (by exact_mod_cast (hv.1.2.1 (ρ 0) (κ 0)).ne')
  have row (j : Fin 3) : atPivot g ρ κ 0 j=atPivot h ρ κ 0 j := by
    fin_cases j
    · exact (pivot hg).trans (pivot hh).symm
    · exact congrArg (fun z => z.1.1) eq
    · exact congrArg (fun z => z.2.1) eq
  have col (i : Fin 3) : atPivot g ρ κ i 0=atPivot h ρ κ i 0 := by
    fin_cases i
    · exact (pivot hg).trans (pivot hh).symm
    · exact congrArg (fun z => z.1.2) eq
    · exact congrArg (fun z => z.2.2) eq
  have add {v : Grid ℤ} (hv : v ∈ candidates) (i j : Fin 3) :
      (atPivot v ρ κ i j)^3+(atPivot v ρ κ 0 0)^3=
        (atPivot v ρ κ i 0)^3+(atPivot v ρ κ 0 j)^3 := by
    simp only [atPivot,div_pow,←add_div]
    exact congrArg (fun t : ℚ => t/(v (ρ 0) (κ 0):ℚ)^3)
      (by exact_mod_cast all_rectangles hv (ρ i) (ρ 0) (κ j) (κ 0))
  have same (i j : Fin 3) : atPivot g ρ κ i j=atPivot h ρ κ i j := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have e := add hg i j
    rw [row 0,row j,col i] at e
    linarith only [e,add hh i j]
  have back {v : Grid ℤ} (hv : v ∈ candidates) (i j : Fin 3) :
      atPivot v ρ κ (ρ.symm i) (κ.symm j) / atPivot v ρ κ (ρ.symm 0) (κ.symm 0)=
        normalize v i j := by
    simpa [atPivot,WholeSquareProjectiveUniform.normalize] using div_div_div_cancel_right₀
      (show (v (ρ 0) (κ 0):ℚ)≠0 by exact_mod_cast (hv.1.2.1 _ _).ne') (v i j:ℚ) (v 0 0:ℚ)
  apply normalize_inj hg hh
  funext i j
  rw [←back hg,←back hh,same,same]

theorem finite_paired_ratios (F : FibreFinite) {T : Set ℚ} (finite : T.Finite) :
    {g ∈ candidates | ∃ ρ κ : Perm, admissible T (crossRatio g ρ κ 1) ∧
      admissible T (crossRatio g ρ κ 2)}.Finite := by
  let slice (o : Perm × Perm) := {g ∈ candidates | admissible T (crossRatio g o.1 o.2 1) ∧
    admissible T (crossRatio g o.1 o.2 2)}
  have fp := pairs_finite F finite
  have one (o : Perm × Perm) : (slice o).Finite := by
    apply Set.Finite.of_injOn (f:=fun g => axisKey g o.1 o.2) (ht:=fp.prod fp)
    · rintro g ⟨hg,h1,h2⟩
      exact ⟨pair_mem hg _ _ _ h1,pair_mem hg _ _ _ h2⟩
    · exact (axis_inj o.1 o.2).mono (fun _ hg => hg.1)
  apply (Set.finite_iUnion one).subset
  rintro g ⟨hg,ρ,κ,h1,h2⟩
  exact Set.mem_iUnion.mpr ⟨(ρ,κ),hg,h1,h2⟩

/-- Two distinct omitted rows and two distinct omitted columns can be placed
in the two charts appearing in the finiteness statement, in either order. -/
theorem placements : ∀ i k j l : Fin 3, i≠k → j≠l →
    ∃ ρ κ : Perm, ρ 2=i ∧ ρ 1=k ∧ κ 2=j ∧ κ 1=l := by decide

theorem finite_paired_power_ratios (DG : WholeSquareIdentityPowers.DarmonGranville)
    (F : FibreFinite) (B : ℕ) :
    {g ∈ candidates | ∃ ρ κ : Perm, admissible (ratioMenu B) (crossRatio g ρ κ 1) ∧
      admissible (ratioMenu B) (crossRatio g ρ κ 2)}.Finite :=
  finite_paired_ratios F (finite_ratio_menu DG B)

/-- Among four distinct omitted row/column pairs, some two differ in both
indices. Three marked rectangles can all have the same omitted row. -/
theorem four_marks {m : Fin 4 → Fin 3 × Fin 3} (inj : Function.Injective m) :
    ∃ i j, (m i).1≠(m j).1 ∧ (m i).2≠(m j).2 := by
  classical
  have coll (f : Fin 4 → Fin 3) : ∃ i j, i≠j ∧ f i=f j := by
    by_contra! h
    have fi : Function.Injective f := by
      intro i j e
      by_contra ij
      exact h i j ij e
    have impossible := Fintype.card_le_of_injective f fi
    norm_num at impossible
  obtain ⟨i,j,ij,same⟩ := coll fun x => (m x).1
  have diff : (m i).2≠(m j).2 := fun eq => ij (inj (Prod.ext same eq))
  by_contra! h
  have sameRow (k : Fin 4) : (m k).1=(m i).1 := by
    by_contra ki
    have kj : (m k).1≠(m j).1 := fun e => ki (e.trans same.symm)
    exact diff ((h k i ki).symm.trans (h k j kj))
  obtain ⟨x,y,xy,eq⟩ := coll fun z => (m z).2
  exact xy (inj (Prod.ext ((sameRow x).trans (sameRow y).symm) eq))

def rectangleIn (T : Set ℚ) (g : Grid ℤ) (i j : Fin 3) : Prop :=
  ∃ ρ κ : Perm, ρ 2=i ∧ κ 2=j ∧ admissible T (crossRatio g ρ κ 1)

private theorem orders : ∀ ρ τ : Perm, ρ 2=τ 2 →
    (ρ 0=τ 0 ∧ ρ 1=τ 1) ∨ (ρ 0=τ 1 ∧ ρ 1=τ 0) := by decide

private theorem invert {T : Set ℚ} {r : ℚ} (h : admissible T r) : admissible T r⁻¹ := by
  obtain ⟨t,ht,eq|eq⟩ := h
  · exact ⟨t,ht,Or.inr (by simpa only [inv_inv] using eq)⟩
  · exact ⟨t,ht,Or.inl eq⟩

theorem rectangle_in_all {T : Set ℚ} {g : Grid ℤ} {i j : Fin 3} (h : rectangleIn T g i j)
    (ρ κ : Perm) (hr : ρ 2=i) (hc : κ 2=j) : admissible T (crossRatio g ρ κ 1) := by
  obtain ⟨τ,υ,tr,uc,hit⟩ := h
  rcases orders ρ τ (hr.trans tr.symm) with ⟨p,q⟩|⟨p,q⟩ <;>
    rcases orders κ υ (hc.trans uc.symm) with ⟨u,v⟩|⟨u,v⟩
  all_goals first
    | simpa only [crossRatio,p,q,u,v,mul_comm] using hit
    | simpa only [crossRatio,p,q,u,v,mul_comm,inv_div] using invert hit

private theorem two_marks {T : Set ℚ} {g : Grid ℤ} {i j k l : Fin 3}
    (ri : i≠k) (cj : j≠l) (first : rectangleIn T g i j) (second : rectangleIn T g k l) :
    ∃ ρ κ : Perm, admissible T (crossRatio g ρ κ 1) ∧ admissible T (crossRatio g ρ κ 2) := by
  obtain ⟨ρ,κ,ρi,ρk,κj,κl⟩ := placements _ _ _ _ ri cj
  let sw : Perm := Equiv.swap 1 2
  have two : sw 2=1 := by decide
  have one : sw 1=2 := by decide
  have zero : sw 0=0 := by decide
  have hit := rectangle_in_all second (ρ*sw) (κ*sw) (by simpa only [Equiv.Perm.mul_apply,two] using ρk)
    (by simpa only [Equiv.Perm.mul_apply,two] using κl)
  exact ⟨ρ,κ,rectangle_in_all first ρ κ ρi κj,by
    simpa only [crossRatio,Equiv.Perm.mul_apply,one,zero] using hit⟩

/-- The four small power cofactors need no prescribed positions. -/
theorem finite_four_power_ratios (DG : WholeSquareIdentityPowers.DarmonGranville)
    (F : FibreFinite) (B : ℕ) :
    {g ∈ candidates | ∃ m : Fin 4 → Fin 3 × Fin 3, Function.Injective m ∧
      ∀ k, rectangleIn (ratioMenu B) g (m k).1 (m k).2}.Finite := by
  apply (finite_paired_power_ratios DG F B).subset
  rintro g ⟨hg,m,inj,hm⟩
  obtain ⟨i,j,ri,cj⟩ := four_marks inj
  exact ⟨hg,two_marks ri cj (hm i) (hm j)⟩

/-- Outside a finite set of full primitive grids, every small cofactor
omits one common row or every small cofactor omits one common column. -/
theorem concentration (DG : WholeSquareIdentityPowers.DarmonGranville)
    (F : FibreFinite) (B : ℕ) :
    ∃ E : Set (Grid ℤ), E.Finite ∧ ∀ g ∈ candidates, g∉E →
      (∃ i : Fin 3, ∀ k j, rectangleIn (ratioMenu B) g k j → k=i) ∨
      (∃ j : Fin 3, ∀ i l, rectangleIn (ratioMenu B) g i l → l=j) := by
  classical
  refine ⟨_,finite_paired_power_ratios DG F B,?_⟩
  intro g hg outside
  let hit := rectangleIn (ratioMenu B) g
  have align {i j k l : Fin 3} (a : hit i j) (b : hit k l) (d : i≠k) : j=l := by
    by_contra e
    exact outside ⟨hg,two_marks d e a b⟩
  by_cases occupied : ∃ i j, hit i j
  · obtain ⟨i,j,ij⟩ := occupied
    by_cases row : ∀ k l, hit k l → k=i
    · exact Or.inl ⟨i,row⟩
    push Not at row
    obtain ⟨k,l,kl,ki⟩ := row
    have lj := align kl ij ki
    refine Or.inr ⟨j,?_⟩
    intro m n mn
    by_cases mi : m=i
    · exact (align mn kl (by rw [mi]; exact Ne.symm ki)).trans lj
    · exact align mn ij mi
  · exact Or.inl ⟨0,fun k j kj => (occupied ⟨k,j,kj⟩).elim⟩

/-- One fourth-power cofactor suffices when the crossed projective coordinate
has prime support in a fixed finite set. The exponents in it are unrestricted. -/
theorem finite_supported_power_ratio (DG : WholeSquareIdentityPowers.DarmonGranville)
    (F : FibreFinite) (abelian : WholeSquareProjectiveSupportFiniteness.FixedPrimeAbelianFiniteness)
    (S : Finset ℕ) (B : ℕ) :
    (WholeSquareProjectiveSupportFiniteness.supportedGrids S (ratioMenu B)).Finite :=
  WholeSquareProjectiveSupportFiniteness.finite_supported_nonidentity F abelian S (finite_ratio_menu DG B)

/-- Each directed edge ratio on a qualifying rectangle belongs to a fixed
finite set. The pivot and the orientation of each edge are freely chosen. -/
theorem finite_edge_menu (F : FibreFinite) {T : Set ℚ} (ft : T.Finite) :
    ∃ V : Set ℚ, V.Finite ∧ (1:ℚ) ∈ V ∧ ∀ g ∈ candidates, ∀ ρ κ : Perm,
      admissible T (crossRatio g ρ κ 1) →
        atPivot g ρ κ 0 1 ∈ V ∧ atPivot g ρ κ 1 0 ∈ V := by
  let V := (Prod.fst '' pairs T) ∪ (Prod.snd '' pairs T)
  have f := pairs_finite F ft
  refine ⟨insert 1 V, ((f.image Prod.fst).union (f.image Prod.snd)).insert _, Set.mem_insert _ _,?_⟩
  intro g hg ρ κ h
  have p := pair_mem hg ρ κ 1 h
  exact ⟨Set.mem_insert_of_mem _ (Or.inl ⟨_,p,rfl⟩),Set.mem_insert_of_mem _ (Or.inr ⟨_,p,rfl⟩)⟩

#print axioms finite_edge_menu
#print axioms finite_supported_power_ratio

#print axioms concentration

#print axioms four_marks
#print axioms rectangle_in_all
#print axioms finite_four_power_ratios

#print axioms placements
#print axioms finite_paired_ratios
#print axioms finite_paired_power_ratios
end OMA.SemiMagicCubes.WholeSquarePairedRectangleMenus
