import WholeSquareTwistCouplingEscape

/-! A finite menu of inequivalent ordinary gap classes on one axis suffices for
primitive finiteness. The arithmetic geometry inputs are named propositions.
In the product-cover input the factors are distinct over Q up to isogeny. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistCouplingBounds

open ResearchClaims WholeSquareProjectiveUniform WholeSquarePrimitiveFiniteness

abbrev Triple := Fin 3 → ℚ × ℚ
def valid (c : ℚ) (P : Triple) := (P 0).1 ≠ 0 ∧ ∀ i, (P i).2^3-(P i).1^3=c
def key (P : Triple) (i : Fin 3) := (P i).1 / (P 0).1
def incidence (c d : ℚ) : Set (Triple × Triple) :=
  {z | valid c z.1 ∧ valid d z.2 ∧ key z.1 = key z.2}
def Inequivalent (c d : ℚ) : Prop := ¬ ∃ t : ℚ, c=d*t^3

/-- External Mordell–Lang plus Q-isogeny decomposition, on a product chart.
Each chart condition depends on only one of the two elliptic factors. -/
def ProductCover : Prop := ∀ c d : ℚ, c≠0 → d≠0 → Inequivalent c d →
  ∃ boxes : Set (Set Triple × Set Triple), boxes.Finite ∧
    incidence c d = ⋃ B ∈ boxes, B.1 ×ˢ B.2

theorem finite_keys_of_boxes {A B C : Type*} {fP : A → C} {fQ : B → C} {I : Set (A × B)}
    {boxes : Set (Set A × Set B)} (fb : boxes.Finite) (eq : I = ⋃ B ∈ boxes, B.1 ×ˢ B.2)
    (keys : ∀ z ∈ I, fP z.1 = fQ z.2) : ((fun z : A×B => fP z.1) '' I).Finite := by
  let f (z : A × B) := fP z.1
  have slice (U : Set A × Set B) (hB : U ∈ boxes) : (f '' (U.1 ×ˢ U.2)).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨⟨p,q⟩,hp,rfl⟩ _ ⟨⟨s,t⟩,hs,rfl⟩
    have mem (a : A) (b : B) (ha : a ∈ U.1) (hb : b ∈ U.2) : (a,b) ∈ I := by
      rw [eq]; exact Set.mem_iUnion₂.mpr ⟨U,hB,ha,hb⟩
    exact (keys _ (mem p q hp.1 hp.2)).trans (keys _ (mem s q hs.1 hp.2)).symm
  apply (fb.biUnion slice).subset
  rintro _ ⟨z,hz,rfl⟩
  rw [eq] at hz
  obtain ⟨B,hB,mem⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨B,hB,z,mem,rfl⟩

#print axioms finite_keys_of_boxes

theorem finite_common_keys (cover : ProductCover) {c d : ℚ} (cn : c≠0) (dn : d≠0)
    (diff : Inequivalent c d) :
    ((fun z : Triple × Triple => key z.1) '' incidence c d).Finite := by
  obtain ⟨boxes,fb,eq⟩ := cover c d cn dn diff
  exact finite_keys_of_boxes (fQ:=key) fb eq fun _ h => h.2.2

def colKey (j : Fin 3) (g : Grid ℚ) (i : Fin 3) := g i j/g 0 j

/-- Even when the common column is the middle or the last, its projective
triple of roots has finite fibers on full normalized grids. -/
theorem finite_key_fiber (F : ShiftFiniteness) (j : Fin 3) (k : Fin 3 → ℚ) :
    {g ∈ normalized | colKey j g=k}.Finite := by
  by_cases existsGrid : ∃ g ∈ normalized, colKey j g=k
  · obtain ⟨g0,hg0,e0⟩ := existsGrid
    have k0 : k 0=1 := by rw [←e0,colKey,div_self (hg0.1.2.1 0 j).ne']
    have ord : StrictMono k := by
      intro i l il; rw [←e0]; exact (div_lt_div_iff_of_pos_right (hg0.1.2.1 0 j)).2 (hg0.1.2.2.2.1 j il)
    let code (g : Grid ℚ) (m : Fin 3) := (g 0 m/g 0 j)^3-1
    have bound : {u : Fin 3 → ℚ | ∀ m, u m ∈ shifts (k 1) (k 2)}.Finite :=
      Set.Finite.pi' fun _ => F _ _ (k0 ▸ ord (show (0:Fin 3)<1 by decide)) (ord (show (1:Fin 3)<2 by decide))
    have cell {g : Grid ℚ} (hg : g ∈ normalized) (ek : colKey j g=k) (i m : Fin 3) :
        code g m+(k i)^3=(g i m/g 0 j)^3 := by
      rw [←ek]; dsimp [code,colKey]
      have nonzero := (hg.1.2.1 0 j).ne'
      field_simp [nonzero]
      linarith only [hg.1.2.2.2.2 i m,hg.1.2.2.2.2 i j]
    apply Set.Finite.of_injOn (f := code) (ht := bound)
    · rintro g ⟨hg,eg⟩ m
      refine ⟨(g 0 m/g 0 j)*(g 1 m/g 0 j)*(g 2 m/g 0 j)^2,?_⟩
      have e := cell hg eg 0 m
      rw [k0,one_pow] at e
      rw [e,cell hg eg 1 m,cell hg eg 2 m]; ring
    · rintro g ⟨hg,eg⟩ h ⟨hh,eh⟩ eq
      have ratio (i m : Fin 3) : g i m/g 0 j=h i m/h 0 j := by
        apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
        change (g i m/g 0 j)^3=(h i m/h 0 j)^3
        rw [←cell hg eg,←cell hh eh,congrFun eq m]
      have a := ratio 0 0
      rw [hg.2,hh.2,one_div,one_div] at a
      have same := inv_injective a
      funext i m
      have h := ratio i m; rw [←same] at h
      exact (div_left_inj' (hg.1.2.1 0 j).ne').mp h
  · apply Set.finite_empty.subset
    rintro g ⟨hg,eg⟩; exact (existsGrid ⟨g,hg,eg⟩).elim

def gap (j l : Fin 3) (g : Grid ℚ) := g 0 l^3-g 0 j^3
def raw (c a : ℚ) := ∃ u : ℚ, u≠0 ∧ a=c*u^3

theorem key_of_raw {c : ℚ} {g : Grid ℚ} (hg : g ∈ normalized) {j l : Fin 3}
    (mem : raw c (gap j l g)) : ∃ P : Triple, valid c P ∧ key P=colKey j g := by
  obtain ⟨u,un,e⟩ := mem
  let P (i : Fin 3) := (g i j/u,g i l/u)
  refine ⟨P,⟨div_ne_zero (hg.1.2.1 0 j).ne' un,?_⟩,?_⟩
  · intro i; dsimp [P]; field_simp [un]; unfold gap at e
    linarith only [hg.1.2.2.2.2 i l,hg.1.2.2.2.2 i j,e]
  · funext i; dsimp [P,key,colKey]; field_simp [un,(hg.1.2.1 0 j).ne']

theorem fixed_raw_pair (cover : ProductCover) (F : ShiftFiniteness) {c d : ℚ}
    (cn : c≠0) (dn : d≠0) (diff : Inequivalent c d) (j l m : Fin 3) :
    {g ∈ normalized | raw c (gap j l g) ∧ raw d (gap j m g)}.Finite := by
  apply ((finite_common_keys cover cn dn diff).biUnion fun k _ => finite_key_fiber F j k).subset
  rintro g ⟨hg,lc,mc⟩
  obtain ⟨P,vP,eP⟩ := key_of_raw hg lc
  obtain ⟨Q,vQ,eQ⟩ := key_of_raw hg mc
  exact Set.mem_iUnion₂.mpr ⟨colKey j g,⟨(P,Q),⟨vP,vQ,eP.trans eQ.symm⟩,eP⟩,hg,rfl⟩

/-- A nonzero sum of two nonzero cubes cannot be a third rational cube.
In particular the three raw gap classes on either axis cannot all coincide. -/
theorem different_on_axis {a b c : ℚ} (ap : 0<a) (bp : 0<b) (sum : a+b=c) :
    Inequivalent b a ∨ Inequivalent c a := by
  by_contra! h
  obtain ⟨u,eu⟩ := Classical.not_not.mp h.1
  obtain ⟨v,ev⟩ := Classical.not_not.mp h.2
  have u0 : u≠0 := by intro e; simp [e] at eu; linarith
  have v0 : v≠0 := by intro e; simp [e] at ev; linarith
  apply fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree (1:ℚ) u v one_ne_zero u0 v0
  have e : a*(1+u^3-v^3)=0 := by linarith
  have z := (mul_eq_zero.mp e).resolve_left ap.ne'
  linarith

def paired (T : Set ℚ) (g : Grid ℚ) := ∃ c ∈ T, ∃ d ∈ T, Inequivalent c d ∧
  ∃ j l m : Fin 3, raw c (gap j l g) ∧ raw d (gap j m g)

theorem finite_paired (cover : ProductCover) (F : ShiftFiniteness) {T : Set ℚ}
    (ft : T.Finite) (nz : ∀ c ∈ T, c≠0) : {g ∈ normalized | paired T g}.Finite := by
  let part (c d : ℚ) (j l m : Fin 3) := {g ∈ normalized | Inequivalent c d ∧ raw c (gap j l g) ∧ raw d (gap j m g)}
  have fin (c) (hc : c ∈ T) (d) (hd : d ∈ T) (j l m : Fin 3) : (part c d j l m).Finite := by
    by_cases h : Inequivalent c d
    · exact (fixed_raw_pair cover F (nz c hc) (nz d hd) h j l m).subset (fun _ hg => ⟨hg.1,hg.2.2⟩)
    · apply Set.finite_empty.subset; intro g hg; exact (h hg.2.1).elim
  apply (ft.biUnion fun c hc => ft.biUnion fun d hd =>
    Set.finite_iUnion fun j : Fin 3 => Set.finite_iUnion fun l : Fin 3 =>
    Set.finite_iUnion fun m : Fin 3 => fin c hc d hd j l m).subset
  rintro g ⟨hg,c,hc,d,hd,neq,j,l,m,cl,dm⟩
  refine Set.mem_iUnion₂.mpr ⟨c,hc,Set.mem_iUnion₂.mpr ⟨d,hd,Set.mem_iUnion.mpr ⟨j,
    Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨m,?_⟩⟩⟩⟩⟩
  exact ⟨hg,neq,cl,dm⟩

/-- The three possible pairings have a common endpoint. Signs are cubes.
Every finite family therefore admits a single finite menu of inequivalent
raw pairs; the reverse direction is the arithmetic-geometric result. -/
theorem finite_iff_raw_menu (cover : ProductCover) (F : ShiftFiniteness)
    (S : Set (Grid ℚ)) (sub : S ⊆ normalized) :
    S.Finite ↔ ∃ T : Set ℚ, T.Finite ∧ (∀ c ∈ T, c≠0) ∧
      ∀ g ∈ S, paired T g ∨ paired T (tr g) := by
  constructor
  · intro sf
    let vals := ⋃ j : Fin 3, ⋃ l : Fin 3, gap j l '' S
    let T := vals \ {0}
    have fin : vals.Finite := Set.finite_iUnion fun j => Set.finite_iUnion fun l => sf.image (gap j l)
    refine ⟨T,fin.sdiff,fun _ h => h.2,?_⟩
    intro g gs
    left
    have hg := sub gs
    let a := gap 0 1 g
    let b := gap 1 2 g
    let c := gap 0 2 g
    have ap : 0<a := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
      (hg.1.2.2.1 0 (show (0:Fin 3)<1 by decide)))
    have bp : 0<b := sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
      (hg.1.2.2.1 0 (show (1:Fin 3)<2 by decide)))
    have sum : a+b=c := by dsimp [a,b,c,gap]; ring
    have cp : 0<c := by linarith
    have mem (j l : Fin 3) (nz : gap j l g≠0) : gap j l g ∈ T :=
      ⟨Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨l,g,gs,rfl⟩⟩,nz⟩
    have self (x : ℚ) : raw x x := ⟨1,one_ne_zero,by ring⟩
    rcases different_on_axis ap bp sum with ba|ca
    · have neg : gap 1 0 g = -a := by dsimp [a,gap]; ring
      have bn : Inequivalent b (gap 1 0 g) := by
        rintro ⟨t,ht⟩; rw [neg] at ht
        exact ba ⟨-t,by rw [ht]; ring⟩
      exact ⟨b,mem 1 2 bp.ne',gap 1 0 g,mem 1 0 (by rw [neg]; exact neg_ne_zero.mpr ap.ne'),
        bn,1,2,0,self _,self _⟩
    · exact ⟨c,mem 0 2 cp.ne',a,mem 0 1 ap.ne',ca,0,2,1,self _,self _⟩
  · rintro ⟨T,ft,nz,all⟩
    have fin := finite_paired cover F ft nz
    apply (fin.union (fin.image tr)).subset
    intro g gs
    obtain h|h := all g gs
    · exact Or.inl ⟨sub gs,h⟩
    · exact Or.inr ⟨tr g,⟨tr_normalized (sub gs),h⟩,rfl⟩

theorem absolute_gap_iff_raw_menu (cover : ProductCover) (F : ShiftFiniteness) :
    (∃ B : ℤ, ∀ g ∈ candidates, ∃ H, Axial g H ∧ H ≤ B) ↔
      ∃ T : Set ℚ, T.Finite ∧ (∀ c ∈ T, c≠0) ∧
        ∀ g ∈ candidates, paired T (normalize g) ∨ paired T (tr (normalize g)) := by
  rw [← finite_iff_bounded_gap]
  have im : (normalize '' candidates).Finite ↔ candidates.Finite :=
    ⟨fun h => Set.Finite.of_finite_image h normalize_inj, fun h => h.image _⟩
  rw [← im,finite_iff_raw_menu cover F _ (Set.image_subset_iff.mpr fun _ hg => normalize_mem hg)]
  simp only [Set.forall_mem_image]

#print axioms finite_iff_raw_menu
#print axioms absolute_gap_iff_raw_menu

#print axioms finite_common_keys
#print axioms finite_key_fiber
#print axioms key_of_raw
#print axioms fixed_raw_pair
#print axioms different_on_axis
#print axioms finite_paired

end OMA.SemiMagicCubes.WholeSquareTwistCouplingBounds
