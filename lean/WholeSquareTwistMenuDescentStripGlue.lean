import WholeSquareTwistMenuDescentStrip

/-! Two normalized parallel strips recover a full grid. The fixed-menu
finiteness argument can use the two-row input alone. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip

open ResearchClaims WholeSquareTwistCouplingBounds
open WholeSquareProjectiveUniform (tr tr_normalized)

abbrev Full := WholeSquareProjectiveUniform.normalized

private def columns (j l m : Fin 3) : Fin 3 → Fin 3 := ![j,l,m]

private def readStrip (g : Grid ℚ) (k j l m : Fin 3) : Strip ℚ :=
  fun i r => g ((![0,k] : Fin 2 → Fin 3) i) (columns j l m r)/g 0 j

private theorem all_columns : ∀ j l m : Fin 3, j ≠ l → j ≠ m → l ≠ m →
    Function.Surjective (columns j l m) := by
  unfold Function.Surjective
  decide +kernel

private theorem read_mem {g : Grid ℚ} (hg : g ∈ Full) {h k : ℚ}
    {i j l m : Fin 3} (ip : 0 < i)
    (left : raw h (gap j l g)) (right : raw k (gap j m g)) :
    readStrip g i j l m ∈ normalized h k := by
  have ap := hg.1.2.1 0 j
  have az := ap.ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · change g 0 j/g 0 j=1
    exact div_self az
  · change 1<g i j/g 0 j
    exact (lt_div_iff₀ ap).mpr (by simpa only [one_mul] using hg.1.2.2.2.1 j ip)
  · intro r s
    let a := (![0,i] : Fin 2 → Fin 3) r
    let b := columns j l m s
    change (g a b/g 0 j)^3+1=(g a j/g 0 j)^3+(g 0 b/g 0 j)^3
    field_simp [az]
    linarith only [hg.1.2.2.2.2 a b,hg.1.2.2.2.2 a j,
      hg.1.2.2.2.2 0 b,hg.1.2.2.2.2 0 j]
  · obtain ⟨u,n,e⟩ := left
    refine ⟨u/g 0 j,div_ne_zero n az,?_⟩
    change (g 0 l/g 0 j)^3-1=h*(u/g 0 j)^3
    field_simp [az]
    unfold gap at e
    linarith only [e]
  · obtain ⟨u,n,e⟩ := right
    refine ⟨u/g 0 j,div_ne_zero n az,?_⟩
    change (g 0 m/g 0 j)^3-1=k*(u/g 0 j)^3
    field_simp [az]
    unfold gap at e
    linarith only [e]

private theorem read_pair_inj {g f : Grid ℚ} (hg : g ∈ Full) (hf : f ∈ Full)
    {j l m : Fin 3} (onto : Function.Surjective (columns j l m))
    (first : readStrip g 1 j l m=readStrip f 1 j l m)
    (second : readStrip g 2 j l m=readStrip f 2 j l m) : g=f := by
  have read (i r : Fin 3) : g i (columns j l m r)/g 0 j=f i (columns j l m r)/f 0 j := by
    fin_cases i
    · exact congrFun (congrFun first 0) r
    · exact congrFun (congrFun first 1) r
    · exact congrFun (congrFun second 1) r
  have ratio (i c : Fin 3) : g i c/g 0 j=f i c/f 0 j := by
    obtain ⟨r,hr⟩ := onto c
    simpa only [hr] using read i r
  have eq := ratio 0 0
  rw [hg.2,hf.2,one_div,one_div] at eq
  have anchor := inv_injective eq
  funext i c
  have e := ratio i c
  rw [← anchor] at e
  exact (div_left_inj' (hg.1.2.1 0 j).ne').mp e

private theorem raw_nonzero {h z : ℚ} (hn : h≠0) (m : raw h z) : z≠0 := by
  obtain ⟨u,n,e⟩ := m
  rw [e]
  exact mul_ne_zero hn (pow_ne_zero _ n)

private theorem distinct_columns {g : Grid ℚ} {h k : ℚ} (hn : h≠0) (kn : k≠0)
    (diff : Inequivalent h k) {j l m : Fin 3}
    (left : raw h (gap j l g)) (right : raw k (gap j m g)) :
    Function.Surjective (columns j l m) := by
  apply all_columns
  · intro e
    apply raw_nonzero hn left
    rw [← e]
    simp [gap]
  · intro e
    apply raw_nonzero kn right
    rw [← e]
    simp [gap]
  · intro e
    rw [← e] at right
    obtain ⟨u,un,eu⟩ := left
    obtain ⟨v,vn,ev⟩ := right
    refine diff ⟨v/u,?_⟩
    field_simp [un]
    linear_combination eu.symm.trans ev

/-- Fixed inequivalent ordinary classes on one axis give finitely many
full normalized grids by gluing two strips sharing their anchor row. -/
theorem finite_raw_pair_from_strips (cover : ProductCover) (F : FiniteSide)
    {h k : ℚ} (hn : h≠0) (kn : k≠0) (diff : Inequivalent h k) (j l m : Fin 3) :
    {g∈Full | raw h (gap j l g) ∧ raw k (gap j m g)}.Finite := by
  let code (g : Grid ℚ) := (readStrip g 1 j l m,readStrip g 2 j l m)
  have fin := finite_normalized cover F hn kn diff
  apply Set.Finite.of_injOn (f:=code) (ht:=fin.prod fin)
  · rintro g ⟨hg,lh,rh⟩
    exact ⟨read_mem hg (show (0:Fin 3)<1 by decide) lh rh,
      read_mem hg (show (0:Fin 3)<2 by decide) lh rh⟩
  · rintro g ⟨hg,lh,rh⟩ f ⟨hf,_,_⟩ e
    exact read_pair_inj hg hf (distinct_columns hn kn diff lh rh)
      (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem finite_paired_from_strips (cover : ProductCover) (F : FiniteSide)
    {T : Set ℚ} (ft : T.Finite) (nz : ∀ c ∈ T, c≠0) :
    {g ∈ Full | paired T g ∨ paired T (tr g)}.Finite := by
  let part (c d : ℚ) (j l m : Fin 3) :=
    {g ∈ Full | Inequivalent c d ∧ raw c (gap j l g) ∧ raw d (gap j m g)}
  have fin (c) (hc : c ∈ T) (d) (hd : d ∈ T) (j l m : Fin 3) : (part c d j l m).Finite := by
    by_cases h : Inequivalent c d
    · exact (finite_raw_pair_from_strips cover F (nz c hc) (nz d hd) h j l m).subset
        (fun _ hg => ⟨hg.1,hg.2.2⟩)
    · apply Set.finite_empty.subset
      intro g hg
      exact (h hg.2.1).elim
  have axis : {g ∈ Full | paired T g}.Finite := by
    apply (ft.biUnion fun c hc => ft.biUnion fun d hd =>
      Set.finite_iUnion fun j : Fin 3 => Set.finite_iUnion fun l : Fin 3 =>
        Set.finite_iUnion fun m : Fin 3 => fin c hc d hd j l m).subset
    rintro g ⟨hg,c,hc,d,hd,neq,j,l,m,cl,dm⟩
    exact Set.mem_iUnion₂.mpr ⟨c,hc,
      Set.mem_iUnion₂.mpr ⟨d,hd,Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨m,⟨hg,neq,cl,dm⟩⟩⟩⟩⟩⟩
  apply (axis.union (axis.image tr)).subset
  rintro g ⟨hg,left|right⟩
  · exact Or.inl ⟨hg,left⟩
  · exact Or.inr ⟨tr g,⟨tr_normalized hg,right⟩,rfl⟩

#print axioms finite_raw_pair_from_strips
#print axioms finite_paired_from_strips

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentStrip
