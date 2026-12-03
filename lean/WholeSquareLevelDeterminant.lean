import WholeSquareCubeFreeLevel

/-! Exact two-direction counting on a fixed common level, and the
spacing required to convert a counting bound into a descent. -/
namespace OMA.SemiMagicCubes.WholeSquareLevelDeterminant

open WholeSquareTransversalSum (Cell Common)

private theorem pair_divisor {x y S : ℕ} (xp : 0<x) (eq : x^3+y^3=S) :
    x+y∈S.divisors := by
  have e : S+3*x*y*(x+y)=(x+y)^3 := by rw [←eq]; ring
  have nd : S≠0 := by
    rw [←eq]
    exact (Nat.add_pos_left (pow_pos xp _) _).ne'
  refine Nat.mem_divisors.mpr ⟨?_,nd⟩
  apply (Nat.dvd_add_iff_left (dvd_mul_left (x+y) (3*x*y))).mpr
  rw [e]
  exact dvd_pow_self _ (by decide)

private def pairTag (x y : ℕ) := (x+y,decide (x≤y))

private theorem pairTag_inj {x y u v : ℕ} (xp : 0<x) (yp : 0<y)
    (same : x^3+y^3=u^3+v^3) (tag : pairTag x y=pairTag u v) : x=u ∧ y=v := by
  have s : x+y=u+v := congrArg Prod.fst tag
  have b : decide (x≤y)=decide (u≤v) := congrArg Prod.snd tag
  have val : WholeSquareCubeFreeLevel.level x y=WholeSquareCubeFreeLevel.level u v := by
    unfold WholeSquareCubeFreeLevel.level
    rw [same,s]
  by_cases xy : x≤y
  · have uv : u≤v := by simpa [xy,eq_comm] using b
    exact Prod.mk.inj (WholeSquareCubeFreeLevel.ordered_pair_unique xp xy uv val s)
  · have vu : v≤u := by
      have no : ¬u≤v := by simpa [xy,eq_comm] using b
      omega
    have order := WholeSquareCubeFreeLevel.ordered_pair_unique yp (show y≤x by omega) vu
      (by simpa only [WholeSquareCubeFreeLevel.level,add_comm y x,add_comm v u,
        add_comm (y^3) (x^3),add_comm (v^3) (u^3)] using val) (by omega)
    exact ⟨(Prod.mk.inj order).2,(Prod.mk.inj order).1⟩

/-- Positivity and the six sum equations suffice for the integer count.
The admissible distinct grids are a subset of this fibre. -/
def RowFibre (T : ℕ) (a : Fin 3 → ℕ) :=
  {g : Cell → ℕ // (∀ v, 0<g v) ∧ Common (fun v => (g v)^3) T ∧ ∀ j, g (0,j)=a j}

private theorem complement_level {T : ℕ} {a : Fin 3 → ℕ} (g : RowFibre T a) (j : Fin 3) :
    (g.val (1,j))^3+(g.val (2,j))^3=T-(a j)^3 := by
  have e := g.property.2.1.2 j
  rw [Fin.sum_univ_three] at e
  change (g.val (0,j))^3+(g.val (1,j))^3+(g.val (2,j))^3=T at e
  rw [g.property.2.2 j] at e
  omega

private def columnTag {T : ℕ} {a : Fin 3 → ℕ} (g : RowFibre T a) (j : Fin 3) :
    ↥((T-(a j)^3).divisors) × Bool :=
  (⟨g.val (1,j)+g.val (2,j),pair_divisor (g.property.1 (1,j)) (complement_level g j)⟩,
    decide (g.val (1,j)≤g.val (2,j)))

private theorem columnTag_inj {T : ℕ} {a : Fin 3 → ℕ} {g h : RowFibre T a} {j : Fin 3}
    (eq : columnTag g j=columnTag h j) :
    g.val (1,j)=h.val (1,j) ∧ g.val (2,j)=h.val (2,j) := by
  have tag := congrArg (fun z : ↥((T-(a j)^3).divisors) × Bool => (z.1.val,z.2)) eq
  exact pairTag_inj (g.property.1 (1,j)) (g.property.1 (2,j))
    ((complement_level g j).trans (complement_level h j).symm) tag

private abbrev ColumnCodes (T : ℕ) (a : Fin 3 → ℕ) :=
  (↥((T-(a 0)^3).divisors) × Bool) × (↥((T-(a 1)^3).divisors) × Bool)

private def rowFibreEmbedding (T : ℕ) (a : Fin 3 → ℕ) :
    RowFibre T a ↪ ColumnCodes T a :=
  ⟨fun g => (columnTag g 0,columnTag g 1), by
    intro g h eq
    have e₀ := columnTag_inj (congrArg Prod.fst eq)
    have e₁ := columnTag_inj (congrArg Prod.snd eq)
    have row₀ (j : Fin 3) := (g.property.2.2 j).trans (h.property.2.2 j).symm
    have c₀ (i : Fin 3) : g.val (i,0)=h.val (i,0) := by
      fin_cases i
      · exact row₀ 0
      · exact e₀.1
      · exact e₀.2
    have c₁ (i : Fin 3) : g.val (i,1)=h.val (i,1) := by
      fin_cases i
      · exact row₀ 1
      · exact e₁.1
      · exact e₁.2
    have c₂ (i : Fin 3) : g.val (i,2)=h.val (i,2) := by
      apply Nat.pow_left_injective (by decide : (3:ℕ)≠0)
      have l := g.property.2.1.1 i
      have r := h.property.2.1.1 i
      rw [Fin.sum_univ_three] at l r
      change (g.val (i,0))^3+(g.val (i,1))^3+(g.val (i,2))^3=T at l
      change (h.val (i,0))^3+(h.val (i,1))^3+(h.val (i,2))^3=T at r
      rw [c₀ i,c₁ i] at l
      exact Nat.add_left_cancel (l.trans r.symm)
    apply Subtype.ext
    funext p
    rcases p with ⟨i,j⟩
    fin_cases j
    · exact c₀ i
    · exact c₁ i
    · exact c₂ i⟩

/-- The first row and two encoded columns force the final two entries
using the other row sums. The third column is part of the full fibre. -/
theorem row_fibre_le (T : ℕ) (a : Fin 3 → ℕ) :
    Nat.card (RowFibre T a) ≤ 4*(T-(a 0)^3).divisors.card*(T-(a 1)^3).divisors.card := by
  let C := ColumnCodes T a
  calc
    _ ≤ Nat.card C := Nat.card_le_card_of_injective _ (rowFibreEmbedding T a).injective
    _ = _ := by
      have two : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
      simp only [C,ColumnCodes,Nat.card_prod,Nat.card_eq_finsetCard,two]
      ring

/-- The positive ordered triples with prescribed common sum, allowing repetitions. -/
def LevelRow (T : ℕ) :=
  {a : Fin 3 → ℕ // (∀ j, 0<a j) ∧ (∑ j, (a j)^3)=T}

private abbrev PositivePairCodes (M : ℕ) : Type :=
  {d : ℕ // d ∈ Nat.divisors M} × Bool

private abbrev RowCodes (T B : ℕ) : Type :=
  Sigma (fun z : Fin B => PositivePairCodes (T-(z.val+1)^3))

private def rowEmbedding (T B : ℕ) (box : T < (B+1)^3) :
    LevelRow T ↪ RowCodes T B := by
  let firstRoot (a : LevelRow T) : Fin B := ⟨a.val 0-1, by
    have a0 := a.property.1 0
    have h := a.property.2
    rw [Fin.sum_univ_three] at h
    have c : a.val 0^3 < (B+1)^3 := (by omega : a.val 0^3 ≤ T).trans_lt box
    have b : a.val 0 < B+1 := lt_of_not_ge fun he =>
      (not_lt_of_ge (Nat.pow_le_pow_left he 3)) c
    omega⟩
  have root_eq (a : LevelRow T) : (firstRoot a).val+1=a.val 0 := by
    dsimp [firstRoot]
    have := a.property.1 0
    omega
  let f (a : LevelRow T) : RowCodes T B := ⟨firstRoot a,
    ⟨a.val 1+a.val 2, pair_divisor (a.property.1 1) (by
      rw [root_eq]
      have h := a.property.2
      rw [Fin.sum_univ_three] at h
      omega)⟩, decide (a.val 1≤a.val 2)⟩
  refine ⟨f, ?_⟩
  intro a b eq
  have head := congrArg (fun z : RowCodes T B => z.1.val+1) eq
  change (firstRoot a).val+1=(firstRoot b).val+1 at head
  rw [root_eq,root_eq] at head
  have tags := congrArg (fun z : RowCodes T B => (z.2.1.val,z.2.2)) eq
  have sa := a.property.2
  have sb := b.property.2
  rw [Fin.sum_univ_three] at sa sb
  rw [head] at sa
  have tail := pairTag_inj (a.property.1 1) (a.property.1 2)
    (by omega : a.val 1^3+a.val 2^3=b.val 1^3+b.val 2^3) tags
  apply Subtype.ext
  funext j
  fin_cases j
  · exact head
  · exact tail.1
  · exact tail.2

/-- Fixing the first root, the other two are encoded by one divisor and their order. -/
theorem level_row_count (T B D : ℕ) (box : T < (B+1)^3)
    (divisors : ∀ m≤T, m.divisors.card≤D) :
    Nat.card (LevelRow T) ≤ 2*B*D := by
  calc
    _ ≤ Nat.card (RowCodes T B) :=
      Nat.card_le_card_of_injective _ (rowEmbedding T B box).injective
    _ = ∑ z : Fin B, 2*(T-(z.val+1)^3).divisors.card := by
      unfold RowCodes
      rw [Nat.card_sigma]
      simp only [PositivePairCodes,Nat.card_prod,Nat.card_eq_finsetCard,
        Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,mul_comm]
    _ ≤ ∑ _z : Fin B, 2*D := Finset.sum_le_sum fun z _ =>
      Nat.mul_le_mul_left _ (divisors _ (Nat.sub_le _ _))
    _ = _ := by simp; ring

/-- All positive integer grids with common sum T, including repeats and nonprimitive grids. -/
def LevelGrid (T : ℕ) :=
  {g : Cell → ℕ // (∀ v, 0<g v) ∧ Common (fun v => (g v)^3) T}

/-- The divisor bound over any finite collection of first rows. In particular,
a count for rows on a selected auxiliary component transfers to their grids. -/
theorem row_fibres_le (T D : ℕ) {Rows : Type} [Finite Rows]
    (row : Rows → Fin 3 → ℕ) (divisors : ∀ m≤T, m.divisors.card≤D) :
    Nat.card (Σ a : Rows, RowFibre T (row a)) ≤ Nat.card Rows*(4*D^2) := by
  classical
  let _ := Fintype.ofFinite Rows
  let _ : ∀ a : Rows, Finite (RowFibre T (row a)) :=
    fun a => Finite.of_injective _ (rowFibreEmbedding T (row a)).injective
  have fibre (a : Rows) : Nat.card (RowFibre T (row a)) ≤ 4*D^2 := by
    calc
      _ ≤ 4*(T-(row a 0)^3).divisors.card*(T-(row a 1)^3).divisors.card :=
        row_fibre_le T (row a)
      _ ≤ (4*D)*D := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (divisors _ (Nat.sub_le _ _)))
        (divisors _ (Nat.sub_le _ _))
      _ = _ := by ring
  calc
    _ = ∑ a : Rows, Nat.card (RowFibre T (row a)) := Nat.card_sigma
    _ ≤ ∑ _a : Rows, 4*D^2 := Finset.sum_le_sum fun a _ => fibre a
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- The elementary fixed-level bound. Take B to be the integer cube-root
floor of T and D to be a bound on the divisor counts up to T. -/
theorem level_divisor_bound (T B D : ℕ) (box : T < (B+1)^3)
    (divisors : ∀ m≤T, m.divisors.card≤D) :
    Nat.card (LevelGrid T) ≤ 8*B*D^3 := by
  classical
  let _ : Finite (LevelRow T) := Finite.of_injective _ (rowEmbedding T B box).injective
  let _ : ∀ a : LevelRow T, Finite (RowFibre T a.val) :=
    fun a => Finite.of_injective _ (rowFibreEmbedding T a.val).injective
  let first (g : LevelGrid T) : LevelRow T :=
    ⟨fun j => g.val (0,j),fun j => g.property.1 (0,j),g.property.2.1 0⟩
  let encode (g : LevelGrid T) : Σ a : LevelRow T, RowFibre T a.val :=
    ⟨first g,⟨g.val,g.property.1,g.property.2,fun _ => rfl⟩⟩
  have injective : Function.Injective encode := by
    intro g h same
    exact Subtype.ext (congrArg (fun z : Σ a : LevelRow T, RowFibre T a.val =>
      z.2.val) same)
  calc
    _ ≤ Nat.card (Σ a : LevelRow T, RowFibre T a.val) :=
      Nat.card_le_card_of_injective encode injective
    _ ≤ Nat.card (LevelRow T)*(4*D^2) :=
      row_fibres_le T D (Rows := LevelRow T) Subtype.val divisors
    _ ≤ (2*B*D)*(4*D^2) := Nat.mul_le_mul_right _ (level_row_count T B D box divisors)
    _ = _ := by ring

/-- If each occupied level above the threshold has a nearby predecessor,
the occupied levels in this particular window pay for the whole width. -/
theorem descent_width (S : Finset ℕ) (a b L : ℕ) (hb : b∈S)
    (step : ∀ t∈S, a<t → t≤b → ∃ u∈S, u<t ∧ t≤u+L) :
    b-a ≤ L*(S.filter (fun t => a<t ∧ t≤b)).card := by
  let A (t : ℕ) := S.filter (fun v => a<v ∧ v≤t)
  have lower (t : ℕ) (ht : t∈S) (bt : t≤b) : t≤a+L*(A t).card := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases small : t≤a
      · omega
      · obtain ⟨u,hu,ut,gap⟩ := step t ht (by omega) bt
        have sub : A u ⊆ A t := by
          intro v hv
          obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨mem,lo,hi.trans ut.le⟩
        have proper : A u ⊂ A t := by
          apply ssubset_of_subset_of_ne sub
          intro same
          have mem : t∈A t := Finset.mem_filter.mpr ⟨ht,by omega,le_rfl⟩
          have out := (Finset.mem_filter.mp (same.symm ▸ mem : t∈A u)).2.2
          omega
        have n : (A u).card+1≤(A t).card := Finset.card_lt_card proper
        calc
          t ≤ u+L := gap
          _ ≤ a+L*(A u).card+L := Nat.add_le_add_right (ih u ut hu (ut.le.trans bt)) _
          _ = a+L*((A u).card+1) := by ring
          _ ≤ a+L*(A t).card := Nat.add_le_add_left (Nat.mul_le_mul_left L n) a
  have h := lower b hb le_rfl
  change b-a ≤ L*(A b).card
  omega

/-- A change of positive scale within one cubic class has a large gap
even when the two scales are consecutive. -/
theorem scale_spacing {c k l : ℤ} (cp : 0<c) (lp : 0<l) (lk : l<k) :
    c*(c*k^3)^2<(c*k^3-c*l^3)^3 := by
  have e := mul_lt_mul_of_pos_left (AxialSearch.square_lt_cube_gap lp lk) cp
  calc
    c*(c*k^3)^2=(c*k^2)^3 := by ring
    _ < (c*(k^3-l^3))^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) e
    _ = (c*k^3-c*l^3)^3 := by ring

/-- A componentwise increase pays at least the square of each root
that strictly increases, using the common sum on its original row. -/
theorem comparable_gap {g h : Cell → ℤ} {T U : ℤ}
    (gT : Common (fun v => (g v)^3) T) (hU : Common (fun v => (h v)^3) U)
    (order : ∀ v, g v≤h v) (v : Cell) (pos : 0<g v) (strict : g v<h v) :
    (h v)^2<U-T := by
  have cube := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have s : (h v)^3-(g v)^3≤∑ j : Fin 3, ((h (v.1,j))^3-(g (v.1,j))^3) :=
    Finset.single_le_sum (f:=fun j : Fin 3 => (h (v.1,j))^3-(g (v.1,j))^3)
      (fun j _ => sub_nonneg.mpr (cube.monotone (order (v.1,j)))) (Finset.mem_univ v.2)
  have l : (∑ j : Fin 3, (g (v.1,j))^3)=T := gT.1 v.1
  have r : (∑ j : Fin 3, (h (v.1,j))^3)=U := hU.1 v.1
  rw [Finset.sum_sub_distrib,l,r] at s
  exact (AxialSearch.square_lt_cube_gap pos strict).trans_le s

#print axioms row_fibre_le
#print axioms level_row_count
#print axioms row_fibres_le
#print axioms level_divisor_bound
#print axioms descent_width
#print axioms scale_spacing
#print axioms comparable_gap

end OMA.SemiMagicCubes.WholeSquareLevelDeterminant
