import ThirdColumnCompletion
import CubeProgressions

/-! The minimum axial gap is recoverable from the nine cube values. -/
namespace OMA.SemiMagicCubes.WholeSquareGapSwapDescent

open ResearchClaims

abbrev Cell := Fin 3 × Fin 3

private def axis (a b : ℤ) (i : Fin 3) : ℤ := ![0,a,a+b] i
private def reading (a b c d : ℤ) (p : Cell) : ℤ :=
  axis a b p.1 + axis c d p.2

private def noProgression (f : Cell → ℤ) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x+f z ≠ 2*f y

private def edge (i : Fin 9) : Cell × Cell :=
  ![((0,1),(1,0)),((0,2),(1,0)),((0,2),(1,1)),((0,1),(2,0)),((0,2),(2,0)),((0,2),(2,1)),((1,1),(2,0)),((1,2),(2,0)),((1,2),(2,1))] i

private def disjoint (i j : Fin 9) : Prop :=
  (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
  (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2

private instance (i j : Fin 9) : Decidable (disjoint i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def edgeDiff (a b c d : ℤ) (i : Fin 9) :=
  reading a b c d (edge i).2-reading a b c d (edge i).1

private theorem matching_cases :
    ∀ i j k : Fin 9, i < j → j < k → disjoint i j → disjoint i k → disjoint j k →
      (i=0 ∧ j=2 ∧ k=7) ∨
      (i=0 ∧ j=2 ∧ k=8) ∨
      (i=0 ∧ j=4 ∧ k=8) ∨
      (i=0 ∧ j=5 ∧ k=6) ∨
      (i=0 ∧ j=5 ∧ k=7) ∨
      (i=0 ∧ j=6 ∧ k=8) ∨
      (i=1 ∧ j=3 ∧ k=8) ∨
      (i=1 ∧ j=6 ∧ k=8) ∨
      (i=2 ∧ j=3 ∧ k=8) := by
  decide +kernel

private theorem signed {x y : ℤ} (h : |x|=|y|) : x=y ∨ x= -y := by
  by_cases a : 0 ≤ x
  · by_cases b : 0 ≤ y
    · exact Or.inl (by simpa only [abs_of_nonneg a,abs_of_nonneg b] using h)
    · exact Or.inr (by simpa only [abs_of_nonneg a,abs_of_neg (lt_of_not_ge b)] using h)
  · by_cases b : 0 ≤ y
    · rw [abs_of_neg (lt_of_not_ge a),abs_of_nonneg b] at h
      exact Or.inr (by omega)
    · rw [abs_of_neg (lt_of_not_ge a),abs_of_neg (lt_of_not_ge b)] at h
      exact Or.inl (by omega)

/-- All disjoint matchings of three incomparable pairs, with all relative
signs, force a repeated cell value or an arithmetic progression. -/
private theorem sorted_mixed_impossible (a b c d : ℤ)
    (inj : Function.Injective (reading a b c d)) (noAP : noProgression (reading a b c d))
    {i j k : Fin 9} (ij : i < j) (jk : j < k)
    (dij : disjoint i j) (dik : disjoint i k) (djk : disjoint j k)
    (e₂ : |edgeDiff a b c d j|=|edgeDiff a b c d i|)
    (e₃ : |edgeDiff a b c d k|=|edgeDiff a b c d i|) : False := by
  have H := matching_cases i j k ij jk dij dik djk
  clear ij jk dij dik djk
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    rcases signed e₂ with e₂|e₂ <;> rcases signed e₃ with e₃|e₃ <;>
      simp [edgeDiff,edge,reading,axis] at e₂ e₃
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,2) (2,1) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,2) : Cell) ≠ (2,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,2) : Cell) ≠ (2,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,1) : Cell) ≠ (1,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,1) : Cell) ≠ (1,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,1) : Cell) ≠ (1,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,1) : Cell) ≠ (1,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,0) : Cell) ≠ (1,1))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,1) (2,0) (2,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,1) (1,2) (2,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,0) : Cell) ≠ (1,1))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,2) : Cell) ≠ (2,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((0,2) : Cell) ≠ (2,0))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((1,1) : Cell) ≠ (2,2))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply (by decide : ((1,1) : Cell) ≠ (2,2))
    apply inj
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (2,1) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (1,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,2) (2,1) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (2,1) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (0,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (1,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (2,0) (1,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (1,0) (2,0) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]
  · apply noAP (0,0) (0,1) (1,2) (by decide) (by decide) (by decide)
    simp [reading,axis]
    linarith only [e₂,e₃]

private theorem disjoint_symm {i j : Fin 9} (h : disjoint i j) : disjoint j i :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

private theorem mixed_impossible (a b c d : ℤ)
    (inj : Function.Injective (reading a b c d)) (noAP : noProgression (reading a b c d))
    {i j k : Fin 9} (dij : disjoint i j) (dik : disjoint i k) (djk : disjoint j k)
    (e₂ : |edgeDiff a b c d j|=|edgeDiff a b c d i|)
    (e₃ : |edgeDiff a b c d k|=|edgeDiff a b c d i|) : False := by
  have ne {i j : Fin 9} (d : disjoint i j) : i ≠ j := by
    rintro rfl
    exact d.1 rfl
  have u := ne dij
  have v := ne dik
  have w := ne djk
  have t := e₃.trans e₂.symm
  let fail (i j k : Fin 9) := @sorted_mixed_impossible a b c d inj noAP i j k
  by_cases ij : i < j
  · by_cases jk : j < k
    · exact fail i j k ij jk dij dik djk e₂ e₃
    by_cases ik : i < k
    · exact fail i k j ik (by omega) dik dij (disjoint_symm djk) e₃ e₂
    · exact fail k i j (by omega) ij (disjoint_symm dik) (disjoint_symm djk) dij e₃.symm t.symm
  · by_cases ik : i < k
    · exact fail j i k (by omega) ik (disjoint_symm dij) djk dik e₂.symm t
    by_cases jk : j < k
    · exact fail j k i jk (by omega) djk (disjoint_symm dij) (disjoint_symm dik) t e₂.symm
    · exact fail k j i (by omega) (by omega) (disjoint_symm djk) (disjoint_symm dik)
        (disjoint_symm dij) t.symm e₃.symm

private theorem edge_lookup :
    ∀ x y : Cell, (x.1 < y.1 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.2 < y.2) →
      ∃ e : Fin 9, (x=(edge e).1 ∧ y=(edge e).2) ∨ (x=(edge e).2 ∧ y=(edge e).1) := by
  decide +kernel

private theorem axis_lower {a b D : ℤ} (Dp : 0 < D) (A : D ≤ a) (B : D ≤ b)
    {i j : Fin 3} (ij : i < j) : D ≤ axis a b j-axis a b i := by
  fin_cases i <;> fin_cases j <;> simp [axis] at * <;> omega

private theorem axis_mono {a b D : ℤ} (Dp : 0 < D) (A : D ≤ a) (B : D ≤ b) :
    Monotone (axis a b) :=
  fun _ _ ij => ij.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => by
    have := axis_lower Dp A B h
    omega

private theorem short_edge {a b c d D : ℤ} (Dp : 0 < D)
    (A : D < a) (B : D < b) (C : D < c) (E : D < d)
    {x y : Cell} (gap : reading a b c d y-reading a b c d x=D) :
    ∃ e : Fin 9, (x=(edge e).1 ∧ y=(edge e).2) ∨ (x=(edge e).2 ∧ y=(edge e).1) := by
  have Ma := axis_mono Dp A.le B.le
  have Mc := axis_mono Dp C.le E.le
  have no_reverse (h₁ : y.1 ≤ x.1) (h₂ : y.2 ≤ x.2) : False := by
    unfold reading at gap
    have n₁ := Ma h₁
    have n₂ := Mc h₂
    omega
  have no_forward (h₁ : x.1 ≤ y.1) (h₂ : x.2 ≤ y.2) : False := by
    unfold reading at gap
    have n₁ := Ma h₁
    have n₂ := Mc h₂
    rcases h₁.eq_or_lt with e₁|l₁
    · rcases h₂.eq_or_lt with e₂|l₂
      · rw [e₁,e₂] at gap
        omega
      · have d : D+1 ≤ axis c d y.2-axis c d x.2 := axis_lower (by omega)
          (by omega : D+1 ≤ c) (by omega : D+1 ≤ d) l₂
        omega
    · have h : D+1 ≤ axis a b y.1-axis a b x.1 := axis_lower (by omega)
        (by omega : D+1 ≤ a) (by omega : D+1 ≤ b) l₁
      omega
  apply edge_lookup x y
  rcases lt_trichotomy x.1 y.1 with h|h|h
  · exact Or.inl ⟨h,lt_of_not_ge fun q => no_forward h.le q⟩
  · by_cases q : x.2 ≤ y.2
    · exact (no_forward h.le q).elim
    · exact (no_reverse h.ge (le_of_not_ge q)).elim
  · exact Or.inr ⟨h,lt_of_not_ge fun q => no_reverse h.le q⟩

private theorem no_short_triple {a b c d D : ℤ} (Dp : 0 < D)
    (A : D < a) (B : D < b) (C : D < c) (E : D < d)
    (inj : Function.Injective (reading a b c d)) (noAP : noProgression (reading a b c d))
    (u v : Fin 3 → Cell) (one : Function.Injective u)
    (rep : ∀ i, reading a b c d (v i)-reading a b c d (u i)=D) : False := by
  let f := reading a b c d
  choose e he using fun i => short_edge Dp A B C E (rep i)
  have nojoin (i j : Fin 3) : v i ≠ u j := by
    intro h
    have p : f (u i)<f (v i) := by have := rep i; dsimp [f]; omega
    have q : f (v i)<f (v j) := by have qe := rep j; rw [←h] at qe; dsimp [f]; omega
    apply noAP (u i) (v i) (v j)
      (fun r => p.ne (congrArg f r)) (fun r => (p.trans q).ne (congrArg f r))
      (fun r => q.ne (congrArg f r))
    have U := rep i
    have V := rep j
    rw [←h] at V
    omega
  have dset {i j : Fin 3} (h : i ≠ j) : disjoint (e i) (e j) := by
    have a₀ : u i ≠ u j := fun ex => h (one ex)
    have a₁ : u i ≠ v j := (nojoin j i).symm
    have a₂ : v i ≠ u j := nojoin i j
    have a₃ : v i ≠ v j := by
      intro q
      apply a₀
      apply inj
      have ei := rep i
      have ej := rep j
      rw [q] at ei
      omega
    rcases he i with ⟨li,ri⟩|⟨li,ri⟩ <;> rcases he j with ⟨lj,rj⟩|⟨lj,rj⟩ <;>
      simp only [li,ri,lj,rj] at a₀ a₁ a₂ a₃
    · exact ⟨a₀,a₁,a₂,a₃⟩
    · exact ⟨a₁,a₀,a₃,a₂⟩
    · exact ⟨a₂,a₃,a₀,a₁⟩
    · exact ⟨a₃,a₂,a₁,a₀⟩
  have eq (i : Fin 3) : |edgeDiff a b c d (e i)|=D := by
    have h := rep i
    rcases he i with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at h
      change edgeDiff a b c d (e i)=D at h
      rw [h,abs_of_pos Dp]
    · rw [l,r] at h
      have v : edgeDiff a b c d (e i)= -D := by unfold edgeDiff; omega
      rw [v,abs_neg,abs_of_pos Dp]
  exact mixed_impossible a b c d inj noAP
    (dset (by decide : (0:Fin 3) ≠ 1)) (dset (by decide : (0:Fin 3) ≠ 2))
    (dset (by decide : (1:Fin 3) ≠ 2)) ((eq 1).trans (eq 0).symm) ((eq 2).trans (eq 0).symm)

def value (g : Grid ℤ) (p : Cell) : ℤ := g p.1 p.2^3

private def a (g : Grid ℤ) : ℤ := value g (1,0)-value g (0,0)
private def b (g : Grid ℤ) : ℤ := value g (2,0)-value g (1,0)
private def c (g : Grid ℤ) : ℤ := value g (0,1)-value g (0,0)
private def d (g : Grid ℤ) : ℤ := value g (0,2)-value g (0,1)

def minGap (g : Grid ℤ) : ℤ := min (min (a g) (b g)) (min (c g) (d g))

def observed (g : Grid ℤ) (D : ℤ) : Prop :=
  0 < D ∧ ∃ u v : Fin 3 → Cell, Function.Injective u ∧
    ∀ i, value g (v i)-value g (u i)=D

private theorem reading_eq {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    reading (a g) (b g) (c g) (d g) p=value g p-value g (0,0) := by
  have h := hg.2.2.2.2 p.1 p.2
  have r (i : Fin 3) : axis (a g) (b g) i=value g (i,0)-value g (0,0) := by
    fin_cases i <;> simp [axis,a,b,value]
  have v (j : Fin 3) : axis (c g) (d g) j=value g (0,j)-value g (0,0) := by
    fin_cases j <;> simp [axis,c,d,value]
  change axis (a g) (b g) p.1+axis (c g) (d g) p.2=_
  rw [r,v]
  dsimp [value]
  omega

private theorem value_injective {g : Grid ℤ} (hg : SortedRootGrid g) :
    Function.Injective (value g) := by
  intro p q eq
  have h := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective eq
  obtain ⟨r,s⟩ := hg.1 h
  exact Prod.ext r s

private theorem no_cube_progression {g : Grid ℤ} (hg : SortedRootGrid g) :
    noProgression (value g) := by
  intro p q r pq _ _ he
  have z : ((g p.1 p.2 : ℤ):ℚ)^3+((g r.1 r.2 : ℤ):ℚ)^3=2*((g q.1 q.2 : ℤ):ℚ)^3 := by
    exact_mod_cast he
  rcases CubeProgressions.rational_cube_progression.mp z with H|H
  · have E : g p.1 p.2=g q.1 q.2 := by exact_mod_cast H.1
    exact pq (value_injective hg (congrArg (fun x : ℤ => x^3) E))
  · have e : g q.1 q.2=0 := by exact_mod_cast H.1
    exact (hg.2.1 _ _).ne' e

/-- A positive difference occurring three times on the old support may
serve as a proposed axial gap only at or above the old axial minimum. -/
theorem observed_ge {g : Grid ℤ} (hg : SortedRootGrid g) {D : ℤ}
    (h : observed g D) : minGap g ≤ D := by
  obtain ⟨Dp,u,v,one,rep⟩ := h
  by_contra mn
  have abcd : D < a g ∧ D < b g ∧ D < c g ∧ D < d g := by
    have := lt_of_not_ge mn
    simpa [minGap,lt_min_iff] using this
  have inj : Function.Injective (reading (a g) (b g) (c g) (d g)) := by
    intro p q h
    rw [reading_eq hg,reading_eq hg] at h
    exact value_injective hg (by omega)
  have noAP : noProgression (reading (a g) (b g) (c g) (d g)) := by
    intro p q r p₁ p₂ p₃ e
    simp only [reading_eq hg] at e
    exact no_cube_progression hg p q r p₁ p₂ p₃ (by omega)
  exact no_short_triple Dp abcd.1 abcd.2.1 abcd.2.2.1 abcd.2.2.2 inj noAP u v one
    (fun i => by simp only [reading_eq hg]; have := rep i; omega)

private theorem row_observed {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : Fin 3} (lt : i < j) : observed g (value g (j,0)-value g (i,0)) := by
  refine ⟨sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.2.1 0 lt)),
    fun k => (i,k),fun k => (j,k),fun _ _ h => congrArg Prod.snd h,?_⟩
  intro k
  dsimp [value]
  have x := hg.2.2.2.2 i k
  have y := hg.2.2.2.2 j k
  omega

private theorem col_observed {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : Fin 3} (lt : i < j) : observed g (value g (0,j)-value g (0,i)) := by
  refine ⟨sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.1 0 lt)),
    fun k => (k,i),fun k => (k,j),fun _ _ h => congrArg Prod.fst h,?_⟩
  intro k
  dsimp [value]
  have x := hg.2.2.2.2 k i
  have y := hg.2.2.2.2 k j
  omega

theorem minimum_observed {g : Grid ℤ} (hg : SortedRootGrid g) :
    IsLeast {D | observed g D} (minGap g) := by
  have h₀ : observed g (a g) := row_observed hg (by decide : (0:Fin 3)<1)
  have h₁ : observed g (b g) := row_observed hg (by decide : (1:Fin 3)<2)
  have h₂ : observed g (c g) := col_observed hg (by decide : (0:Fin 3)<1)
  have h₃ : observed g (d g) := col_observed hg (by decide : (1:Fin 3)<2)
  refine ⟨?_,fun D h => observed_ge hg h⟩
  change observed g (minGap g)
  unfold minGap
  simp only [min_def]
  split_ifs <;> assumption

theorem no_support_descent {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (support : ∀ p : Cell, ∃ q : Cell, value g q=value h p) : minGap g ≤ minGap h := by
  obtain ⟨dp,u,v,one,rep⟩ := (minimum_observed hh).1
  choose take ht using support
  apply observed_ge hg
  refine ⟨dp,take ∘ u,take ∘ v,?_,?_⟩
  · intro i j e
    apply one
    apply value_injective hh
    exact (ht (u i)).symm.trans ((congrArg (value g) e).trans (ht (u j)))
  · intro i
    simpa only [Function.comp_apply,ht] using rep i

theorem minimum_eq_of_same_support {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (forward : ∀ p : Cell, ∃ q : Cell, value g q=value h p)
    (backward : ∀ p : Cell, ∃ q : Cell, value h q=value g p) : minGap g=minGap h :=
  le_antisymm (no_support_descent hg hh forward) (no_support_descent hh hg backward)

/-- The set of starting cubes for an oriented positive gap. -/
def starts (D : ℕ) : Set ℕ :=
  {s | ∃ a b : ℕ, 0 < a ∧ a^3=s ∧ b^3=s+D}

theorem exact_divisor_starts {D s : ℕ} (Dp : 0 < D) :
    s ∈ starts D ↔ ∃ a h : ℕ, 0 < a ∧ a^3=s ∧ 0 < h ∧ h^3 < D ∧
      h ∣ D ∧ 3*(2*a+h)^2+h^2=4*(D/h) := by
  constructor
  · rintro ⟨a,b,ap,as,bs⟩
    have lt : a < b := by
      by_contra hb
      have lo := Nat.pow_le_pow_left (le_of_not_gt hb) 3
      omega
    let h := b-a
    have hp : 0 < h := by dsimp [h]; omega
    have bh : b=a+h := by dsimp [h]; omega
    have eq : (a+h)^3=a^3+D := by rw [←bh,bs,as]
    obtain ⟨hd,hq⟩ := (AxialSearch.divisor_square_iff hp).mp eq
    exact ⟨a,h,ap,as,hp,ThirdColumn.cube_lt_of_pair ap hp eq,hd,hq⟩
  · rintro ⟨a,h,ap,as,hp,_,hd,hq⟩
    exact ⟨a,a+h,ap,as,by rw [←as]; exact (AxialSearch.divisor_square_iff hp).mpr ⟨hd,hq⟩⟩

/-- The three gap lists meet at exactly the appropriate shifted starts.
In particular the middle edge is determined when both anchored lists meet. -/
theorem exact_cyclic_start (D E s : ℕ) :
    (s ∈ starts D ∧ s ∈ starts (D+E)) ↔
      (s ∈ starts D ∧ s+D ∈ starts E ∧ s ∈ starts (D+E)) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_,k⟩
    obtain ⟨a,b,ap,as,bb⟩ := h
    obtain ⟨_,z,_,_,zz⟩ := k
    have bp : 0 < b := by
      by_contra h
      have b0 : b=0 := by omega
      have pos : 0 < a^3 := pow_pos ap 3
      rw [b0] at bb
      omega
    exact ⟨b,z,bp,bb,by simpa only [Nat.add_assoc] using zz⟩
  · rintro ⟨h,_,k⟩
    exact ⟨h,k⟩

#print axioms matching_cases
#print axioms sorted_mixed_impossible
#print axioms observed_ge
#print axioms minimum_observed
#print axioms no_support_descent
#print axioms minimum_eq_of_same_support
#print axioms exact_divisor_starts
#print axioms exact_cyclic_start

end OMA.SemiMagicCubes.WholeSquareGapSwapDescent
