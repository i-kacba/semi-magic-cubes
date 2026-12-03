import WholeSquareProjectiveUniform
import AdditiveGrid

/-! A finite menu for nondegenerate four-term unit equations bounds the
projective grids whose transversal pair sums lie in one unit group. -/
namespace OMA.SemiMagicCubes.WholeSquareOrdinaryTransversalUnits

open ResearchClaims

def horizontal (g : Grid ℚ) (i k : Fin 3) : ℚ := g i (k+1)+g i (k+2)
def vertical (g : Grid ℚ) (j l : Fin 3) : ℚ := g (l+1) j+g (l+2) j

def PairSupported (g : Grid ℚ) (A : Set ℚ) : Prop :=
  (∀ i k, horizontal g i k ∈ A) ∧ (∀ j l, vertical g j l ∈ A)

/-- Application of the three-variable nondegenerate unit equation theorem,
after dividing the four-term equation by its fourth positive term.
This is a hypothesis, supplied for a fixed rational S-unit group by
Evertse–Schlickewei–Schmidt, Ann. of Math. 155 (2002), Theorem 1.1. -/
def FiniteQuadMenu (A : Set ℚ) : Prop :=
  ∃ T : Set ℚ, T.Finite ∧
  ∀ a b c d : ℚ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    0 < a → 0 < b → 0 < c → 0 < d → a+b=c+d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → a/c ∈ T

private theorem complementary (i l : Fin 3) (hne : i ≠ l) :
    ∃ k : Fin 3, k ≠ i ∧ (∀ f : Fin 3 → ℚ, f (l+1)+f (l+2)=f i+f k) := by
  have cover : ∀ a b : Fin 3, a ≠ b → a=b+1 ∨ a=b+2 := by decide
  have different : ∀ l : Fin 3, l+1 ≠ l+2 := by decide
  rcases cover i l hne with e | e
  · subst i
    exact ⟨l+2,(different l).symm,fun _ => rfl⟩
  · subst i
    exact ⟨l+1,different l,fun _ => add_comm _ _⟩

private theorem menu_of_pairs {g : Grid ℚ} (pos : ∀ i j, 0 < g i j)
    (inj : g.Injective2) {A T : Set ℚ} (sup : PairSupported g A)
    (menu : ∀ a b c d : ℚ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      0 < a → 0 < b → 0 < c → 0 < d → a+b=c+d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → a/c ∈ T)
    (i k j l : Fin 3) (il : i ≠ l) (jk : j ≠ k) :
    horizontal g i k / vertical g j l ∈ T := by
  obtain ⟨i',ii',row⟩ := complementary i l il
  obtain ⟨j',jj',col⟩ := complementary j k jk
  have h (r : Fin 3) : horizontal g r k = g r j+g r j' := col (g r)
  have v (s : Fin 3) : vertical g s l = g i s+g i' s := row (fun r => g r s)
  apply menu _ (horizontal g i' k) _ (vertical g j' l)
    (sup.1 _ _) (sup.1 _ _) (sup.2 _ _) (sup.2 _ _)
  · rw [h]; exact add_pos (pos _ _) (pos _ _)
  · rw [h]; exact add_pos (pos _ _) (pos _ _)
  · rw [v]; exact add_pos (pos _ _) (pos _ _)
  · rw [v]; exact add_pos (pos _ _) (pos _ _)
  · rw [h,h,v,v]; ring
  · intro e
    rw [h,v] at e
    exact ii' (inj (by linarith only [e] : g i j' = g i' j)).1.symm
  · intro e
    rw [h,v] at e
    exact ii' (inj (by linarith only [e] : g i j = g i' j')).1.symm
  · intro e
    rw [h,v] at e
    exact ii' (inj (by linarith only [e] : g i' j' = g i j)).1
  · intro e
    rw [h,v] at e
    exact ii' (inj (by linarith only [e] : g i' j = g i j')).1

def normal (g : Grid ℚ) : Grid ℚ := fun i j => g i j / horizontal g 0 0

private theorem horizontal_normal (g : Grid ℚ) (i k : Fin 3) :
    horizontal (normal g) i k = horizontal g i k / horizontal g 0 0 := by
  simp only [horizontal,normal,add_div]

private theorem root_from_pairs (g : Grid ℚ) (i j : Fin 3) :
    (horizontal g i (j+1)+horizontal g i (j+2)-horizontal g i j)/2 = g i j := by
  fin_cases j
  · change (g i 2+g i 0+(g i 0+g i 1)-(g i 1+g i 2))/2 = g i 0
    ring
  · change (g i 0+g i 1+(g i 1+g i 2)-(g i 2+g i 0))/2 = g i 1
    ring
  · change (g i 1+g i 2+(g i 2+g i 0)-(g i 0+g i 1))/2 = g i 2
    ring

/-- All shapes with factors in one fixed group are contained in a finite
projective set. Cube additivity is unnecessary for this implication. -/
theorem finite_normalized {A : Set ℚ} (units : FiniteQuadMenu A) :
    (normal '' {g : Grid ℚ | (∀ i j, 0 < g i j) ∧ g.Injective2 ∧ PairSupported g A}).Finite := by
  obtain ⟨T,finiteT,menu⟩ := units
  let H : Set ℚ := (T ×ˢ T).image (fun x => x.1/x.2)
  let U : Set ℚ := ((H ×ˢ H) ×ˢ H).image (fun x => (x.1.1+x.1.2-x.2)/2)
  have finiteH : H.Finite := (finiteT.prod finiteT).image _
  have finiteU : U.Finite := ((finiteH.prod finiteH).prod finiteH).image _
  apply (show {g : Grid ℚ | ∀ i j, g i j ∈ U}.Finite from
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => finiteU).subset
  rintro _ ⟨g,⟨pos,inj,sup⟩,rfl⟩
  have avoids : ∀ i : Fin 3, ∃ l : Fin 3, i ≠ l ∧ 0 ≠ l := by decide
  have hv (j l : Fin 3) : vertical g j l ≠ 0 := (add_pos (pos _ _) (pos _ _)).ne'
  have hn : horizontal g 0 0 ≠ 0 := (add_pos (pos _ _) (pos _ _)).ne'
  have hm (i k : Fin 3) : horizontal (normal g) i k ∈ H := by
    obtain ⟨l,il,zl⟩ := avoids i
    obtain ⟨j,kj,zj⟩ := avoids k
    refine ⟨(horizontal g i k/vertical g j l,horizontal g 0 0/vertical g j l),⟨?_,?_⟩,?_⟩
    · exact menu_of_pairs pos inj sup menu i k j l il kj.symm
    · exact menu_of_pairs pos inj sup menu 0 0 j l zl zj.symm
    · rw [horizontal_normal]
      dsimp only
      field_simp [hv j l,hn] <;> ring
  intro i j
  exact ⟨((horizontal (normal g) i (j+1),horizontal (normal g) i (j+2)),
    horizontal (normal g) i j),⟨⟨hm _ _,hm _ _⟩,hm _ _⟩,root_from_pairs _ _ _⟩

def official (g : Grid ℤ) : Grid ℚ := fun i j => g (cell (i,j)).1 (cell (i,j)).2

private theorem official_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < official g i j := by
  unfold official
  exact_mod_cast hg.2.1 (cell (i,j)).1 (cell (i,j)).2

private theorem official_inj {g : Grid ℤ} (hg : SortedRootGrid g) : (official g).Injective2 := by
  intro i k j l e
  have h : g (cell (i,j)).1 (cell (i,j)).2 = g (cell (k,l)).1 (cell (k,l)).2 := by
    change (g (cell (i,j)).1 (cell (i,j)).2 : ℚ) = (g (cell (k,l)).1 (cell (k,l)).2 : ℚ) at e
    exact_mod_cast e
  exact Prod.mk.inj (cell.injective (Prod.ext (hg.1 h).1 (hg.1 h).2))

private theorem replace_cell (g : Grid ℤ) (i j : Fin 3) :
    normal (official g) (cell.symm (i,j)).1 (cell.symm (i,j)).2 =
      (g i j : ℚ)/horizontal (official g) 0 0 := by
  simp [normal,official]

private theorem remove_reference {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    ((g i j : ℚ)/horizontal (official g) 0 0) /
      ((g 0 0 : ℚ)/horizontal (official g) 0 0) = (g i j : ℚ)/(g 0 0 : ℚ) := by
  have h : horizontal (official g) 0 0 ≠ 0 :=
    (add_pos (official_pos hg _ _) (official_pos hg _ _)).ne'
  have q : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 0 0).ne'
  field_simp [h,q]

/-- In the primitive setting a fixed support for all the ordinary
transversal factors therefore gives finite height. -/
theorem finite_primitive {A : Set ℚ} (units : FiniteQuadMenu A) :
    {g ∈ WholeSquarePrimitiveFiniteness.candidates | PairSupported (official g) A}.Finite := by
  let G := {g ∈ WholeSquarePrimitiveFiniteness.candidates | PairSupported (official g) A}
  have finite : ((fun g => normal (official g)) '' G).Finite := (finite_normalized units).subset (by
    rintro _ ⟨g,⟨hg,sup⟩,rfl⟩
    exact ⟨official g,⟨official_pos hg.1,official_inj hg.1,sup⟩,rfl⟩)
  apply Set.Finite.of_finite_image finite
  intro g hg h hh e
  apply WholeSquareProjectiveUniform.normalize_inj hg.1 hh.1
  have atCell (i j : Fin 3) :
      (g i j : ℚ)/horizontal (official g) 0 0 = (h i j : ℚ)/horizontal (official h) 0 0 := by
    have v := congrArg (fun x : Grid ℚ => x (cell.symm (i,j)).1 (cell.symm (i,j)).2) e
    simpa only [replace_cell] using v
  funext i j
  have v := congrArg₂ (· / ·) (atCell i j) (atCell 0 0)
  rw [remove_reference hg.1.1 i j,remove_reference hh.1.1 i j] at v
  exact v

#print axioms finite_normalized
#print axioms finite_primitive

end OMA.SemiMagicCubes.WholeSquareOrdinaryTransversalUnits
