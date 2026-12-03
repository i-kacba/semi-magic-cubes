import WholeSquareMixedCubicBand
import WholeSquareParityDirectionHeight

/-! Exact translation and primitive cube test for the two physical ties. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTranslation

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (ratio)
abbrev I := Fin 3

structure Shape where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def row (s : Shape) : I → ℤ := ![0,s.a,s.a+s.c]
def col (s : Shape) : I → ℤ := ![0,s.b,s.b+s.d]
def offset (s : Shape) (i j : I) := row s i + col s j
def gaps (s : Shape) : Fin 4 → ℤ := ![s.a,s.b,s.c,s.d]
def span (s : Shape) := s.a+s.b+s.c+s.d

def Admissible (s : Shape) : Prop :=
  (∀ i, 0 < gaps s i) ∧ (Finset.univ.gcd (gaps s) = 1) ∧ (offset s).Injective2

/-- This interface takes the four normalized gaps already supplied by a
    physical shape. The numerator and the gcd argument only use these offsets. -/
def Matches (s : Shape) (G : ℤ) (g : Grid ℤ) : Prop :=
  ∀ i j, g i j^3 = g 0 0^3 + G*offset s i j

inductive Tie
  | diagonal
  | offDiagonal
  deriving DecidableEq

def Holds (e : Tie) (g : Grid ℤ) : Prop :=
  match e with
  | .diagonal => ratio g 2 2 = ratio g 0 0
  | .offDiagonal => ratio g 2 0 = ratio g 0 2

def coefficient (s : Shape) (e : Tie) : ℤ :=
  match e with
  | .diagonal => s.c*s.d-s.a*s.b
  | .offDiagonal => s.a*s.d-s.c*s.b

def constant (s : Shape) (e : Tie) : ℤ :=
  match e with
  | .diagonal => s.a*s.b*span s
  | .offDiagonal => s.c*s.b*(s.b+s.d)-s.a*s.d*(s.a+s.c)

def translation (s : Shape) (e : Tie) : ℚ := (constant s e : ℚ)/(coefficient s e : ℚ)

def cell (s : Shape) (t : ℚ) (i j : I) : ℤ :=
  t.num+(t.den:ℤ)*offset s i j

def Test (s : Shape) (e : Tie) : Prop :=
  coefficient s e ≠ 0 ∧ 0 < translation s e ∧
    ∀ i j, ∃ x : ℤ, x^3 = cell s (translation s e) i j

theorem matches_of_gaps {s : Shape} {G : ℤ} {g : Grid ℤ} (hg : SortedRootGrid g)
    (a : g 1 0^3-g 0 0^3 = G*s.a) (c : g 2 0^3-g 1 0^3 = G*s.c)
    (b : g 0 1^3-g 0 0^3 = G*s.b) (d : g 0 2^3-g 0 1^3 = G*s.d) :
    Matches s G g := by
  have r (i : I) : g i 0^3-g 0 0^3 = G*row s i := by
    fin_cases i <;> simp [row,Matrix.cons_val_two] <;> linarith only [a,c]
  have k (j : I) : g 0 j^3-g 0 0^3 = G*col s j := by
    fin_cases j <;> simp [col,Matrix.cons_val_two] <;> linarith only [b,d]
  intro i j
  unfold offset
  rw [mul_add,←r i,←k j]
  linarith only [hg.2.2.2.2 i j]

private theorem physical_products {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Holds .diagonal g ↔ WholeSquareCyclicGrowth.x g = WholeSquareCyclicGrowth.y g) ∧
    (Holds .offDiagonal g ↔ WholeSquareCyclicGrowth.b g = WholeSquareCyclicGrowth.c g) := by
  have nz (i j : I) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.2.1 i j).ne'
  constructor
  · change (g 0 0:ℚ)*g 1 1/((g 0 1:ℚ)*g 1 0) = (g 1 1:ℚ)*g 2 2/((g 1 2:ℚ)*g 2 1) ↔ _
    rw [div_eq_div_iff (mul_ne_zero (nz 0 1) (nz 1 0)) (mul_ne_zero (nz 1 2) (nz 2 1))]
    unfold WholeSquareCyclicGrowth.x WholeSquareCyclicGrowth.y
    constructor
    · intro h
      have e : (g 0 1:ℚ)*g 1 0*g 2 2 = (g 0 0:ℚ)*g 1 2*g 2 1 := by
        apply mul_left_cancel₀ (nz 1 1)
        linear_combination -h
      exact_mod_cast e
    · intro h
      have e : (g 0 1:ℚ)*g 1 0*g 2 2 = (g 0 0:ℚ)*g 1 2*g 2 1 := by exact_mod_cast h
      linear_combination -(g 1 1:ℚ)*e
  · change (g 0 1:ℚ)*g 1 2/((g 0 2:ℚ)*g 1 1) = (g 1 0:ℚ)*g 2 1/((g 1 1:ℚ)*g 2 0) ↔ _
    rw [div_eq_div_iff (mul_ne_zero (nz 0 2) (nz 1 1)) (mul_ne_zero (nz 1 1) (nz 2 0))]
    unfold WholeSquareCyclicGrowth.b WholeSquareCyclicGrowth.c WholeSquareCanonicalCyclic.cycle
      WholeSquareCanonicalCyclic.trGrid
    constructor
    · intro h
      have e : (g 0 1:ℚ)*g 1 2*g 2 0 = (g 1 0:ℚ)*g 2 1*g 0 2 := by
        apply mul_left_cancel₀ (nz 1 1)
        linear_combination h
      have e' : (g 0 2:ℚ)*g 1 0*g 2 1 = (g 2 0:ℚ)*g 0 1*g 1 2 := by
        linear_combination -e
      exact_mod_cast e'
    · intro h
      have e : (g 0 2:ℚ)*g 1 0*g 2 1 = (g 2 0:ℚ)*g 0 1*g 1 2 := by exact_mod_cast h
      linear_combination -(g 1 1:ℚ)*e

/-- The diagonal uses the inverse defect and the off-diagonal uses the
    ordinary defect. The signs match the omitted-index convention of ratio. -/
theorem linear_tie {s : Shape} {G : ℤ} {g : Grid ℤ} (hg : SortedRootGrid g) (Gp : 0 < G)
    (m : Matches s G g) (e : Tie) :
    Holds e g ↔ coefficient s e * g 0 0^3 = G*constant s e := by
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have eq := physical_directions hg
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have p : leftGap g=G*s.b := by
    unfold leftGap
    have h := m 0 1
    norm_num [offset,row,col] at h
    linarith only [h]
  open WholeSquareParityDirectionHeight in
  have u : rightGap g=G*s.d := by
    unfold rightGap
    have h := m 0 2
    have k := m 0 1
    norm_num [offset,row,col,Matrix.cons_val_two] at h k
    linear_combination h-k
  open WholeSquareParityDirectionHeight in
  have r : downGap g=G*s.a := by
    unfold downGap
    have h := m 1 0
    norm_num [offset,row,col] at h
    linarith only [h]
  open WholeSquareParityDirectionHeight in
  have v : upGap g=G*s.c := by
    unfold upGap
    have h := m 2 0
    have k := m 1 0
    norm_num [offset,row,col,Matrix.cons_val_two] at h k
    linear_combination h-k
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have even : evenFirst g-evenSecond g =
      -(G^2)*(coefficient s .offDiagonal*g 0 0^3-G*constant s .offDiagonal) := by
    dsimp only at eq
    rw [eq.1,eq.2.1,p,u,r,v]
    unfold ea eb ec ed base coefficient constant
    ring
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have odd : oddFirst g-oddSecond g =
      G^2*(coefficient s .diagonal*g 0 0^3-G*constant s .diagonal) := by
    dsimp only at eq
    rw [eq.2.2.1,eq.2.2.2,p,u,r,v]
    unfold oa ob oc od base coefficient constant span
    ring
  have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have evenZero : b g=c g ↔ evenFirst g-evenSecond g=0 := by
    unfold evenFirst evenSecond
    constructor
    · intro h; rw [h,sub_self]
    · intro h; apply cube.injective; linarith only [h]
  open WholeSquareParityDirectionHeight WholeSquareCyclicGrowth in
  have oddZero : x g=y g ↔ oddFirst g-oddSecond g=0 := by
    unfold oddFirst oddSecond
    constructor
    · intro h; rw [h,sub_self]
    · intro h; apply cube.injective; linarith only [h]
  cases e
  · rw [(physical_products hg).1,oddZero,odd,mul_eq_zero]
    simp [Gp.ne',sub_eq_zero]
  · rw [(physical_products hg).2,evenZero,even,mul_eq_zero]
    simp [Gp.ne',sub_eq_zero]

theorem diagonal_coefficient_pos {s : Shape} (hs : Admissible s) {G X : ℤ}
    (Gp : 0 < G) (Xp : 0 < X)
    (e : coefficient s .diagonal * X = G*constant s .diagonal) :
    0 < coefficient s .diagonal := by
  have ga : 0<s.a := hs.1 0
  have gb : 0<s.b := hs.1 1
  have gc : 0<s.c := hs.1 2
  have gd : 0<s.d := hs.1 3
  apply pos_of_mul_pos_left (show 0<coefficient s .diagonal*X from e.symm ▸ ?_) Xp.le
  unfold constant span
  positivity

theorem off_diagonal_coefficient_ne {s : Shape} (hs : Admissible s) {G X : ℤ}
    (Gp : 0<G) (e : coefficient s .offDiagonal*X = G*constant s .offDiagonal) :
    coefficient s .offDiagonal ≠ 0 := by
  have ga : 0<s.a := hs.1 0
  have gd : 0<s.d := hs.1 3
  intro z
  have z' : constant s .offDiagonal=0 := by
    rw [z,zero_mul,eq_comm,mul_eq_zero] at e
    exact e.resolve_left Gp.ne'
  unfold coefficient at z
  unfold constant at z'
  have eq : (s.a*s.d)*((s.b+s.d)-(s.a+s.c))=0 := by
    linear_combination z' +(s.b+s.d)*z
  have swap : offset s 0 2=offset s 2 0 := by
    have w := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero ga.ne' gd.ne')
    change 0+(s.b+s.d)=(s.a+s.c)+0
    linarith only [w]
  exact (by decide : (0:I)≠2) (hs.2.2 (a₁:=0) (a₂:=2) (b₁:=2) (b₂:=0) swap).1

theorem translation_eq {s : Shape} (hs : Admissible s) {G : ℤ} {g : Grid ℤ}
    (hg : SortedRootGrid g) (Gp : 0<G) (m : Matches s G g) {e : Tie} (h : Holds e g) :
    coefficient s e ≠ 0 ∧ translation s e = (g 0 0:ℚ)^3/G := by
  have eq := (linear_tie hg Gp m e).mp h
  have n : coefficient s e ≠ 0 := by
    cases e
    · exact (diagonal_coefficient_pos hs Gp (pow_pos (hg.2.1 0 0) 3) eq).ne'
    · exact off_diagonal_coefficient_ne hs Gp eq
  refine ⟨n,?_⟩
  unfold translation
  apply (div_eq_div_iff (by exact_mod_cast n) (by exact_mod_cast Gp.ne')).mpr
  exact_mod_cast (show constant s e*G = g 0 0^3*coefficient s e by
    linear_combination -eq)

def separator (s : Shape) := s.a*s.c*(s.d-s.b)-s.b*s.d*(s.c-s.a)

theorem translation_resultant (s : Shape) :
    constant s .diagonal*coefficient s .offDiagonal-
      constant s .offDiagonal*coefficient s .diagonal = (s.a+s.c)*(s.b+s.d)*separator s := by
  unfold coefficient constant span separator
  ring

private theorem no_both {g : Grid ℤ} (hg : SortedRootGrid g) :
    ¬ (Holds .diagonal g ∧ Holds .offDiagonal g) := by
  rintro ⟨x,b⟩
  have ex := (physical_products hg).2.mp b
  have ox := (physical_products hg).1.mp x
  rcases WholeSquareParityDirectionHeight.one_distinct hg with e|o
  · apply e
    simp [WholeSquareParityDirectionHeight.evenFirst,WholeSquareParityDirectionHeight.evenSecond,ex]
  · apply o
    simp [WholeSquareParityDirectionHeight.oddFirst,WholeSquareParityDirectionHeight.oddSecond,ox]

/-- A zero resultant forces both physical ties. The existing arithmetic
    exclusion of a double tie therefore rejects the entire shape locus. -/
theorem separator_ne_zero {s : Shape} (hs : Admissible s) {G : ℤ} {g : Grid ℤ}
    (hg : SortedRootGrid g) (Gp : 0 < G) (m : Matches s G g) {e : Tie} (h : Holds e g) :
    separator s ≠ 0 := by
  intro z
  have res := translation_resultant s
  rw [z,mul_zero] at res
  have ne := (translation_eq hs hg Gp m h).1
  have eq := (linear_tie hg Gp m e).mp h
  apply no_both hg
  cases e
  · refine ⟨h,(linear_tie hg Gp m .offDiagonal).mpr ?_⟩
    apply mul_left_cancel₀ ne
    linear_combination coefficient s .offDiagonal*eq+G*res
  · refine ⟨(linear_tie hg Gp m .diagonal).mpr ?_,h⟩
    apply mul_left_cancel₀ ne
    linear_combination coefficient s .diagonal*eq-G*res

#print axioms matches_of_gaps
#print axioms linear_tie
#print axioms diagonal_coefficient_pos
#print axioms off_diagonal_coefficient_ne
#print axioms translation_eq
#print axioms translation_resultant
#print axioms separator_ne_zero

end OMA.SemiMagicCubes.WholeSquareTieTranslation
