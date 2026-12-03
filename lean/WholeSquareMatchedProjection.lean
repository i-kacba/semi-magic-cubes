import WholeSquareSecantArea
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Quadratic interpolation on the six matched triples of a common-sum square. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedProjection

def matched {R : Type*} [CommRing R] (x y z : Fin 3 → R) (S : R) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → x i^3 + y j^3 + z k^3 = S

def axisX {R : Type*} (g : Fin 3 → Fin 3 → R) : Fin 3 → R := ![g 0 0,g 1 1,g 2 2]
def axisY {R : Type*} (g : Fin 3 → Fin 3 → R) : Fin 3 → R := ![g 2 1,g 0 2,g 1 0]
def axisZ {R : Type*} (g : Fin 3 → Fin 3 → R) : Fin 3 → R := ![g 1 2,g 2 0,g 0 1]

/-- Every common-sum square admits the same coordinate labels at both
occurrences of each root. The six triples run through all permutations
of the three level indices. -/
theorem grid_matched {g : Fin 3 → Fin 3 → ℤ} {S : ℤ}
    (rows : ∀ i, g i 0^3+g i 1^3+g i 2^3=S)
    (cols : ∀ j, g 0 j^3+g 1 j^3+g 2 j^3=S) :
    matched (axisX g) (axisY g) (axisZ g) S := by
  intro i j k hi hj hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [axisX,axisY,axisZ] at hi hj hk ⊢
  all_goals first | linarith only [rows 0] | linarith only [rows 1] | linarith only [rows 2] |
    linarith only [cols 0] | linarith only [cols 1] | linarith only [cols 2]

theorem coordinate_offset {x y z : Fin 3 → ℤ} {S : ℤ} (h : matched x y z S) :
    ∀ i, y i^3 = x i^3+(y 0^3-x 0^3) := by
  have e01 := h 0 1 2 (by decide) (by decide) (by decide)
  have e10 := h 1 0 2 (by decide) (by decide) (by decide)
  have e02 := h 0 2 1 (by decide) (by decide) (by decide)
  have e20 := h 2 0 1 (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  · change y 0^3=x 0^3+(y 0^3-x 0^3)
    ring
  · change y 1^3=x 1^3+(y 0^3-x 0^3)
    linear_combination e01-e10
  · change y 2^3=x 2^3+(y 0^3-x 0^3)
    linear_combination e02-e20

theorem cycle_coordinates {R : Type*} [CommRing R] {x y z : Fin 3 → R} {S : R}
    (h : matched x y z S) : matched y z x S ∧ matched z x y S := by
  constructor
  · intro i j k ij jk ki
    simpa only [add_comm,add_left_comm,add_assoc] using h k i j ki ij jk
  · intro i j k ij jk ki
    simpa only [add_comm,add_left_comm,add_assoc] using h j k i jk ki ij

theorem reindex {R : Type*} [CommRing R] {x y z : Fin 3 → R} {S : R}
    (h : matched x y z S) (e : Equiv.Perm (Fin 3)) :
    matched (x ∘ e) (y ∘ e) (z ∘ e) S :=
  fun i j k ij jk ki => h (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne jk) (e.injective.ne ki)

/-- A common reindexing puts all three coordinate blocks in increasing order. -/
theorem sort_levels {x y z : Fin 3 → ℤ} {S : ℤ} (h : matched x y z S)
    (inj : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin 3),
      StrictMono (x ∘ e) ∧ StrictMono (y ∘ e) ∧ StrictMono (z ∘ e) := by
  let P := Finset.univ.image x
  have pc : P.card=3 := by simp [P, Finset.card_image_of_injective _ inj]
  let f : Fin 3 → ↥P := fun i => ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have fi : Function.Injective f := fun _ _ he => inj (congrArg Subtype.val he)
  have fs : Function.Surjective f := by
    intro w
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp w.property
    exact ⟨i,Subtype.ext e⟩
  let F := Equiv.ofBijective f ⟨fi,fs⟩
  let e := (P.orderIsoOfFin pc).toEquiv.trans F.symm
  have eq (i : Fin 3) : x (e i) = ((P.orderIsoOfFin pc) i).val :=
    congrArg Subtype.val (F.apply_symm_apply ((P.orderIsoOfFin pc) i))
  have sx : StrictMono (x ∘ e) := by
    intro i j ij
    change x (e i)<x (e j)
    rw [eq,eq]
    exact (P.orderIsoOfFin pc).strictMono ij
  have transfer {u v : Fin 3 → ℤ} (hs : StrictMono u) {D : ℤ}
      (level : ∀ i, v i^3=u i^3+D) : StrictMono v := by
    intro i j ij
    have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun t : ℤ => t^3))
    apply cube.lt_iff_lt.mp
    change v i^3<v j^3
    rw [level i,level j]
    simpa [add_comm] using add_lt_add_right (cube (hs ij)) D
  have sr := reindex h e
  have sy := transfer sx (coordinate_offset sr)
  exact ⟨e,sx,sy,transfer sy (coordinate_offset (cycle_coordinates sr).1)⟩

def vandermonde {R : Type*} [CommRing R] (x : Fin 3 → R) : R :=
  (x 1-x 0)*(x 2-x 0)*(x 2-x 1)

def area {R : Type*} [CommRing R] (x y : Fin 3 → R) : R :=
  (x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0)

theorem signed_mixed_moment {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    x 0*y 1+x 1*y 2+x 2*y 0-(x 0*y 2+x 1*y 0+x 2*y 1)=area x y := by
  unfold area
  ring

def pureBlock {R : Type*} [CommRing R] (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i => ![1,x i,x i^2]

def mixedBlock {R : Type*} [CommRing R] (x y : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i => ![y i,y i^2,x i*y i]

/-- Quadratic basis \(1,x,x^2,y,y^2,xy\) at the six off-diagonal pairs. -/
def projection {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
  Matrix.fromBlocks (pureBlock x) (mixedBlock x ![y 1,y 2,y 0])
    (pureBlock x) (mixedBlock x ![y 2,y 0,y 1])

/-- The only factor beyond the two coordinate Vandermondes is the
signed alternating mixed quadratic moment. -/
theorem determinant {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    (projection x y).det = -(vandermonde x * vandermonde y * area x y) := by
  let I : Matrix (Fin 3) (Fin 3) R := 1
  let L := Matrix.fromBlocks I (0 : Matrix (Fin 3) (Fin 3) R) (-I) I
  let P := mixedBlock x ![y 1,y 2,y 0]
  let Q := mixedBlock x ![y 2,y 0,y 1]
  have eL : L.det=1 := by
    unfold L I
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have reduce : L*projection x y=Matrix.fromBlocks (pureBlock x) P 0 (Q-P) := by
    unfold L projection I P Q
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg,add_comm]
  have e : (projection x y).det = (pureBlock x).det*(Q-P).det := by
    rw [← one_mul (projection x y).det, ← eL, ← Matrix.det_mul,
      reduce, Matrix.det_fromBlocks_zero₂₁]
  rw [e, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [pureBlock, mixedBlock, P, Q, vandermonde, area, Matrix.cons_val_two]
  ring

theorem area_ne_zero {x y : Fin 3 → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (xp : 0 < x 0) (yp : 0 < y 0)
    {V : ℤ} (vn : V ≠ 0) (level : ∀ i, y i^3=x i^3+V) :
    area x y ≠ 0 := by
  rcases lt_or_gt_of_ne vn with neg | pos
  · have h := (WholeSquareSecantArea.secant_area hy hx yp xp (neg_pos.mpr neg)
        (fun i => by linarith only [level i])).1
    change 0 < area y x at h
    intro eq
    have anti : area y x = -area x y := by unfold area; ring
    rw [anti,eq,neg_zero] at h
    exact (lt_irrefl 0) h
  · exact (WholeSquareSecantArea.secant_area hx hy xp yp pos level).1.ne'

theorem projection_ne_zero {x y : Fin 3 → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (an : area x y ≠ 0) :
    (projection x y).det ≠ 0 := by
  have vn (t : Fin 3 → ℤ) (ht : StrictMono t) : vandermonde t ≠ 0 := by
    unfold vandermonde
    exact mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (ht (by decide : (0:Fin 3)<1)).ne')
      (sub_ne_zero.mpr (ht (by decide : (0:Fin 3)<2)).ne'))
      (sub_ne_zero.mpr (ht (by decide : (1:Fin 3)<2)).ne')
  rw [determinant]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (vn x hx) (vn y hy)) an)

/-- No nonzero rational polynomial in the quadratic basis vanishes at all
six projected points of the labelled cycle. -/
theorem no_conic {x y : Fin 3 → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (xp : 0 < x 0) (yp : 0 < y 0)
    {V : ℤ} (vn : V ≠ 0) (level : ∀ i, y i^3=x i^3+V)
    (c : Fin 3 ⊕ Fin 3 → ℚ)
    (vanish : (projection (fun i => (x i : ℚ)) (fun i => (y i : ℚ))).mulVec c = 0) :
    c = 0 := by
  have d := projection_ne_zero hx hy (area_ne_zero hx hy xp yp vn level)
  rw [determinant] at d
  have ne : (projection (fun i => (x i:ℚ)) (fun i => (y i:ℚ))).det ≠ 0 := by
    rw [determinant]
    unfold vandermonde area at d ⊢
    dsimp only
    exact_mod_cast d
  apply Matrix.mulVec_injective_of_det_ne_zero ne
  simpa using vanish

theorem area_bound {x y : Fin 3 → ℤ} (hx : StrictMono x) (hy : StrictMono y) :
    |area x y| < (x 2-x 0)*(y 2-y 0) := by
  have x01 : x 0<x 1 := hx (by decide)
  have x12 : x 1<x 2 := hx (by decide)
  have y01 : y 0<y 1 := hy (by decide)
  have y12 : y 1<y 2 := hy (by decide)
  have a : 0 < (x 1-x 0)*(y 2-y 0) := mul_pos (sub_pos.mpr x01) (sub_pos.mpr (y01.trans y12))
  have b : 0 < (x 2-x 0)*(y 1-y 0) := mul_pos (sub_pos.mpr (x01.trans x12)) (sub_pos.mpr y01)
  have da := mul_lt_mul_of_pos_right (sub_lt_sub_right x12 (x 0)) (sub_pos.mpr (y01.trans y12))
  have db := mul_lt_mul_of_pos_left (sub_lt_sub_right y12 (y 0)) (sub_pos.mpr (x01.trans x12))
  apply abs_lt.mpr
  unfold area
  constructor <;> nlinarith only [a,b,da,db]

theorem determinant_bound {x y : Fin 3 → ℤ} (hx : StrictMono x) (hy : StrictMono y) :
    16*|(projection x y).det| < (x 2-x 0)^4*(y 2-y 0)^4 := by
  have vPos {t : Fin 3 → ℤ} (ht : StrictMono t) : 0 < vandermonde t := by
    unfold vandermonde
    exact mul_pos (mul_pos (sub_pos.mpr (ht (by decide : (0:Fin 3)<1)))
      (sub_pos.mpr (ht (by decide : (0:Fin 3)<2)))) (sub_pos.mpr (ht (by decide : (1:Fin 3)<2)))
  have vCap {t : Fin 3 → ℤ} (ht : StrictMono t) :
      4*vandermonde t ≤ (t 2-t 0)^3 := by
    have c : 4*(t 1-t 0)*(t 2-t 1) ≤ (t 2-t 0)^2 := by
      nlinarith only [sq_nonneg ((t 1-t 0)-(t 2-t 1))]
    have h := mul_le_mul_of_nonneg_right c (sub_pos.mpr (ht (by decide : (0:Fin 3)<2))).le
    unfold vandermonde
    nlinarith only [h]
  have u := sub_pos.mpr (hx (by decide : (0:Fin 3)<2))
  have v := sub_pos.mpr (hy (by decide : (0:Fin 3)<2))
  have f := mul_le_mul (vCap hx) (vCap hy) (mul_nonneg (by decide) (vPos hy).le)
    (pow_nonneg u.le 3)
  have f' := mul_le_mul_of_nonneg_right f (abs_nonneg (area x y))
  have g := mul_lt_mul_of_pos_left (area_bound hx hy) (mul_pos (pow_pos u 3) (pow_pos v 3))
  rw [determinant,abs_neg,abs_mul,abs_mul,abs_of_pos (vPos hx),abs_of_pos (vPos hy)]
  nlinarith only [f',g]

/-- A projected-area divisor as large as the product of the two spans
already contradicts a nonzero translated-cube projection. -/
theorem divisor_cutoff {x y : Fin 3 → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (xp : 0 < x 0) (yp : 0 < y 0)
    {V m : ℤ} (vn : V ≠ 0) (level : ∀ i, y i^3=x i^3+V)
    (dvd : m ∣ area x y) :
    m < (x 2-x 0)*(y 2-y 0) := by
  have nz := area_ne_zero hx hy xp yp vn level
  have hb : m ∣ |area x y| := by
    rcases le_total 0 (area x y) with np | nn
    · simpa only [abs_of_nonneg np] using dvd
    · simpa only [abs_of_nonpos nn] using dvd_neg.mpr dvd
  exact (Int.le_of_dvd (abs_pos.mpr nz) hb).trans_lt (area_bound hx hy)

/-- A common-sum-scale divisor of a nonzero projected area
would bound the largest root. -/
theorem height_of_projected_divisor {x y : Fin 3 → ℤ}
    (hx : StrictMono x) (hy : StrictMono y) (xp : 0 < x 0) (yp : 0 < y 0)
    {V m Z S C : ℤ} (vn : V ≠ 0) (level : ∀ i, y i^3=x i^3+V)
    (dvd : m ∣ area x y) (xz : x 2 ≤ Z) (yz : y 2 ≤ Z)
    (hs : Z^3≤S) (cp : 0<C) (budget : S≤C*m) : Z<C := by
  have x02 := hx (by decide : (0:Fin 3)<2)
  have y02 := hy (by decide : (0:Fin 3)<2)
  have zp : 0<Z := (xp.trans x02).trans_le xz
  have cap : (x 2-x 0)*(y 2-y 0)≤Z^2 := by
    rw [pow_two]
    exact mul_le_mul (by omega) (by omega) (by omega) zp.le
  have mm := (divisor_cutoff hx hy xp yp vn level dvd).trans_le cap
  have e : Z^3<C*Z^2 := (hs.trans budget).trans_lt (mul_lt_mul_of_pos_left mm cp)
  by_contra! h
  have bad := mul_le_mul_of_nonneg_right h (sq_nonneg Z)
  nlinarith only [e,bad]

theorem pair_sum_dvd (a b : ℤ) : a+b ∣ a^3+b^3 :=
  ⟨a^2-a*b+b^2,by ring⟩

/-- At fixed cube sum the positive pair sum determines the unordered pair. -/
theorem pair_sum_unique {a b c d : ℤ} (p : 0 < a+b)
    (s : a+b=c+d) (h : a^3+b^3=c^3+d^3) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h₁ : (a+b)^3-(a^3+b^3)=3*(a+b)*(a*b) := by ring
  have h₂ : (c+d)^3-(c^3+d^3)=3*(c+d)*(c*d) := by ring
  rw [←s,←h] at h₂
  have m : (3*(a+b))*(a*b-c*d)=0 := by linear_combination h₂-h₁
  have products := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left
    (mul_ne_zero (by decide) p.ne'))
  have q : (a-c)*(a-d)=0 := by linear_combination a*s-products
  rcases mul_eq_zero.mp q with hc | hd
  · have eq := sub_eq_zero.mp hc
    exact Or.inl ⟨eq,by omega⟩
  · have eq := sub_eq_zero.mp hd
    exact Or.inr ⟨eq,by omega⟩

def PositiveTriple (S : ℚ) (t : Finset ℚ) : Prop :=
  t.card=3 ∧ (∀ x∈t, 0<x) ∧ ∑ x∈t, x^3=S

/-- External elliptic input: through any root of a known positive triple,
one can keep that root and avoid any finite set in the other two positions. -/
def SectionSupply (S : ℚ) : Prop :=
  ∀ a, (∃ t, PositiveTriple S t ∧ a∈t) → ∀ F : Finset ℚ,
    ∃ t, PositiveTriple S t ∧ a∈t ∧ ∀ x∈t, x≠a → x∉F

theorem escape_support {S : ℚ} (supply : SectionSupply S)
    (seed : ∃ t, PositiveTriple S t) (F : Finset ℚ) :
    ∃ t, PositiveTriple S t ∧ Disjoint t F := by
  obtain ⟨t, good⟩ := seed
  obtain ⟨a,ma⟩ : t.Nonempty := Finset.card_pos.mp (by rw [good.1]; decide)
  obtain ⟨u,ug,am,avoid⟩ := supply a ⟨t,good,ma⟩ F
  have ep : 0 < (u.erase a).card := by rw [Finset.card_erase_of_mem am,ug.1]; decide
  obtain ⟨b,bm⟩ := Finset.card_pos.mp ep
  obtain ⟨ba,bu⟩ := Finset.mem_erase.mp bm
  have bf := avoid b bu ba
  obtain ⟨v,vg,_,leave⟩ := supply b ⟨u,ug,bu⟩ F
  refine ⟨v,vg,Finset.disjoint_left.mpr ?_⟩
  intro x xv xf
  by_cases eq : x=b
  · exact bf (eq ▸ xf)
  · exact leave x xv eq xf

/-- The count of pairwise disjoint positive triples is unbounded on a
fixed rational sum whenever the section supply is available. -/
theorem arbitrarily_many_disjoint {S : ℚ} (supply : SectionSupply S)
    (seed : ∃ t, PositiveTriple S t) (n : ℕ) :
    ∃ C : Finset (Finset ℚ), C.card=n ∧ (∀ t∈C, PositiveTriple S t) ∧
      ∀ t∈C, ∀ u∈C, t≠u → Disjoint t u := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
      obtain ⟨C,hcard,hgood,hdis⟩ := ih
      obtain ⟨v,g,dis⟩ := escape_support supply seed (C.biUnion id)
      have outside : v∉C := by
        intro vm
        obtain ⟨x,xv⟩ : v.Nonempty := Finset.card_pos.mp (by rw [g.1]; decide)
        exact Finset.disjoint_left.mp dis xv (Finset.mem_biUnion.mpr ⟨v,vm,xv⟩)
      have neW (u : Finset ℚ) (um : u∈C) : Disjoint v u :=
        dis.mono_right (fun x xu => Finset.mem_biUnion.mpr ⟨u,um,xu⟩)
      refine ⟨insert v C,by rw [Finset.card_insert_of_notMem outside,hcard],?_,?_⟩
      · intro t tm
        rcases Finset.mem_insert.mp tm with rfl | m
        · exact g
        · exact hgood t m
      · intro t tm u um tu
        rcases Finset.mem_insert.mp tm with rfl | m <;>
          rcases Finset.mem_insert.mp um with rfl | l
        · exact (tu rfl).elim
        · exact neW u l
        · exact (neW t m).symm
        · exact hdis t m u l tu

#print axioms grid_matched
#print axioms coordinate_offset
#print axioms cycle_coordinates
#print axioms reindex
#print axioms sort_levels
#print axioms signed_mixed_moment
#print axioms determinant
#print axioms area_ne_zero
#print axioms projection_ne_zero
#print axioms no_conic
#print axioms area_bound
#print axioms determinant_bound
#print axioms divisor_cutoff
#print axioms height_of_projected_divisor
#print axioms pair_sum_dvd
#print axioms pair_sum_unique
#print axioms escape_support
#print axioms arbitrarily_many_disjoint

end OMA.SemiMagicCubes.WholeSquareMatchedProjection
