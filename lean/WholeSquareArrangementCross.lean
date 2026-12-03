import AxialGapSearch
import PrimitiveRootGrid

/-! Whole-family algebra for the five cross cells and the cell hyperplane arrangement. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementCross

open ResearchClaims PrimitiveRoots

abbrev Cell := Fin 3 × Fin 3

def rectangleIn (s : Finset Cell) : Prop :=
  ∃ (i k j l : Fin 3), i ≠ k ∧ j ≠ l ∧ (i,j) ∈ s ∧ (i,l) ∈ s ∧ (k,j) ∈ s ∧ (k,l) ∈ s

instance (s : Finset Cell) : Decidable (rectangleIn s) := by
  unfold rectangleIn
  infer_instance

def rowDegree (s : Finset Cell) (i : Fin 3) : ℕ := (s.filter fun e => e.1=i).card

def colDegree (s : Finset Cell) (j : Fin 3) : ℕ := (s.filter fun e => e.2=j).card

/-- The largest rectangle-free arrangements are the six-cycles. -/
theorem rectangle_free_cap : ∀ s : Finset Cell, ¬ rectangleIn s → s.card ≤ 6 := by
  decide +kernel

theorem maximal_rectangle_free : ∀ s : Finset Cell, ¬ rectangleIn s → s.card=6 →
    (∀ i, rowDegree s i = 2) ∧ (∀ j, colDegree s j = 2) := by
  decide +kernel

def cross (r c : Fin 3) : Finset Cell := Finset.univ.filter fun e => e.1=r ∨ e.2=c

theorem cross_card : ∀ r c, (cross r c).card = 5 := by decide +kernel

/-- A cross is already maximal among rectangle-free subsets. -/
theorem add_to_cross {r c i j : Fin 3} (hi : i ≠ r) (hj : j ≠ c) : rectangleIn (insert (i,j) (cross r c)) := by
  refine ⟨i,r,j,c,hi,hj,?_,?_,?_,?_⟩ <;> simp [cross]

/-- Additive completion of the five coordinates. -/
def complete {R : Type} [AddGroup R] (a b : Fin 3 → R) (d : R) : Grid R :=
  fun i j => a i+b j-d

theorem complete_cross {R : Type} [AddCommGroup R] (a b : Fin 3 → R) (d : R)
    {r c : Fin 3} (ha : a r=d) (hb : b c=d) :
    (∀ i, complete a b d i c=a i) ∧ (∀ j, complete a b d r j=b j) ∧
    ∀ i j k l, complete a b d i j+complete a b d k l=complete a b d i l+complete a b d k j := by
  refine ⟨fun i => ?_,fun j => ?_,fun i j k l => ?_⟩
  · simp [complete,hb]
  · simp [complete,ha]
  · simp only [complete]; abel

/-- Five consecutive edges give free additive coordinates on a six-cycle. -/
def cycleGrid {R : Type} [AddGroup R] (a b c d e : R) : Grid R :=
  fun i j => (![0,c-b,e-(d-(c-b))] : Fin 3 → R) i +
    (![a,b,d-(c-b)] : Fin 3 → R) j

theorem cycle_coordinates {R : Type} [AddCommGroup R] (a b c d e : R) :
    cycleGrid a b c d e 0 0 = a ∧ cycleGrid a b c d e 0 1 = b ∧
    cycleGrid a b c d e 1 1 = c ∧ cycleGrid a b c d e 1 2 = d ∧
    cycleGrid a b c d e 2 2 = e ∧ cycleGrid a b c d e 2 0 = a-b+c-d+e := by
  simp [cycleGrid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  abel

/-- The maximal general-position root cover is a cubic fourfold. -/
theorem cycle_cube_equation {R : Type} [CommRing R] (a b c d e f : R) :
    cycleGrid (a^3) (b^3) (c^3) (d^3) (e^3) 2 0 = f^3 ↔
      a^3+c^3+e^3=b^3+d^3+f^3 := by
  rw [(cycle_coordinates (a^3) (b^3) (c^3) (d^3) (e^3)).2.2.2.2.2]
  constructor <;> intro H <;> linear_combination H

theorem cycle_pair_plane {R : Type} [CommRing R] (s t u : R) :
    cycleGrid (s^3) (s^3) (t^3) (t^3) (u^3) 2 0 = u^3 := by
  apply (cycle_cube_equation _ _ _ _ _ _).mpr
  rfl

/-- Numerical part of the tame cancellation criterion for an orbifold pullback. -/
theorem ramification_index_eq_one {m a : ℕ} (hm : 0 < m) :
    m / Nat.gcd m a = 1 ↔ m ∣ a := by
  have hg := Nat.gcd_dvd_left m a
  constructor
  · intro h
    have eq := Nat.div_mul_cancel hg
    rw [h, one_mul] at eq
    simpa [eq] using Nat.gcd_dvd_right m a
  · intro h
    rw [Nat.gcd_eq_left h, Nat.div_self hm]

/-- Primitivity of any full cube grid is detected on any cross. -/
theorem prime_cross_iff {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3) {p : ℕ} (hp : p.Prime) :
    ((∀ j, (p : ℤ) ∣ g r j) ∧ (∀ i, (p : ℤ) ∣ g i c)) ↔ ∀ i j, (p : ℤ) ∣ g i j := by
  constructor
  · rintro ⟨hr,hc⟩ i j
    have H := AxialSearch.rectangle hg i r j c
    have eq : g i j^3=g i c^3+g r j^3-g r c^3 := by linarith only [H]
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 3) (by
      rw [eq]
      exact dvd_sub (dvd_add (dvd_pow (hc i) (by decide)) (dvd_pow (hr j) (by decide)))
        (dvd_pow (hr c) (by decide)))
  · exact fun h => ⟨h r,fun i => h i c⟩

def lineContent (w : Fin 3 → ℕ) : ℕ := Nat.gcd (w 0) (Nat.gcd (w 1) (w 2))

def lineHeight (w : Fin 3 → ℕ) : ℕ :=
  max (w 0 / lineContent w) (max (w 1 / lineContent w) (w 2 / lineContent w))

theorem lineHeight_le {w : Fin 3 → ℕ} {Z : ℕ} (h : ∀ i, w i ≤ Z) : lineHeight w ≤ Z := by
  unfold lineHeight
  exact max_le ((Nat.div_le_self ..).trans (h 0))
    (max_le ((Nat.div_le_self ..).trans (h 1)) ((Nat.div_le_self ..).trans (h 2)))

private theorem content_dvd (w : Fin 3 → ℕ) (i : Fin 3) : lineContent w ∣ w i := by
  unfold lineContent
  fin_cases i
  · exact Nat.gcd_dvd_left ..
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

theorem quotient_le_height (w : Fin 3 → ℕ) (i : Fin 3) :
    w i / lineContent w ≤ lineHeight w := by
  unfold lineHeight
  fin_cases i
  · exact le_max_left ..
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def row (g : Grid ℤ) (r : Fin 3) (j : Fin 3) : ℕ := (g r j).natAbs

def col (g : Grid ℤ) (c : Fin 3) (i : Fin 3) : ℕ := (g i c).natAbs

/-- The two contents on a cross of a primitive grid are coprime. -/
theorem cross_contents_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (r c : Fin 3) :
    (lineContent (row g r)).Coprime (lineContent (col g c)) := by
  change Nat.gcd _ _ = 1
  by_contra H
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd H
  have pq := (Nat.dvd_gcd_iff.mp pd)
  exact prim p hp ((prime_cross_iff hg r c hp).mp ⟨
    fun j => Int.natCast_dvd.mpr (pq.1.trans (content_dvd _ j)),
    fun i => Int.natCast_dvd.mpr (pq.2.trans (content_dvd _ i))⟩)

private theorem cross_each_line {w v : Fin 3 → ℕ} {a b : Fin 3} (e : w a=v b)
    (hpos : 0 < w a) (hcop : (lineContent w).Coprime (lineContent v)) (i : Fin 3) :
    w i ≤ lineHeight w * lineHeight v := by
  have hd : lineContent w ∣ (v b / lineContent v) := by
    apply hcop.dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel (content_dvd v b), ← e]
    exact content_dvd w a
  have p : 0 < v b / lineContent v := by
    have vp : 0 < v b := e ▸ hpos
    have hb : 0 < lineContent v := by
      by_contra! h
      have z : lineContent v=0 := by omega
      have H := content_dvd v b
      rw [z,zero_dvd_iff] at H
      omega
    have d := Nat.le_of_dvd vp (content_dvd v b)
    exact Nat.div_pos d hb
  have hD : lineContent w ≤ lineHeight v :=
    (Nat.le_of_dvd p hd).trans (quotient_le_height v b)
  calc
    w i = (w i / lineContent w)*lineContent w := (Nat.div_mul_cancel (content_dvd w i)).symm
    _ ≤ _ := Nat.mul_le_mul (quotient_le_height w i) hD

/-- Bounding the two intrinsic projective line heights bounds the entire grid. -/
theorem cross_height_limit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (r c i j : Fin 3) :
    g i j^3 ≤ 2*((lineHeight (row g r)*lineHeight (col g c) : ℕ) : ℤ)^3 := by
  let M := lineHeight (row g r)*lineHeight (col g c)
  have cp := cross_contents_coprime hg prim r c
  have base : 0 < row g r c := Int.natAbs_pos.mpr (hg.2.1 r c).ne'
  have rj := cross_each_line (w := row g r) (v := col g c) (a := c) (b := r) rfl base cp j
  have ci : col g c i ≤ M := by
    simpa [M,mul_comm] using
      cross_each_line (w := col g c) (v := row g r) (a := r) (b := c) rfl base cp.symm i
  have ri' : g r j ≤ (M : ℤ) := by
    simpa [row,M,Int.natAbs_of_nonneg (hg.2.1 r j).le] using (show (row g r j : ℤ) ≤ M by exact_mod_cast rj)
  have ci' : g i c ≤ (M : ℤ) := by
    simpa [col,Int.natAbs_of_nonneg (hg.2.1 i c).le] using (show (col g c i : ℤ) ≤ M by exact_mod_cast ci)
  have P₁ := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun x : ℤ => x^3)).monotone ri'
  have P₂ := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun x : ℤ => x^3)).monotone ci'
  have px : 0 ≤ g r c^3 := pow_nonneg (hg.2.1 r c).le _
  have h := AxialSearch.rectangle hg i r j c
  change g i j^3 ≤ 2*(M : ℤ)^3
  linarith only [h,px,P₁,P₂]

/-- On a positive rectangle with distinct corners the three signed non-pivot
ratios have no nonempty vanishing subsum. -/
theorem rectangle_nondegenerate {a b c d : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (bd : b ≠ d) (cd : c ≠ d) (rect : a+d=b+c) :
    let terms : Fin 3 → ℚ := ![b/a,c/a,-(d/a)]
    (∑ i, terms i) = 1 ∧ ∀ s : Finset (Fin 3), s.Nonempty → (∑ i ∈ s, terms i) ≠ 0 := by
  dsimp only
  have hr : b/a+c/a-d/a = 1 := by
    rw [← add_div, ← sub_div, div_eq_iff ha.ne']
    linarith only [rect]
  have bpos := div_pos hb ha
  have cpos := div_pos hc ha
  have dpos := div_pos hd ha
  have bd' : b/a-d/a ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr bd) ha.ne'
  have cd' : c/a-d/a ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr cd) ha.ne'
  refine ⟨?_,?_⟩
  · simpa [Fin.sum_univ_three, sub_eq_add_neg] using hr
  · intro s hs
    fin_cases s <;> simp at hs <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ← sub_eq_add_neg, ha.ne', hb.ne', hc.ne', hd.ne',
      bd', cd'] <;> linarith

#print axioms rectangle_free_cap
#print axioms maximal_rectangle_free
#print axioms cross_card
#print axioms add_to_cross
#print axioms complete_cross
#print axioms cycle_coordinates
#print axioms cycle_cube_equation
#print axioms cycle_pair_plane
#print axioms ramification_index_eq_one
#print axioms prime_cross_iff
#print axioms cross_contents_coprime
#print axioms cross_height_limit
#print axioms lineHeight_le
#print axioms rectangle_nondegenerate

end OMA.SemiMagicCubes.WholeSquareArrangementCross
