import WholeSquareEllipticPhaseControl

/-! Minimal phase graphs and the mixed degree budget of the four binomials.
The written argument supplies the geometry and canonical mixed height formula. -/
namespace OMA.SemiMagicCubes.WholeSquarePairMixedBezout

open WholeSquareFullEllipticProduct (pairs)
open WholeSquareEllipticPhaseControl (Phases three_phases)
open scoped BigOperators

def decode (x : Fin 8 → ZMod 3) : Fin 9 → ZMod 3 := Fin.cases 0 x

def edgeRead {m : ℕ} (edges : Fin m → Fin 9 × Fin 9)
    (x : Fin 8 → ZMod 3) (i : Fin m) : ZMod 3 :=
  decode x (edges i).1 + decode x (edges i).2

/-- A pivot and fewer than eight additive phase constraints cannot fix a grid. -/
theorem edge_minimum {m : ℕ} (edges : Fin m → Fin 9 × Fin 9)
    (h : ∀ x : Fin 9 → ZMod 3, x 0 = 0 →
      (∀ i, x (edges i).1 + x (edges i).2 = 0) → x = 0) : 8 ≤ m := by
  have inj : Function.Injective (edgeRead edges) := by
    intro x y heq
    let f : Fin 9 → ZMod 3 := fun i => decode x i - decode y i
    have zero := h f (by simp [f, decode]) (by
      intro i
      have eq := congrFun heq i
      unfold edgeRead at eq
      dsimp [f]
      rw [sub_add_sub_comm, eq, sub_self])
    funext j
    have zj := congrFun zero j.succ
    exact sub_eq_zero.mp (by simpa [f, decode] using zj)
  have card : (3 : ℕ)^8 ≤ 3^m := by
    simpa [Fintype.card_pi, ZMod.card] using Fintype.card_le_of_injective (edgeRead edges) inj
  by_contra hn
  exact (not_lt_of_ge card) (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega))

abbrev Mask := Fin 3 → Bool

def active (s : Mask) : ℕ := (Finset.univ.filter fun p => s p = true).card

/-- Missing one edge permits a nonzero 2-coloring of the axis graph. -/
def axisColor (s : Mask) (j : Fin 3) : ZMod 3 :=
  let center : Fin 3 := if s 0 = false then 2 else if s 1 = false then 1 else 0
  if j = center then -1 else 1

/-- With at most one edge, an opposite coloring can vanish at the pivot. -/
def away (s : Mask) : Fin 3 → ZMod 3 :=
  if s 0 then ![0,0,1] else if s 1 then ![0,1,0] else ![0,1,-1]

def respects (s : Mask) (x : Fin 3 → ZMod 3) : Prop :=
  ∀ p : Fin 3, s p = true → x (pairs p).1 + x (pairs p).2 = 0

theorem axis_color_safe : ∀ s : Mask, active s ≤ 2 →
    respects s (axisColor s) ∧ (∀ j, axisColor s j ≠ 0) := by
  unfold respects
  decide +kernel

theorem away_safe : ∀ s : Mask, active s ≤ 1 →
    respects s (away s) ∧ away s 0 = 0 ∧ (∃ j, away s j ≠ 0) := by
  unfold respects
  decide +kernel

def respectsGrid (H V : Mask) (e : Phases) : Prop :=
  (∀ i, respects H (e i)) ∧ ∀ j, respects V (fun i => e i j)

theorem phase_product {H V : Mask} {u v : Fin 3 → ZMod 3}
    (hu : respects V u) (hv : respects H v) :
    respectsGrid H V (fun i j => u i * v j) := by
  constructor
  · intro i p hp
    rw [← mul_add, hv p hp, mul_zero]
  · intro j p hp
    rw [← add_mul, hu p hp, zero_mul]

/-- If at most two labels per direction occur, one label in either direction
leaves a nonzero phase even after the whole pivot component is fixed. -/
theorem fragmented {H V : Mask} (hH : active H ≤ 2) (hV : active V ≤ 2)
    (few : active H ≤ 1 ∨ active V ≤ 1) :
    ∃ e : Phases, e 0 0 = 0 ∧ e ≠ 0 ∧ respectsGrid H V e := by
  rcases few with hf | hf
  · obtain ⟨ha,h0,j,hj⟩ := away_safe H hf
    obtain ⟨hc,hn⟩ := axis_color_safe V hV
    refine ⟨fun i j => axisColor V i * away H j, by simp only [h0, mul_zero], ?_, phase_product hc ha⟩
    intro e
    exact mul_ne_zero (hn 0) hj (congrFun (congrFun e 0) j)
  · obtain ⟨ha,h0,i,hi⟩ := away_safe V hf
    obtain ⟨hc,hn⟩ := axis_color_safe H hH
    refine ⟨fun i j => away V i * axisColor H j, by simp only [h0, zero_mul], ?_, phase_product ha hc⟩
    intro e
    exact mul_ne_zero hi (hn 0) (congrFun (congrFun e i) 0)

theorem three_labels_needed {H V : Mask}
    (exactSigns : ∀ e : Phases, e 0 0 = 0 → respectsGrid H V e → e = 0) :
    3 ≤ active H + active V := by
  by_contra h
  have hf : active H ≤ 1 ∨ active V ≤ 1 := by omega
  obtain ⟨p,h0,hn,hs⟩ := fragmented (by omega : active H ≤ 2) (by omega : active V ≤ 2) hf
  exact hn (exactSigns p h0 hs)

/-- Two strips need three pair checks, while the pivot strip needs two. -/
theorem horizontal_complete {e : Phases} (h0 : e 0 0 = 0)
    (a : e 0 0 + e 0 1 = 0) (b : e 0 0 + e 0 2 = 0)
    (h : ∀ i, i ≠ 0 → ∀ p, e i (pairs p).1 + e i (pairs p).2 = 0) : e = 0 := by
  funext i j
  by_cases hi : i = 0
  · subst i
    have h1 : e 0 1 = 0 := by simpa [h0] using a
    have h2 : e 0 2 = 0 := by simpa [h0] using b
    fin_cases j <;> assumption
  · have ab : e i 0 + e i 1 = 0 := h i hi 0
    have ac : e i 0 + e i 2 = 0 := h i hi 1
    have bc : e i 1 + e i 2 = 0 := h i hi 2
    obtain ⟨h0,h1,h2⟩ := three_phases ab ac bc
    fin_cases j <;> assumption

theorem common_start_binomial {K : Type*} [Field K] (x y h k : K) :
    (x / h) * (y / k) = (x / k) * (y / h) := by
  simp only [div_eq_mul_inv]
  ring

theorem triangle_binomial {K : Type*} [Field K] (x y z a b c : K) :
    (y / c) * (z / b) * (x / a) = (z / c) * (y / a) * (x / b) := by
  simp only [div_eq_mul_inv]
  ring

theorem recover_span {K : Type*} [Field K] {s t : K}
    (hs : s ≠ 0) (h1 : s ≠ 1) (ht : t + s ≠ 0) :
    s = ((t + 1) / (s - 1) + 1) / ((t + 1) / (s - 1) - t / s) := by
  have hn := sub_ne_zero.mpr h1
  have diff : (t + 1) / (s - 1) - t / s = (t + s) / ((s - 1) * s) := by
    field_simp
    ring
  rw [diff]
  apply (eq_div_iff (div_ne_zero ht (mul_ne_zero hn hs))).2
  field_simp
  ring

abbrev Slot := Fin 8
def row (x : Slot) : Fin 3 := if x.val < 2 then 0 else if x.val < 5 then 1 else 2

def fourSets := (Finset.univ : Finset Slot).powersetCard 4
def fiveSets := (Finset.univ : Finset Slot).powersetCard 5

def firstChoices : List Slot := [0,1,2,3]
def secondChoices : List Slot := [0,1,5,6]
def thirdChoices : List Slot := [2,3,4]
def fourthChoices : List Slot := [5,6,7]

def squarefreeTerms : List (Finset Slot) := do
  let a ← firstChoices
  let b ← secondChoices
  let c ← thirdChoices
  let d ← fourthChoices
  let I : Finset Slot := {a,b,c,d}
  if I.card = 4 then [I] else []

def beta (I : Finset Slot) : ℕ := (squarefreeTerms.filter (· = I)).length
def mu (J : Finset Slot) : ℕ := ∑ I ∈ J.powersetCard 4, beta I

theorem projection_budget :
    (fourSets.filter fun I => ∀ r : Fin 3, ∃ i ∈ I, row i = r).card = 45 ∧
    (3 : ℕ)^4 * 3^3 = 2187 ∧ Nat.factorial 4 * 45 * 2187 = 2361960 ∧
    2 * 3^3 = 54 := by decide +kernel

theorem incidence_budget : squarefreeTerms.length = 82 ∧
    (fourSets.filter fun I => 0 < beta I).card = 54 ∧
    (∀ J ∈ fiveSets, mu J ≤ 12 ∧ (mu J = 0 ∨ 4 ≤ mu J)) ∧
    (fiveSets.filter fun J => mu J = 0) = {{0,1,2,3,4}, {0,1,5,6,7}} := by
  decide +kernel

theorem signed_slot_floor {m : ℕ} {a s P : ℝ}
    (hm : 4 ≤ m) (ha : 0 ≤ a) (hs : a ≤ s) (h : (81 : ℝ) * m * s ≤ P) :
    324 * a ≤ P := by
  have mge : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 4 * a ≤ (m : ℝ) * a := mul_le_mul_of_nonneg_right mge ha
  have h2 : (m : ℝ) * a ≤ m * s := mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith [h1.trans h2]

theorem absorption_constants : (81 : ℕ) * 12 = 972 ∧ (81 : ℕ) * 16 = 1296 := by norm_num

theorem spectral_absorption {residual total budget : ℝ}
    (lower : 324 * residual ≤ budget) (upper : budget < total) :
    residual < total / 324 := by linarith

#print axioms edge_minimum
#print axioms axis_color_safe
#print axioms away_safe
#print axioms phase_product
#print axioms fragmented
#print axioms three_labels_needed
#print axioms horizontal_complete
#print axioms common_start_binomial
#print axioms triangle_binomial
#print axioms recover_span
#print axioms projection_budget
#print axioms incidence_budget
#print axioms signed_slot_floor
#print axioms absorption_constants
#print axioms spectral_absorption

end OMA.SemiMagicCubes.WholeSquarePairMixedBezout
