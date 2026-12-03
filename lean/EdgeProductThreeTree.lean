import CubeRectangle
import EdgeProductThreeValuation
import EdgeProductThreePatterns

/-!
# From six integer marks to the finite tree enumeration

`regularShape`: in a positive sorted additive grid of integer cubes in which no edge product
has `v₃ P ≡ 0 (mod 4)`, the rectangles with `v₃ P ≡ 3 (mod 4)` form one of the five shapes of
`RestrictedRectangleShape`. Nothing is assumed about the edge products away from 3.
Equivalently (`oddPoleShape`): if every slope with a pole at 3 has a pole of odd order, the
rectangles with 3-integral slope form one of the five shapes. `restrictedRectangleShape :
RestrictedRectangleShape` (statement in `CubeRectangle.lean`) follows, since a product `9 t⁴` or
`27 t⁴` has `v₃ P mod 4 = 2` or `3`.

The chain, for the six distinct marks `r i = g i 0 ^ 3`, `c j = g 0 0 ^ 3 - g 0 j ^ 3`
(labels `0,1,2` rows, `3,4,5` columns, label `i` is bit `i`):

* `ball m a r` is the mask of marks whose difference with mark `a` has 3-adic valuation `≥ r`.
  `split` cuts a ball of exact depth `d` by the digit of `(m k - m a) / 3^d` mod 3, so it has
  two or three children, each a smaller ball, and `exists_tree`/`root_tree` produce
  `t ∈ trees 5 63` listing exactly the balls with at least two marks (`Good`), every later node
  inside or disjoint from every earlier one.
* `lookup` shows the lookup of `classify` returns the least ball containing a query; for a pair
  or triple its depth is the pair valuation or the smaller of two valuations from the centre.
  The assignment `α` sets bit `k` to the depth parity of the `k`-th node (`zip_parity`).
* `rect_data` reads `rectExcess` and, at `α`, the depth-sum parity off one rectangle of the
  tree, using `inside_excess` (a mark lies outside the least ball of two others exactly when the
  corresponding `excess` is one). `grid_rect` supplies, for an actual grid and without class
  assumptions, `v₃ P mod 4 ≠ 1`, the slope trichotomy and the residue parity equation
  (`rectangle_residue`, `edge_product_slope_three`); `rect_ok` and `shape_of_parity` feed them
  to `classify`.
* `surviving_allowed` reads the parent certificate `finite_tree_certificate`
  (EdgeProductThreePatterns.lean) through verbatim public copies of its private definitions;
  `shape_of_allowed` checks the 25 allowed masks against the five shapes.

Build this module and its imports with `lake build +EdgeProductThreeTree`.
-/

namespace OMA.SemiMagicCubes.ThreeAdicTree

open OMA.SemiMagicCubes OMA.SemiMagicCubes.ThreeAdicPatterns

/-! ## Public restatements of the tree enumeration -/

/-- Public copy of the private singleton test used by `trees`. -/
def single' (s : ℕ) : Bool := s != 0 && (s &&& (s - 1)) == 0

theorem trees_zero (s : ℕ) : trees 0 s = if single' s then [[]] else [] := rfl

/-- The trees below a fixed split `cs` of the root `s`, as enumerated by `trees`. -/
def below (n s : ℕ) (cs : List ℕ) : List Tree := match cs with
  | [a, b] => (trees n a).flatMap fun l => (trees n b).map fun r => s :: (l ++ r)
  | [a, b, c] => (trees n a).flatMap fun l =>
      (trees n b).flatMap fun m => (trees n c).map fun r => s :: (l ++ m ++ r)
  | _ => []

theorem trees_succ (n s : ℕ) :
    trees (n + 1) s = if single' s then [[]] else (children s).flatMap (below n s) := by
  rw [trees]; rfl

/-- The loop of `children` written as a list; `children s` is its reverse. -/
def emit (s : ℕ) : List (List ℕ) :=
  (List.range' 1 (s - 1)).flatMap fun a =>
    if a &&& s == a then
      (if a < s ^^^ a then [[a, s ^^^ a]] else []) ++
        ((List.range' (a + 1) ((s ^^^ a) - (a + 1))).filterMap fun b =>
          if b &&& (s ^^^ a) == b && b < (s ^^^ a) ^^^ b then some [a, b, (s ^^^ a) ^^^ b]
          else none)
    else []

set_option maxRecDepth 100000 in
theorem children_eq : ∀ s < 64, children s = (emit s).reverse := by decide +kernel

/-- Public copy of the private lookup of the least node containing a query. -/
def ballQ (nodes : List (ℕ × ℕ)) (query : ℕ) : ℕ × ℕ :=
  nodes.foldl (fun acc n => if n.1 &&& query == query then n else acc) (0, 0)

def parityColumns' : List ℕ :=
  [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

/-- Excess count and depth-parity column of one rectangle of `classify`: rows `a, b`,
columns `c, d` as one-bit masks. -/
def rectData (nodes : List (ℕ × ℕ)) (a b c d : ℕ) : ℕ × ℕ :=
  let r := ballQ nodes (a ||| b)
  let s := ballQ nodes (c ||| d)
  let inside := fun (leaf node : ℕ) => (leaf &&& node == 0).toNat
  (inside a s.1 + inside b s.1 + inside c r.1 + inside d r.1,
    r.2 ^^^ s.2 ^^^ (ballQ nodes (a ||| c ||| d)).2 ^^^
      (ballQ nodes (b ||| c ||| d)).2 ^^^ (ballQ nodes (a ||| b ||| c)).2 ^^^
      (ballQ nodes (a ||| b ||| d)).2)

/-- One rectangle of `classify`. -/
def step (nodes : List (ℕ × ℕ)) (st : ℕ × ℕ) (a b c d : ℕ) : ℕ × ℕ :=
  let e := (rectData nodes a b c d).1
  let h := (rectData nodes a b c d).2
  let target := (2 + e % 2 + e) / 2 % 2
  (st.1 &&& (if target == 1 then h else 4294967295 ^^^ h), 2 * st.2 + e % 2)

/-- `classify` with its two loops unrolled. -/
def classifyClean (t : List ℕ) : ℕ × ℕ :=
  let nodes := t.zip parityColumns'
  let st := (4294967295, 0)
  let st := step nodes st 1 2 8 16
  let st := step nodes st 1 2 8 32
  let st := step nodes st 1 2 16 32
  let st := step nodes st 1 4 8 16
  let st := step nodes st 1 4 8 32
  let st := step nodes st 1 4 16 32
  let st := step nodes st 2 4 8 16
  let st := step nodes st 2 4 8 32
  let st := step nodes st 2 4 16 32
  st

theorem classify_eq (t : List ℕ) : classify t = classifyClean t := rfl

/-- Verbatim public copies of the private summary functions of the certificate. -/
def rootSummary' (cs : List Nat) : Nat × Nat := Id.run do
  let sub := match cs with
    | [a,b] => (trees 4 a).flatMap fun l => (trees 4 b).map fun r => 63 :: (l ++ r)
    | [a,b,c] => (trees 4 a).flatMap fun l =>
        (trees 4 b).flatMap fun m => (trees 4 c).map fun r => 63 :: (l ++ m ++ r)
    | _ => []
  let mut surviving := 0
  for t in sub do
    let (assignments, mask) := classify t
    if assignments != 0 then surviving := surviving ||| (1 <<< mask)
  return (sub.length, surviving)

def combine' (summaries : List (Nat × Nat)) : Nat × Nat :=
  summaries.foldl (fun (n, masks) (m, more) => (n+m, masks ||| more)) (0,0)

def expected' : Nat := Id.run do
  let mut bits := 0
  for m in [0:512] do
    if allowedMask m then bits := bits ||| (1 <<< m)
  return bits

/-- The parent certificate, restated through the public copies. -/
theorem cert' : combine' ((children 63).map rootSummary') = (2485, expected') :=
  finite_tree_certificate

theorem forIn_ite_yield {α : Type} (l : List α) (init : ℕ) (c : α → Bool) (f : α → ℕ → ℕ) :
    forIn (m := Id) l init (fun t s => if c t = true then pure (ForInStep.yield (f t s))
      else pure (ForInStep.yield s)) =
      pure (l.foldl (fun s t => if c t then f t s else s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    by_cases h : c x = true <;> simp [h, ih]

theorem foldl_or_testBit {α : Type} (l : List α) (c : α → Bool) (f : α → ℕ) (init : ℕ)
    (x : α) (hx : x ∈ l) (hc : c x = true) :
    (l.foldl (fun s t => if c t then s ||| 1 <<< f t else s) init).testBit (f x) = true := by
  have mono : ∀ (l : List α) (init : ℕ) (k : ℕ), init.testBit k = true →
      (l.foldl (fun s t => if c t then s ||| 1 <<< f t else s) init).testBit k = true := by
    intro l
    induction l with
    | nil => intro init k h; exact h
    | cons y ys ih =>
      intro init k h
      apply ih
      show (if c y = true then init ||| 1 <<< f y else init).testBit k = true
      split <;> simp [h]
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · apply mono
      show (if c x = true then init ||| 1 <<< f x else init).testBit (f x) = true
      simp [hc, Nat.one_shiftLeft]
    · exact ih _ hx

theorem rootSummary'_bit (cs : List ℕ) (t : Tree) (ht : t ∈ below 4 63 cs)
    (hA : (classify t).1 ≠ 0) : (rootSummary' cs).2.testBit (classify t).2 = true := by
  have key : (rootSummary' cs).2 = (below 4 63 cs).foldl
      (fun s t => if (classify t).1 != 0 then s ||| 1 <<< (classify t).2 else s) 0 := by
    unfold rootSummary' below
    simp only [Id.run]
    rw [forIn_ite_yield]
    rfl
  rw [key]
  exact foldl_or_testBit _ (fun t => (classify t).1 != 0) (fun t => (classify t).2) 0 t ht
    (by simpa using hA)

theorem combine'_bit (L : List (ℕ × ℕ)) (x : ℕ × ℕ) (hx : x ∈ L) (k : ℕ)
    (hk : x.2.testBit k = true) : (combine' L).2.testBit k = true := by
  unfold combine'
  have mono : ∀ (L : List (ℕ × ℕ)) (init : ℕ × ℕ), init.2.testBit k = true →
      (L.foldl (fun (n, masks) (m, more) => (n+m, masks ||| more)) init).2.testBit k = true := by
    intro L
    induction L with
    | nil => intro init h; exact h
    | cons y ys ih =>
      intro init h
      apply ih
      obtain ⟨a, b⟩ := init
      obtain ⟨c, d⟩ := y
      simp_all
  generalize ((0, 0) : ℕ × ℕ) = init
  induction L generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · apply mono
      obtain ⟨a, b⟩ := init
      obtain ⟨c, d⟩ := x
      simp_all
    · exact ih hx _

/-! ## Masks on the six labels

Label `i < 3` is row mark `i` and label `3 + j` is column mark `j`; label `i` is bit `i`. -/

/-- The mask of a Boolean predicate on the six labels. -/
def maskOf (p : Fin 6 → Bool) : ℕ :=
  (p 0).toNat + 2 * (p 1).toNat + 4 * (p 2).toNat + 8 * (p 3).toNat + 16 * (p 4).toNat +
    32 * (p 5).toNat

theorem bits_spec : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat < 64 ∧
    ∀ i : Fin 6, (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat +
      32 * b5.toNat).testBit i = ![b0, b1, b2, b3, b4, b5] i := by decide

theorem maskOf_lt (p : Fin 6 → Bool) : maskOf p < 64 := (bits_spec _ _ _ _ _ _).1

theorem testBit_maskOf (p : Fin 6 → Bool) (i : Fin 6) : (maskOf p).testBit i = p i := by
  rw [maskOf, (bits_spec _ _ _ _ _ _).2]; fin_cases i <;> rfl

theorem mask_ext {x y : ℕ} (hx : x < 64) (hy : y < 64)
    (h : ∀ i : Fin 6, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · exact h ⟨i, hi⟩
  · have h64 : 64 ≤ 2 ^ i :=
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem ne_zero_of_bit {x : ℕ} {i : Fin 6} (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl; simp at h

theorem exists_bit {x : ℕ} (hx : x < 64) (h0 : x ≠ 0) : ∃ i : Fin 6, x.testBit i = true := by
  by_contra h
  exact h0 (mask_ext hx (by norm_num) fun i => by simpa using fun hi => h ⟨i, hi⟩)

/-- `x ⊆ y` on the six labels. -/
def Sub (x y : ℕ) : Prop := ∀ i : Fin 6, x.testBit i = true → y.testBit i = true

/-- `x ∩ y = ∅` on the six labels. -/
def Disj (x y : ℕ) : Prop := ∀ i : Fin 6, x.testBit i = true → y.testBit i = false

theorem Sub.trans {x y z : ℕ} (h1 : Sub x y) (h2 : Sub y z) : Sub x z :=
  fun i h => h2 i (h1 i h)

theorem eq_of_sub {x y : ℕ} (hx : x < 64) (hy : y < 64) (h1 : Sub x y) (h2 : Sub y x) :
    x = y :=
  mask_ext hx hy fun i => Bool.eq_iff_iff.mpr ⟨h1 i, h2 i⟩

theorem land_eq_zero_iff : ∀ x < 64, ∀ y < 64, (x &&& y = 0 ↔ Disj x y) := by
  unfold Disj; decide +kernel

theorem or_facts : ∀ x < 64, ∀ y < 64, x &&& y = 0 →
    x ||| y = x + y ∧ (x ||| y) ^^^ x = y ∧ x &&& (x ||| y) = x := by decide +kernel

theorem sub_query : ∀ x < 64, ∀ q < 64, ((x &&& q == q) = true ↔ Sub q x) := by
  unfold Sub; decide +kernel

theorem inside_bit : ∀ x < 64, ∀ i : Fin 6, (2 ^ (i : ℕ) &&& x == 0) = !x.testBit i := by
  decide +kernel

/-- Number of labels in a mask. -/
def card (s : ℕ) : ℕ := (Finset.univ.filter fun i : Fin 6 => s.testBit i = true).card

theorem single_iff : ∀ s < 64, (single' s = true ↔ card s = 1) := by
  unfold card; decide +kernel

theorem card_pos {s : ℕ} {i : Fin 6} (h : s.testBit i = true) : 1 ≤ card s :=
  Finset.card_pos.mpr ⟨i, by simp [h]⟩

theorem card_lt_of_sub {x s : ℕ} (h : Sub x s) {i : Fin 6} (hi : s.testBit i = true)
    (hx : x.testBit i = false) : card x < card s := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun k hk => by simp at hk ⊢; exact h k hk)]
  exact ⟨i, by simp [hi], by simp [hx]⟩

theorem card_cover2 {s x y : ℕ}
    (hcov : ∀ i : Fin 6, s.testBit i = true ↔ x.testBit i = true ∨ y.testBit i = true)
    (hd : Disj x y) : card s = card x + card y := by
  unfold card
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [hcov]
  · rw [Finset.disjoint_filter]; intro i _ hx; simp [hd i hx]

/-! ## Balls of the six marks -/

section Marks

variable {m : Fin 6 → ℤ}

/-- 3-adic valuation of the difference of two marks. -/
def pv (m : Fin 6 → ℤ) (i j : Fin 6) : ℕ := padicValInt 3 (m i - m j)

theorem pv_comm (m : Fin 6 → ℤ) (i j : Fin 6) : pv m i j = pv m j i := by
  unfold pv; rw [← val_neg, neg_sub]

theorem pv_ultra (hm : Function.Injective m) {i j : Fin 6} (hij : i ≠ j) (k : Fin 6) :
    min (pv m i k) (pv m k j) ≤ pv m i j := by
  have h := min_le_val_sub (A := m i - m k) (B := m j - m k) fun h => hij (hm (by linarith))
  rw [show m i - m k - (m j - m k) = m i - m j by ring] at h
  rw [pv_comm m k j]; exact h

theorem le_pv_iff (hm : Function.Injective m) {i j : Fin 6} (hij : i ≠ j) (n : ℕ) :
    n ≤ pv m i j ↔ (3 : ℤ) ^ n ∣ m i - m j := by
  have h := padicValInt_dvd_iff (p := 3) n (m i - m j)
  have hne : m i - m j ≠ 0 := sub_ne_zero.mpr fun h => hij (hm h)
  simp only [Nat.cast_ofNat] at h
  rw [h]; unfold pv; tauto

def inB (m : Fin 6 → ℤ) (a : Fin 6) (r : ℕ) (i : Fin 6) : Bool := decide (i = a ∨ r ≤ pv m a i)

/-- The ball of radius `r` around mark `a`, as a mask. -/
def ball (m : Fin 6 → ℤ) (a : Fin 6) (r : ℕ) : ℕ := maskOf (inB m a r)

theorem mem_ball {a : Fin 6} {r : ℕ} {i : Fin 6} :
    (ball m a r).testBit i = true ↔ i = a ∨ r ≤ pv m a i := by
  simp [ball, testBit_maskOf, inB]

theorem ball_lt (a : Fin 6) (r : ℕ) : ball m a r < 64 := maskOf_lt _

theorem ball_self (a : Fin 6) (r : ℕ) : (ball m a r).testBit a = true := mem_ball.mpr (Or.inl rfl)

/-- Two distinct points of a ball of radius `r` are `r`-close. -/
theorem diam (hm : Function.Injective m) {b x y : Fin 6} {r : ℕ}
    (hx : (ball m b r).testBit x = true) (hy : (ball m b r).testBit y = true) (hxy : x ≠ y) :
    r ≤ pv m x y := by
  rw [mem_ball] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hy
  · rcases hy with rfl | hy
    · rw [pv_comm]; exact hx
    · have := pv_ultra hm hxy b
      rw [pv_comm m x b] at this
      omega

/-- A smaller ball around a point of a ball lies inside it. -/
theorem ball_sub (hm : Function.Injective m) {b x : Fin 6} {r ρ : ℕ}
    (hx : (ball m b r).testBit x = true) (hρ : r ≤ ρ) : Sub (ball m x ρ) (ball m b r) := by
  intro k hk
  rw [mem_ball] at hx hk ⊢
  by_cases hkb : k = b
  · exact Or.inl hkb
  right
  rcases hx with rfl | hx
  · rcases hk with rfl | hk
    · exact absurd rfl hkb
    · omega
  · rcases hk with rfl | hk
    · exact hx
    · have := pv_ultra hm (Ne.symm hkb) x
      omega

/-- Least pairwise valuation of the marks in a mask: the depth of the ball. -/
noncomputable def depth (m : Fin 6 → ℤ) (x : ℕ) : ℕ :=
  sInf {n | ∃ u w : Fin 6, u ≠ w ∧ x.testBit u = true ∧ x.testBit w = true ∧ pv m u w = n}

theorem depth_ball (hm : Function.Injective m) {x w : Fin 6} (hxw : x ≠ w) {ρ : ℕ}
    (hρ : pv m x w = ρ) : depth m (ball m x ρ) = ρ := by
  have hw : (ball m x ρ).testBit w = true := mem_ball.mpr (Or.inr hρ.ge)
  apply le_antisymm
  · exact Nat.sInf_le ⟨x, w, hxw, ball_self x ρ, hw, hρ⟩
  · unfold depth
    apply le_csInf
    · exact ⟨ρ, x, w, hxw, ball_self x ρ, hw, hρ⟩
    · rintro n ⟨u, v, huv, hu, hv, rfl⟩
      exact diam hm hu hv huv

/-- A ball with at least two marks. -/
def IsNode (m : Fin 6 → ℤ) (x : ℕ) : Prop :=
  (∃ a r, x = ball m a r) ∧ ∃ u w : Fin 6, u ≠ w ∧ x.testBit u = true ∧ x.testBit w = true

/-- `t` lists exactly the balls with two or more marks inside `s`, every later node inside or
disjoint from every earlier one, with fewer nodes than `s` has marks. -/
def Good (m : Fin 6 → ℤ) (s : ℕ) (t : List ℕ) : Prop :=
  (∀ x, x ∈ t ↔ IsNode m x ∧ Sub x s) ∧ t.Pairwise (fun x y => Sub y x ∨ Disj x y) ∧
    t.length + 1 ≤ card s

end Marks

/-! ## Splits of a ball are enumerated by `children` -/

theorem mem_children_two {x y : ℕ} (hx0 : x ≠ 0) (hxy : x < y) (hy : y < 64)
    (hd : x &&& y = 0) : [x, y] ∈ children (x ||| y) := by
  have hs : x ||| y < 64 := Nat.or_lt_two_pow (n := 6) (by omega) (by omega)
  obtain ⟨hadd, hxor, hand⟩ := or_facts x (by omega) y hy hd
  rw [children_eq _ hs, List.mem_reverse, emit, List.mem_flatMap]
  refine ⟨x, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [if_pos (by simp [hand]), hxor, if_pos hxy]
  exact List.mem_append_left _ (List.mem_singleton_self _)

theorem mem_children_three {x y z : ℕ} (hx0 : x ≠ 0) (hxy : x < y) (hyz : y < z) (hz : z < 64)
    (dxy : x &&& y = 0) (dxz : x &&& z = 0) (dyz : y &&& z = 0) :
    [x, y, z] ∈ children (x ||| y ||| z) := by
  have hyz' : y ||| z < 64 := Nat.or_lt_two_pow (n := 6) (by omega) (by omega)
  have hs : x ||| (y ||| z) < 64 := Nat.or_lt_two_pow (n := 6) (by omega) (by omega)
  have dx : x &&& (y ||| z) = 0 := by rw [Nat.and_or_distrib_left, dxy, dxz]; rfl
  obtain ⟨hadd, hxor, hand⟩ := or_facts x (by omega) (y ||| z) hyz' dx
  obtain ⟨hadd', hxor', hand'⟩ := or_facts y (by omega) z hz dyz
  rw [Nat.or_assoc, children_eq _ hs, List.mem_reverse, emit, List.mem_flatMap]
  refine ⟨x, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [if_pos (by simp [hand]), hxor]
  refine List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨y, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩)
  rw [if_pos (by simp [hand', hxor', hyz]), hxor']

/-- Sorting a partition of `s` into two or three blocks gives an entry of `children s`. -/
theorem exists_children {s : ℕ} (hs : s < 64) (bs : List ℕ)
    (hlen : bs.length = 2 ∨ bs.length = 3) (hpos : ∀ x ∈ bs, x ≠ 0) (hlt : ∀ x ∈ bs, x < 64)
    (hdisj : bs.Pairwise fun x y => x &&& y = 0)
    (hcov : ∀ i : Fin 6, s.testBit i = true ↔ ∃ β ∈ bs, β.testBit i = true) :
    ∃ cs ∈ children s, cs.Perm bs := by
  have hperm : (bs.mergeSort fun x y => decide (x ≤ y)).Perm bs := List.mergeSort_perm bs _
  have hsort := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
    (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
    (fun a b => by simp; omega) bs
  generalize bs.mergeSort (fun x y => decide (x ≤ y)) = cs at hperm hsort
  have hmem : ∀ x, x ∈ cs ↔ x ∈ bs := fun x => hperm.mem_iff
  have hdisj' : cs.Pairwise fun x y => x &&& y = 0 :=
    (hperm.pairwise_iff fun h => by rwa [Nat.land_comm]).mpr hdisj
  have hstrict : cs.Pairwise (· < ·) := by
    refine (hsort.and hdisj').imp_of_mem ?_
    rintro x y hx - ⟨hle, hd⟩
    rcases Nat.lt_or_eq_of_le (of_decide_eq_true hle) with h | rfl
    · exact h
    · rw [Nat.and_self] at hd; exact absurd hd (hpos x ((hmem x).1 hx))
  refine ⟨cs, ?_, hperm⟩
  have hlen' : cs.length = 2 ∨ cs.length = 3 := by rw [hperm.length_eq]; exact hlen
  have hlt' : ∀ x ∈ cs, x < 64 := fun x hx => hlt x ((hmem x).1 hx)
  have hcov' : ∀ i : Fin 6, s.testBit i = true ↔ ∃ β ∈ cs, β.testBit i = true := fun i => by
    rw [hcov]; simp only [hmem]
  rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, cs⟩⟩⟩⟩
  · simp at hlen'
  · simp at hlen'
  · have hs' : s = x ||| y := mask_ext hs
      (Nat.or_lt_two_pow (n := 6) (hlt' x (by simp)) (hlt' y (by simp)))
      fun i => by rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; rw [hcov']; simp
    simp at hstrict hdisj'
    rw [hs']
    exact mem_children_two (hpos x ((hmem x).1 (by simp))) hstrict (hlt' y (by simp)) hdisj'
  · have hs' : s = x ||| y ||| z := mask_ext hs
      (Nat.or_lt_two_pow (n := 6) (Nat.or_lt_two_pow (n := 6) (hlt' x (by simp))
        (hlt' y (by simp))) (hlt' z (by simp)))
      fun i => by
        rw [Nat.testBit_or, Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; rw [hcov']
        simp [or_assoc]
    simp at hstrict hdisj'
    rw [hs']
    exact mem_children_three (hpos x ((hmem x).1 (by simp))) hstrict.1.1 hstrict.2
      (hlt' z (by simp)) hdisj'.1.1 hdisj'.1.2 hdisj'.2
  · simp at hlen'
/-! ## The ball hierarchy of six distinct marks is a tree of `trees` -/

theorem two_le_length {α : Type} {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hy; exact absurd (hx.trans hy.symm) hxy
  · simp

theorem card_cover3 {s x y z : ℕ}
    (hcov : ∀ i : Fin 6, s.testBit i = true ↔
      x.testBit i = true ∨ y.testBit i = true ∨ z.testBit i = true)
    (dxy : Disj x y) (dxz : Disj x z) (dyz : Disj y z) : card s = card x + card y + card z := by
  rw [card_cover2 (s := s) (x := x) (y := y ||| z) (fun i => by rw [hcov, Nat.testBit_or]; simp)
    (fun i hi => by simp [Nat.testBit_or, dxy i hi, dxz i hi]),
    card_cover2 (s := y ||| z) (x := y) (y := z) (fun i => by rw [Nat.testBit_or]; simp) dyz]
  ring

section Split

variable {m : Fin 6 → ℤ}

/-- A ball of exact depth `d` splits into its residue classes modulo `3^(d+1)`: two or three
smaller balls, listed by `children`, and every smaller ball inside lies in one of them. -/
theorem split (hm : Function.Injective m) (a : Fin 6) (d : ℕ) {u0 w0 : Fin 6}
    (huw0 : u0 ≠ w0) (hu0 : (ball m a d).testBit u0 = true)
    (hw0 : (ball m a d).testBit w0 = true) (hd : pv m u0 w0 = d) :
    ∃ cs ∈ children (ball m a d), (cs.length = 2 ∨ cs.length = 3) ∧
      (∀ β ∈ cs, (∃ k ρ, β = ball m k ρ) ∧ Sub β (ball m a d) ∧
        card β < card (ball m a d)) ∧
      cs.Pairwise Disj ∧
      (∀ i : Fin 6, (ball m a d).testBit i = true ↔ ∃ β ∈ cs, β.testBit i = true) ∧
      (∀ x, IsNode m x → Sub x (ball m a d) → x ≠ ball m a d → ∃ β ∈ cs, Sub x β) := by
  set s := ball m a d with hs_def
  have hdvd : ∀ k : Fin 6, s.testBit k = true → (3 : ℤ) ^ d ∣ m k - m a := by
    intro k hk
    by_cases hka : k = a
    · rw [hka, sub_self]; exact dvd_zero _
    · have := (mem_ball.mp hk).resolve_left hka
      rw [pv_comm] at this
      exact (le_pv_iff hm hka d).mp this
  set q : Fin 6 → ℤ := fun k => (m k - m a) / 3 ^ d with hq_def
  have hq : ∀ k : Fin 6, s.testBit k = true → m k - m a = 3 ^ d * q k :=
    fun k hk => (Int.mul_ediv_cancel' (hdvd k hk)).symm
  have h3d : (3 : ℤ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  -- equal leading digits exactly when two marks are `3^(d+1)`-close
  have hdig : ∀ k1 k2 : Fin 6, s.testBit k1 = true → s.testBit k2 = true → k1 ≠ k2 →
      (q k1 % 3 = q k2 % 3 ↔ d + 1 ≤ pv m k1 k2) := by
    intro k1 k2 h1 h2 h12
    rw [le_pv_iff hm h12, show m k1 - m k2 = 3 ^ d * (q k1 - q k2) by
      rw [mul_sub, ← hq k1 h1, ← hq k2 h2]; ring, pow_succ, mul_dvd_mul_iff_left h3d]
    exact Int.modEq_iff_dvd.trans dvd_sub_comm
  have hrange : ∀ k : Fin 6, q k % 3 = 0 ∨ q k % 3 = 1 ∨ q k % 3 = 2 := fun k => by omega
  -- the three digit blocks
  set A : ℤ → ℕ := fun j => maskOf fun k => inB m a d k && decide (q k % 3 = j) with hA_def
  have memA : ∀ (j : ℤ) (k : Fin 6), (A j).testBit k = true ↔ s.testBit k = true ∧ q k % 3 = j := by
    intro j k; simp [hA_def, hs_def, ball, testBit_maskOf]
  have A_sub : ∀ j : ℤ, Sub (A j) s := fun j k hk => ((memA j k).mp hk).1
  have A_lt : ∀ j : ℤ, A j < 64 := fun j => maskOf_lt _
  have A_ball : ∀ (j : ℤ) (k : Fin 6), (A j).testBit k = true → A j = ball m k (d + 1) := by
    intro j k hk
    obtain ⟨hks, hkj⟩ := (memA j k).mp hk
    apply eq_of_sub (A_lt j) (ball_lt k (d + 1))
    · intro k' hk'
      obtain ⟨hk's, hk'j⟩ := (memA j k').mp hk'
      rw [mem_ball]
      by_cases h : k' = k
      · exact Or.inl h
      · exact Or.inr ((hdig k k' hks hk's (Ne.symm h)).mp (hkj.trans hk'j.symm))
    · intro k' hk'
      have hk's : s.testBit k' = true := ball_sub hm hks (Nat.le_succ d) k' hk'
      rw [memA]
      refine ⟨hk's, ?_⟩
      by_cases h : k' = k
      · rw [h]; exact hkj
      · have h' := (mem_ball.mp hk').resolve_left h
        exact ((hdig k k' hks hk's (Ne.symm h)).mpr h').symm.trans hkj
  have A_disj : ∀ j j' : ℤ, j ≠ j' → Disj (A j) (A j') := by
    intro j j' hjj' k hk
    exact Bool.eq_false_iff.mpr fun h =>
      hjj' (((memA j k).mp hk).2.symm.trans ((memA j' k).mp h).2)
  have hj : q u0 % 3 ≠ q w0 % 3 := fun h => by
    have := (hdig u0 w0 hu0 hw0 huw0).mp h; omega
  have A_card : ∀ j : ℤ, card (A j) < card s := by
    intro j
    by_cases hj0 : q u0 % 3 = j
    · exact card_lt_of_sub (A_sub j) hw0 (Bool.eq_false_iff.mpr fun h =>
        hj (hj0.trans ((memA j w0).mp h).2.symm))
    · exact card_lt_of_sub (A_sub j) hu0 (Bool.eq_false_iff.mpr fun h =>
        hj0 ((memA j u0).mp h).2)
  -- the nonempty blocks
  set bs := [A 0, A 1, A 2].filter (fun x => x != 0) with hbs
  have mem_bs : ∀ x, x ∈ bs ↔ (x = A 0 ∨ x = A 1 ∨ x = A 2) ∧ x ≠ 0 := by
    intro x; simp [hbs, List.mem_filter]
  have A_mem : ∀ k : Fin 6, s.testBit k = true → A (q k % 3) ∈ bs := by
    intro k hk
    rw [mem_bs]
    exact ⟨by rcases hrange k with h | h | h <;> simp [h],
      ne_zero_of_bit ((memA _ k).mpr ⟨hk, rfl⟩)⟩
  have bs_lt : ∀ x ∈ bs, x < 64 := by
    intro x hx
    obtain ⟨h | h | h, -⟩ := (mem_bs x).mp hx <;> rw [h] <;> exact A_lt _
  have hcov : ∀ i : Fin 6, s.testBit i = true ↔ ∃ β ∈ bs, β.testBit i = true := by
    intro i
    constructor
    · intro hi; exact ⟨_, A_mem i hi, (memA _ i).mpr ⟨hi, rfl⟩⟩
    · rintro ⟨β, hβ, hi⟩
      obtain ⟨h | h | h, -⟩ := (mem_bs β).mp hβ <;> rw [h] at hi <;> exact A_sub _ i hi
  have hpw : bs.Pairwise fun x y => x &&& y = 0 := by
    apply List.Pairwise.filter
    have d01 := (land_eq_zero_iff _ (A_lt 0) _ (A_lt 1)).mpr (A_disj 0 1 (by norm_num))
    have d02 := (land_eq_zero_iff _ (A_lt 0) _ (A_lt 2)).mpr (A_disj 0 2 (by norm_num))
    have d12 := (land_eq_zero_iff _ (A_lt 1) _ (A_lt 2)).mpr (A_disj 1 2 (by norm_num))
    simp [d01, d02, d12]
  have hlen : bs.length = 2 ∨ bs.length = 3 := by
    have h3 : bs.length ≤ 3 := (List.length_filter_le _ _).trans (by simp)
    have hne : A (q u0 % 3) ≠ A (q w0 % 3) := fun h => by
      have := (memA _ u0).mpr ⟨hu0, rfl⟩
      rw [h] at this
      exact hj ((memA _ u0).mp this).2
    have := two_le_length (A_mem u0 hu0) (A_mem w0 hw0) hne
    omega
  obtain ⟨cs, hcs, hperm⟩ := exists_children (ball_lt a d) bs hlen
    (fun x hx => ((mem_bs x).mp hx).2) bs_lt hpw hcov
  have hmem : ∀ x, x ∈ cs ↔ x ∈ bs := fun x => hperm.mem_iff
  refine ⟨cs, hcs, by rw [hperm.length_eq]; exact hlen, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨hβA, hβ0⟩ := (mem_bs β).mp ((hmem β).mp hβ)
    obtain ⟨k, hk⟩ := exists_bit (bs_lt β ((hmem β).mp hβ)) hβ0
    rcases hβA with rfl | rfl | rfl <;>
      exact ⟨⟨k, d + 1, A_ball _ k hk⟩, A_sub _, A_card _⟩
  · have h : cs.Pairwise fun x y => x &&& y = 0 :=
      (hperm.pairwise_iff fun h => by rwa [Nat.land_comm]).mpr hpw
    exact h.imp_of_mem fun hx hy hxy =>
      (land_eq_zero_iff _ (bs_lt _ ((hmem _).mp hx)) _ (bs_lt _ ((hmem _).mp hy))).mp hxy
  · intro i; rw [hcov]; simp only [hmem]
  · rintro x ⟨⟨b, ρ, rfl⟩, u, w, huw, hu, hw⟩ hsub hne
    -- all marks of a smaller ball share one digit
    have same : ∀ k : Fin 6, (ball m b ρ).testBit k = true → q k % 3 = q u % 3 := by
      intro k hk
      by_contra hdiff
      have hku : k ≠ u := by rintro rfl; exact hdiff rfl
      have h1 : ¬ d + 1 ≤ pv m u k := fun h =>
        hdiff ((hdig u k (hsub u hu) (hsub k hk) (Ne.symm hku)).mpr h).symm
      have h2 : ρ ≤ pv m u k := diam hm hu hk (Ne.symm hku)
      apply hne
      apply eq_of_sub (ball_lt b ρ) (ball_lt a d) hsub
      intro k' hk'
      rw [mem_ball]
      by_cases hkb : k' = b
      · exact Or.inl hkb
      · right
        have := diam hm (hsub b (ball_self b ρ)) hk' (Ne.symm hkb)
        omega
    exact ⟨A (q u % 3), (hmem _).mpr (A_mem u (hsub u hu)),
      fun k hk => (memA _ k).mpr ⟨hsub k hk, same k hk⟩⟩

theorem good_nil {s : ℕ} (hs : s < 64) (h1 : single' s = true) : Good m s [] := by
  have hc := (single_iff s hs).mp h1
  refine ⟨fun x => ⟨fun h => by simp at h, ?_⟩, List.Pairwise.nil, by simp [hc]⟩
  rintro ⟨⟨-, u, w, huw, hu, hw⟩, hsub⟩
  have : 1 < card s :=
    Finset.one_lt_card.mpr ⟨u, by simp [hsub u hu], w, by simp [hsub w hw], huw⟩
  omega

/-- **Tree existence.** Every ball of six distinct integer marks has its hierarchy of
sub-balls listed by `trees`. -/
theorem exists_tree (hm : Function.Injective m) :
    ∀ (n : ℕ) (a : Fin 6) (r : ℕ), card (ball m a r) ≤ n + 1 →
      ∃ t ∈ trees n (ball m a r), Good m (ball m a r) t := by
  intro n
  induction n with
  | zero =>
    intro a r hc
    have hs : single' (ball m a r) = true :=
      (single_iff _ (ball_lt a r)).mpr (le_antisymm hc (card_pos (ball_self a r)))
    exact ⟨[], by rw [trees_zero, if_pos hs]; simp, good_nil (ball_lt a r) hs⟩
  | succ n ih =>
    intro a r hc
    by_cases hs : single' (ball m a r) = true
    · exact ⟨[], by rw [trees_succ, if_pos hs]; simp, good_nil (ball_lt a r) hs⟩
    have hcard : 1 < card (ball m a r) := by
      have := card_pos (ball_self (m := m) a r)
      have : card (ball m a r) ≠ 1 := fun h => hs ((single_iff _ (ball_lt a r)).mpr h)
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    -- the least pairwise valuation `d` of the ball
    obtain ⟨d, ⟨u0, w0, huw0, hu0, hw0, hd⟩, hdle⟩ : ∃ d, (∃ u w : Fin 6, u ≠ w ∧
        (ball m a r).testBit u = true ∧ (ball m a r).testBit w = true ∧ pv m u w = d) ∧
        ∀ u w : Fin 6, u ≠ w → (ball m a r).testBit u = true → (ball m a r).testBit w = true →
          d ≤ pv m u w :=
      ⟨sInf {n | ∃ u w : Fin 6, u ≠ w ∧ (ball m a r).testBit u = true ∧
          (ball m a r).testBit w = true ∧ pv m u w = n},
        Nat.sInf_mem (s := {n | ∃ u w : Fin 6, u ≠ w ∧ (ball m a r).testBit u = true ∧
          (ball m a r).testBit w = true ∧ pv m u w = n}) ⟨_, u, w, huw, hu, hw, rfl⟩,
        fun u w huw hu hw => Nat.sInf_le ⟨u, w, huw, hu, hw, rfl⟩⟩
    have hrd : r ≤ d := hd ▸ diam hm hu0 hw0 huw0
    have hball : ball m a r = ball m a d := by
      apply eq_of_sub (ball_lt a r) (ball_lt a d)
      · intro k hk
        rw [mem_ball] at hk ⊢
        by_cases hka : k = a
        · exact Or.inl hka
        · exact Or.inr (hdle a k (Ne.symm hka) (ball_self a r) (mem_ball.mpr hk))
      · exact ball_sub hm (ball_self a r) hrd
    rw [hball] at hc hs hu0 hw0 ⊢
    obtain ⟨cs, hcs, hlen, hblk, hpw, hcov, hnode⟩ := split hm a d huw0 hu0 hw0 hd
    have hT : ∀ β ∈ cs, ∃ tβ ∈ trees n β, Good m β tβ := by
      intro β hβ
      obtain ⟨⟨k, ρ, rfl⟩, -, hlt⟩ := hblk β hβ
      exact ih k ρ (by omega)
    choose! T hT using hT
    have hnode_s : IsNode m (ball m a d) := ⟨⟨a, d, rfl⟩, u0, w0, huw0, hu0, hw0⟩
    have hmemt : ∀ x, x ∈ ball m a d :: cs.flatMap T ↔ IsNode m x ∧ Sub x (ball m a d) := by
      intro x
      simp only [List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨β, hβ, hx⟩)
        · exact ⟨hnode_s, fun _ h => h⟩
        · obtain ⟨hn, hsub⟩ := ((hT β hβ).2.1 x).mp hx
          exact ⟨hn, hsub.trans (hblk β hβ).2.1⟩
      · rintro ⟨hn, hsub⟩
        by_cases hxs : x = ball m a d
        · exact Or.inl hxs
        · obtain ⟨β, hβ, hxβ⟩ := hnode x hn hsub hxs
          exact Or.inr ⟨β, hβ, ((hT β hβ).2.1 x).mpr ⟨hn, hxβ⟩⟩
    have hpwt : (ball m a d :: cs.flatMap T).Pairwise (fun x y => Sub y x ∨ Disj x y) := by
      rw [List.pairwise_cons, List.pairwise_flatMap]
      refine ⟨fun y hy => Or.inl ?_, ⟨fun β hβ => (hT β hβ).2.2.1, ?_⟩⟩
      · obtain ⟨β, hβ, hyβ⟩ := List.mem_flatMap.mp hy
        exact (((hT β hβ).2.1 y).mp hyβ).2.trans (hblk β hβ).2.1
      · refine hpw.imp_of_mem fun {β γ} hβ hγ hβγ x hx y hy => Or.inr fun i hi => ?_
        have hxβ := (((hT β hβ).2.1 x).mp hx).2
        have hyγ := (((hT γ hγ).2.1 y).mp hy).2
        exact Bool.eq_false_iff.mpr fun h => by
          have := hβγ i (hxβ i hi); rw [hyγ i h] at this; simp at this
    have hmem_trees : ∀ t, t ∈ below n (ball m a d) cs →
        t ∈ trees (n + 1) (ball m a d) := fun t ht => by
      rw [trees_succ, if_neg hs]; exact List.mem_flatMap.mpr ⟨cs, hcs, ht⟩
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, cs⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · have hx := hT x (by simp)
      have hy := hT y (by simp)
      have hcard := card_cover2 (s := ball m a d) (x := x) (y := y)
        (fun i => by rw [hcov]; simp) (by simpa using hpw)
      refine ⟨_, hmem_trees _ ?_, hmemt, hpwt, ?_⟩
      · simp only [below, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap,
          List.mem_map]
        exact ⟨T x, hx.1, T y, hy.1, rfl⟩
      · have := hx.2.2.2; have := hy.2.2.2
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
          List.length_append]
        omega
    · have hx := hT x (by simp)
      have hy := hT y (by simp)
      have hz := hT z (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw
      have hcard := card_cover3 (s := ball m a d) (x := x) (y := y) (z := z)
        (fun i => by rw [hcov]; simp) hpw.1.1 hpw.1.2 hpw.2.1
      refine ⟨_, hmem_trees _ ?_, hmemt, hpwt, ?_⟩
      · simp only [below, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap,
          List.mem_map]
        exact ⟨T x, hx.1, T y, hy.1, T z, hz.1, by simp⟩
      · have := hx.2.2.2; have := hy.2.2.2; have := hz.2.2.2
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
          List.length_append]
        omega
    · simp at hlen

end Split

/-! ## Reading the tree through `classify` -/

theorem foldl_last {α : Type} (P : α → Bool) (init : α) (l : List α) (h : ∃ y ∈ l, P y = true) :
    ∃ l1 r l2, l = l1 ++ r :: l2 ∧ P r = true ∧ (∀ y ∈ l2, P y = false) ∧
      l.foldl (fun acc n => if P n then n else acc) init = r := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hx : P x = true
    · exact ⟨l, x, [], by simp, hx, by simp, by simp [hx]⟩
    · obtain ⟨y, hy, hPy⟩ := h
      have hyl : y ∈ l := by
        rcases List.mem_append.mp hy with h | h
        · exact h
        · simp at h; subst h; exact absurd hPy hx
      obtain ⟨l1, r, l2, rfl, hr, hl2, hf⟩ := ih ⟨y, hyl, hPy⟩
      refine ⟨l1, r, l2 ++ [x], by simp, hr, ?_, by simp [hx, hf]⟩
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact hl2 z h
      · simp at h; subst h; simpa using hx

section Lookup

variable {m : Fin 6 → ℤ}

theorem node_lt {x : ℕ} (h : IsNode m x) : x < 64 := by
  obtain ⟨⟨a, r, rfl⟩, -⟩ := h; exact ball_lt a r

theorem good_length {t : List ℕ} (ht : Good m 63 t) : t.length ≤ 5 := by
  have := ht.2.2; have h63 : card 63 = 6 := by decide
  omega

/-- The lookup of `classify` returns the least ball containing the query. -/
theorem lookup {t : List ℕ} (ht : Good m 63 t) {q : ℕ} (hq : q < 64) {B : ℕ}
    (hB : IsNode m B) (hqB : Sub q B) (hmin : ∀ N, IsNode m N → Sub q N → Sub B N)
    {i : Fin 6} (hqi : q.testBit i = true) :
    (ballQ (t.zip parityColumns') q).1 = B ∧
      ballQ (t.zip parityColumns') q ∈ t.zip parityColumns' := by
  have hfst : (t.zip parityColumns').map Prod.fst = t :=
    List.map_fst_zip (by have := good_length ht; simp [parityColumns']; omega)
  have hmemt : ∀ y ∈ t.zip parityColumns', IsNode m y.1 := fun y hy =>
    ((ht.1 y.1).mp (hfst ▸ List.mem_map_of_mem hy)).1
  have hPiff : ∀ y ∈ t.zip parityColumns', (y.1 &&& q == q) = true ↔ Sub q y.1 :=
    fun y hy => sub_query _ (node_lt (hmemt y hy)) q hq
  have hBt : B ∈ t := (ht.1 B).mpr ⟨hB, fun k _ => by fin_cases k <;> rfl⟩
  obtain ⟨yB, hyB, hyB1⟩ : ∃ y ∈ t.zip parityColumns', y.1 = B := by
    rw [← hfst] at hBt; simpa using hBt
  obtain ⟨l1, r, l2, hl, hr, hl2, hf⟩ := foldl_last (fun n : ℕ × ℕ => n.1 &&& q == q) (0, 0)
    (t.zip parityColumns') ⟨yB, hyB, (hPiff yB hyB).mpr (hyB1 ▸ hqB)⟩
  have hrmem : r ∈ t.zip parityColumns' := by rw [hl]; simp
  refine ⟨?_, by unfold ballQ; rw [hf]; exact hrmem⟩
  unfold ballQ; rw [hf]
  have hrq : Sub q r.1 := (hPiff r hrmem).mp hr
  have hBr : Sub B r.1 := hmin r.1 (hmemt r hrmem) hrq
  have hrB : Sub r.1 B := by
    have hyB' : yB ∈ l1 ∨ yB = r := by
      rw [hl] at hyB
      rcases List.mem_append.mp hyB with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr h
        · have := hl2 yB h
          have h' := (hPiff yB (by rw [hl]; simp [h])).mpr (hyB1 ▸ hqB)
          exact Bool.noConfusion (h'.symm.trans this)
    rcases hyB' with h | rfl
    · have hpw := ht.2.1
      rw [← hfst, hl, List.map_append, List.map_cons, List.pairwise_append] at hpw
      rcases hpw.2.2 yB.1 (List.mem_map_of_mem h) r.1 (by simp) with hs | hd
      · exact hyB1 ▸ hs
      · have := hd i (hyB1 ▸ hqB i hqi); rw [hrq i hqi] at this; simp at this
    · rw [hyB1]; exact fun _ h => h
  exact eq_of_sub (node_lt (hmemt r hrmem)) (node_lt hB) hrB hBr

/-- The least ball containing a query `q`, centred at a mark `x` of `q`. -/
theorem smallest (hm : Function.Injective m) {q : ℕ} {x : Fin 6} {ρ : ℕ}
    (hqx : q.testBit x = true) (hρ : ∀ y : Fin 6, q.testBit y = true → y ≠ x → ρ ≤ pv m x y)
    {w : Fin 6} (hwx : w ≠ x) (hqw : q.testBit w = true) (hw : pv m x w = ρ) :
    IsNode m (ball m x ρ) ∧ Sub q (ball m x ρ) ∧
      (∀ N, IsNode m N → Sub q N → Sub (ball m x ρ) N) ∧ depth m (ball m x ρ) = ρ := by
  refine ⟨⟨⟨x, ρ, rfl⟩, x, w, hwx.symm, ball_self x ρ, mem_ball.mpr (Or.inr hw.ge)⟩, ?_, ?_,
    depth_ball hm hwx.symm hw⟩
  · intro y hy
    rw [mem_ball]
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr (hρ y hy hyx)
  · rintro N ⟨⟨b, r, rfl⟩, -⟩ hqN
    exact ball_sub hm (hqN x hqx) (hw ▸ diam hm (hqN x hqx) (hqN w hqw) hwx.symm)

end Lookup

/-- Little-endian bits of a list of Booleans. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

theorem testBit_bitsToNat : ∀ (bs : List Bool) (k : ℕ), (bitsToNat bs).testBit k = bs.getD k false
  | [], k => by simp [bitsToNat]
  | b :: bs, 0 => by cases b <;> simp [bitsToNat, Nat.testBit_zero]
  | b :: bs, k + 1 => by
    rw [Nat.testBit_succ, bitsToNat, show (b.toNat + 2 * bitsToNat bs) / 2 = bitsToNat bs by
      cases b <;> simp; omega, testBit_bitsToNat bs k]
    simp

theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have := bitsToNat_lt bs
    cases b <;> simp [bitsToNat, pow_succ] <;> omega

theorem columns_spec : ∀ k < 5, ∀ a < 32, (parityColumns'.getD k 0).testBit a = a.testBit k := by
  decide +kernel

theorem full_bits : ∀ a < 32, (4294967295 : ℕ).testBit a = true := by decide +kernel

/-- Every column zipped with node `x` reads the parity bit of `x` at the assignment `α`. -/
theorem zip_parity {t : List ℕ} (hlen : t.length ≤ 5) (par : ℕ → Bool) {x c : ℕ}
    (h : (x, c) ∈ t.zip parityColumns') : c.testBit (bitsToNat (t.map par)) = par x := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at hkx
  simp only [Prod.mk.injEq] at hkx
  obtain ⟨rfl, rfl⟩ := hkx
  have hk' : k < t.length := by simp at hk; omega
  have hα : bitsToNat (t.map par) < 32 :=
    lt_of_lt_of_le (bitsToNat_lt _) (by
      simp only [List.length_map]
      calc 2 ^ t.length ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hlen
        _ = 32 := by norm_num)
  have hcol := columns_spec k (by omega) _ hα
  rw [List.getD_eq_getElem _ _ (by simp at hk; omega)] at hcol
  rw [hcol, testBit_bitsToNat, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem dxor (x y : ℕ) :
    (decide (x % 2 = 1) ^^ decide (y % 2 = 1)) = decide ((x + y) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy, Nat.add_mod]

/-- One rectangle of `classify` keeps the assignment `α` exactly when the six depth
parities satisfy the rectangle's parity equation, and appends the bit `e mod 2`. -/
def RectOK (nodes : List (ℕ × ℕ)) (α a b c d o : ℕ) : Prop :=
  ∀ st : ℕ × ℕ, (step nodes st a b c d).1.testBit α = st.1.testBit α ∧
    (step nodes st a b c d).2 = 2 * st.2 + o

theorem step_spec (nodes : List (ℕ × ℕ)) (a b c d α : ℕ) (hα : α < 32) (D e : ℕ)
    (he : (rectData nodes a b c d).1 = e)
    (hh : (rectData nodes a b c d).2.testBit α = decide (D % 2 = 1))
    (hpar : D % 2 = (2 + e % 2 + e) / 2 % 2) :
    RectOK nodes α a b c d (e % 2) := by
  intro st
  refine ⟨?_, by simp [step, he]⟩
  simp only [step, he]
  rw [Nat.testBit_and]
  split
  · rename_i hT
    rw [hh]; simp at hT; simp [hpar, hT]
  · rename_i hT
    rw [Nat.testBit_xor, hh, full_bits α hα]
    simp at hT
    have : D % 2 ≠ 1 := by rw [hpar]; omega
    simp [this]

theorem classify_spec (t : List ℕ) (α : ℕ) (hα : α < 32)
    (o00 o01 o02 o10 o11 o12 o20 o21 o22 : ℕ)
    (h00 : RectOK (t.zip parityColumns') α 1 2 8 16 o00)
    (h01 : RectOK (t.zip parityColumns') α 1 2 8 32 o01)
    (h02 : RectOK (t.zip parityColumns') α 1 2 16 32 o02)
    (h10 : RectOK (t.zip parityColumns') α 1 4 8 16 o10)
    (h11 : RectOK (t.zip parityColumns') α 1 4 8 32 o11)
    (h12 : RectOK (t.zip parityColumns') α 1 4 16 32 o12)
    (h20 : RectOK (t.zip parityColumns') α 2 4 8 16 o20)
    (h21 : RectOK (t.zip parityColumns') α 2 4 8 32 o21)
    (h22 : RectOK (t.zip parityColumns') α 2 4 16 32 o22) :
    (classify t).1.testBit α = true ∧
      (classify t).2 = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * o00 + o01) + o02) + o10) + o11) +
        o12) + o20) + o21) + o22 := by
  rw [classify_eq]
  simp only [classifyClean, (h00 _).1, (h01 _).1, (h02 _).1, (h10 _).1, (h11 _).1, (h12 _).1,
    (h20 _).1, (h21 _).1, (h22 _).1, (h00 _).2, (h01 _).2, (h02 _).2, (h10 _).2, (h11 _).2,
    (h12 _).2, (h20 _).2, (h21 _).2, (h22 _).2, full_bits α hα]
  simp

theorem alpha_lt {m : Fin 6 → ℤ} {t : List ℕ} (ht : Good m 63 t) :
    bitsToNat (t.map fun x => decide (depth m x % 2 = 1)) < 32 :=
  lt_of_lt_of_le (bitsToNat_lt _) (by
    simp only [List.length_map]
    calc 2 ^ t.length ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (good_length ht)
      _ = 32 := by norm_num)

/-! ## One rectangle: the arithmetic parity equation is the tree parity equation -/

section Rectangle

variable {m : Fin 6 → ℤ}

theorem bit_pow (i u : Fin 6) : (2 ^ (i : ℕ)).testBit u = decide (u = i) := by
  rw [Nat.testBit_two_pow]; simp [Fin.val_inj, eq_comm]

theorem pow_lt (i : Fin 6) : 2 ^ (i : ℕ) < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) i.isLt

/-- The parity read off by `classify` for a query whose least ball is centred at `x`. -/
theorem lookup_par (hm : Function.Injective m) {t : List ℕ} (ht : Good m 63 t) {q : ℕ}
    (hq : q < 64) {x : Fin 6} {ρ : ℕ} (hqx : q.testBit x = true)
    (hρ : ∀ y : Fin 6, q.testBit y = true → y ≠ x → ρ ≤ pv m x y)
    {w : Fin 6} (hwx : w ≠ x) (hqw : q.testBit w = true) (hw : pv m x w = ρ) :
    (ballQ (t.zip parityColumns') q).1 = ball m x ρ ∧
      (ballQ (t.zip parityColumns') q).2.testBit
        (bitsToNat (t.map fun x => decide (depth m x % 2 = 1))) = decide (ρ % 2 = 1) := by
  obtain ⟨hB, hqB, hmin, hdep⟩ := smallest hm hqx hρ hwx hqw hw
  obtain ⟨h1, h2⟩ := lookup ht hq hB hqB hmin hqx
  refine ⟨h1, ?_⟩
  have := zip_parity (good_length ht) (fun x => decide (depth m x % 2 = 1))
    (x := (ballQ (t.zip parityColumns') q).1) (c := (ballQ (t.zip parityColumns') q).2) h2
  rw [this, h1, hdep]

theorem lookup_pair (hm : Function.Injective m) {t : List ℕ} (ht : Good m 63 t) {x y : Fin 6}
    (hxy : x ≠ y) :
    (ballQ (t.zip parityColumns') (2 ^ (x : ℕ) ||| 2 ^ (y : ℕ))).1 = ball m x (pv m x y) ∧
      (ballQ (t.zip parityColumns') (2 ^ (x : ℕ) ||| 2 ^ (y : ℕ))).2.testBit
        (bitsToNat (t.map fun x => decide (depth m x % 2 = 1))) =
        decide (pv m x y % 2 = 1) := by
  have hq : ∀ u : Fin 6, (2 ^ (x : ℕ) ||| 2 ^ (y : ℕ)).testBit u = decide (u = x ∨ u = y) := by
    intro u; rw [Nat.testBit_or, bit_pow, bit_pow]; simp
  refine lookup_par hm ht (Nat.or_lt_two_pow (pow_lt x) (pow_lt y)) (by simp [hq])
    (fun u hu hux => ?_) (Ne.symm hxy) (by simp [hq]) rfl
  simp [hq, hux] at hu; rw [hu]

theorem lookup_triple (hm : Function.Injective m) {t : List ℕ} (ht : Good m 63 t)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) {q : ℕ} (hq64 : q < 64)
    (hq : ∀ u : Fin 6, q.testBit u = decide (u = x ∨ u = y ∨ u = z)) :
    (ballQ (t.zip parityColumns') q).1 = ball m x (min (pv m x y) (pv m x z)) ∧
      (ballQ (t.zip parityColumns') q).2.testBit
        (bitsToNat (t.map fun x => decide (depth m x % 2 = 1))) =
        decide (min (pv m x y) (pv m x z) % 2 = 1) := by
  have hρ : ∀ u : Fin 6, q.testBit u = true → u ≠ x → min (pv m x y) (pv m x z) ≤ pv m x u := by
    intro u hu hux
    simp [hq, hux] at hu
    rcases hu with rfl | rfl <;> omega
  rcases le_total (pv m x y) (pv m x z) with h | h
  · exact lookup_par hm ht hq64 (by simp [hq]) hρ (Ne.symm hxy) (by simp [hq])
      (min_eq_left h).symm
  · exact lookup_par hm ht hq64 (by simp [hq]) hρ (Ne.symm hxz) (by simp [hq])
      (min_eq_right h).symm

/-- A mark lies outside the least ball of two others exactly when its difference jumps. -/
theorem outside_iff (hm : Function.Injective m) {x y z : Fin 6} (hxz : x ≠ z) :
    min (pv m x y) (pv m x z) < pv m y z ↔ pv m y x < pv m y z := by
  have := pv_ultra hm hxz y
  rw [pv_comm m x y] at this ⊢
  constructor
  · intro h; by_contra h'; omega
  · intro h; omega

theorem inside_excess (hm : Function.Injective m) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) :
    (2 ^ (x : ℕ) &&& ball m y (pv m y z) == 0).toNat =
      if min (pv m x y) (pv m x z) < pv m y z then 1 else 0 := by
  rw [inside_bit _ (ball_lt y _) x]
  by_cases h : pv m y x < pv m y z
  · have h' := (outside_iff hm hxz (y := y)).mpr h
    have : (ball m y (pv m y z)).testBit x = false :=
      Bool.eq_false_iff.mpr fun h'' => by
        rcases mem_ball.mp h'' with h3 | h3
        · exact hxy h3
        · omega
    simp [this, h']
  · have h' : ¬ min (pv m x y) (pv m x z) < pv m y z :=
      fun h'' => h ((outside_iff hm hxz).mp h'')
    have : (ball m y (pv m y z)).testBit x = true := mem_ball.mpr (Or.inr (by omega))
    simp [this, h']

theorem excess_eq (x y z : Fin 6) :
    excess (m x - m z) (m x - m y) = if min (pv m x z) (pv m x y) < pv m y z then 1 else 0 := by
  unfold excess; rw [show m x - m z - (m x - m y) = m y - m z by ring]; rfl

theorem excess_eq' (x y z : Fin 6) :
    excess (m x - m z) (m y - m z) = if min (pv m x z) (pv m y z) < pv m x y then 1 else 0 := by
  unfold excess; rw [show m x - m z - (m y - m z) = m x - m y by ring]; rfl

/-- **One rectangle of the tree.** Rows `i, k`, columns `j, l` (as labels). `rectData` of the
tree reads off `rectExcess` of the four marks, and at the actual assignment `α` its parity
column is the parity of the depth sum `v₃(cj - cl) + v₃(rk - ri) + rectMixedMin`. -/
theorem rect_data (hm : Function.Injective m) {t : List ℕ} (ht : Good m 63 t) {i k j l : Fin 6}
    (hik : i ≠ k) (hij : i ≠ j) (hil : i ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) (hjl : j ≠ l) :
    (rectData (t.zip parityColumns') (2 ^ (i : ℕ)) (2 ^ (k : ℕ)) (2 ^ (j : ℕ)) (2 ^ (l : ℕ))).1 =
      rectExcess (m i) (m k) (m j) (m l) ∧
    (rectData (t.zip parityColumns') (2 ^ (i : ℕ)) (2 ^ (k : ℕ)) (2 ^ (j : ℕ)) (2 ^ (l : ℕ))).2.testBit
        (bitsToNat (t.map fun x => decide (depth m x % 2 = 1))) =
      decide ((padicValInt 3 (m j - m l) + padicValInt 3 (m k - m i) +
        rectMixedMin (m i) (m k) (m j) (m l)) % 2 = 1) := by
  have q3 : ∀ x y z : Fin 6, (2 ^ (x : ℕ) ||| 2 ^ (y : ℕ) ||| 2 ^ (z : ℕ)) < 64 := fun x y z =>
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (pow_lt x) (pow_lt y)) (pow_lt z)
  have tb : ∀ x y z u : Fin 6, (2 ^ (x : ℕ) ||| 2 ^ (y : ℕ) ||| 2 ^ (z : ℕ)).testBit u =
      decide (u = x ∨ u = y ∨ u = z) := by
    intro x y z u; rw [Nat.testBit_or, Nat.testBit_or, bit_pow, bit_pow, bit_pow]
    simp [Bool.or_assoc]
  obtain ⟨r1, p1⟩ := lookup_pair hm ht hik
  obtain ⟨r2, p2⟩ := lookup_pair hm ht hjl
  obtain ⟨-, p3⟩ := lookup_triple hm ht hij hil (q3 i j l) (tb i j l)
  obtain ⟨-, p4⟩ := lookup_triple hm ht hkj hkl (q3 k j l) (tb k j l)
  obtain ⟨-, p5⟩ := lookup_triple hm ht (Ne.symm hij) (Ne.symm hkj) (q3 i k j)
    (fun u => by rw [tb]; simp only [decide_eq_decide]; tauto)
  obtain ⟨-, p6⟩ := lookup_triple hm ht (Ne.symm hil) (Ne.symm hkl) (q3 i k l)
    (fun u => by rw [tb]; simp only [decide_eq_decide]; tauto)
  constructor
  · simp only [rectData]
    rw [r1, r2, inside_excess hm hij hil, inside_excess hm hkj hkl,
      inside_excess hm (Ne.symm hij) (Ne.symm hkj), inside_excess hm (Ne.symm hil) (Ne.symm hkl)]
    unfold rectExcess
    rw [excess_eq i j l, excess_eq' k i j, excess_eq' k i l, excess_eq k j l,
      pv_comm m j i, pv_comm m j k, pv_comm m l i, pv_comm m l k, pv_comm m k i,
      min_comm (pv m i l) (pv m i j), min_comm (pv m k j) (pv m i j),
      min_comm (pv m k l) (pv m i l), min_comm (pv m k l) (pv m k j)]
    omega
  · simp only [rectData, Nat.testBit_xor, p1, p2, p3, p4, p5, p6, dxor]
    unfold rectMixedMin
    change decide (_ % 2 = 1) = decide ((pv m j l + pv m k i + (min (pv m i l) (pv m i j) +
      min (pv m k j) (pv m i j) + min (pv m k l) (pv m i l) + min (pv m k l) (pv m k j))) % 2 = 1)
    rw [pv_comm m j i, pv_comm m j k, pv_comm m l i, pv_comm m l k, pv_comm m k i,
      min_comm (pv m i l) (pv m i j), min_comm (pv m k j) (pv m i j),
      min_comm (pv m k l) (pv m i l), min_comm (pv m k l) (pv m k j)]
    simp only [decide_eq_decide]
    generalize min (pv m i j) (pv m i l) = A
    generalize min (pv m k j) (pv m k l) = B
    generalize min (pv m i j) (pv m k j) = C
    generalize min (pv m i l) (pv m k l) = D
    omega

/-- **One rectangle.** Given the parity equation of the residues `2, 3` for the four marks
(the conclusion of `rectangle_class` or `grid_rect`), the corresponding step of `classify`
keeps the actual depth-parity assignment and records the bit `rectExcess mod 2`. -/
theorem rect_ok (hm : Function.Injective m) {t : List ℕ} (ht : Good m 63 t) {i k j l : Fin 6}
    (hik : i ≠ k) (hij : i ≠ j) (hil : i ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) (hjl : j ≠ l)
    (hpar : (padicValInt 3 (m j - m l) + padicValInt 3 (m k - m i) +
      rectMixedMin (m i) (m k) (m j) (m l)) % 2 =
      ((2 + rectExcess (m i) (m k) (m j) (m l) % 2 + rectExcess (m i) (m k) (m j) (m l)) / 2) % 2) :
    RectOK (t.zip parityColumns') (bitsToNat (t.map fun x => decide (depth m x % 2 = 1)))
      (2 ^ (i : ℕ)) (2 ^ (k : ℕ)) (2 ^ (j : ℕ)) (2 ^ (l : ℕ))
      (rectExcess (m i) (m k) (m j) (m l) % 2) := by
  obtain ⟨he, hh⟩ := rect_data hm ht hik hij hil hkj hkl hjl
  exact step_spec _ _ _ _ _ _ (alpha_lt ht) _ _ he hh hpar

end Rectangle

/-! ## The certificate and the shape of the class-27 pattern -/

def expectedLit : ℕ :=
  5525585641146058599573195202219768696304810875124740288757607271552665697918412760520381849841221285335825805785378821534989617292831084569179526019416065

theorem expected_eq : expected' = expectedLit := by decide +kernel

theorem expected_allowed : ∀ k < 512, expectedLit.testBit k = true → allowedMask k = true := by
  decide +kernel

/-- A tree of `trees 5 63` with a surviving parity assignment has an allowed class-27 mask. -/
theorem surviving_allowed (t : Tree) (ht : t ∈ trees 5 63) (hA : (classify t).1 ≠ 0)
    (hk : (classify t).2 < 512) : allowedMask (classify t).2 = true := by
  rw [trees_succ, if_neg (by decide)] at ht
  obtain ⟨cs, hcs, ht⟩ := List.mem_flatMap.mp ht
  have h2 := combine'_bit _ _ (List.mem_map_of_mem (f := rootSummary') hcs) _
    (rootSummary'_bit cs t ht hA)
  rw [cert', expected_eq] at h2
  exact expected_allowed _ hk h2

/-- The five shapes of `RestrictedRectangleShape`, for a Boolean pattern. -/
def ShapeB (M : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i j, M i j = false) ∨ (∃ r c, ∀ i j, M i j = true ↔ i ≠ r ∧ j ≠ c) ∨
    (∃ r, ∀ i j, M i j = true ↔ i ≠ r) ∨ (∃ c, ∀ i j, M i j = true ↔ j ≠ c) ∨
    (∃ r c, ∀ i j, M i j = true ↔ i ≠ r ∨ j ≠ c)

theorem shape_of_allowed : ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
    allowedMask (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * b00.toNat + b01.toNat) + b02.toNat) +
      b10.toNat) + b11.toNat) + b12.toNat) + b20.toNat) + b21.toNat) + b22.toNat) = true →
    ShapeB ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]] := by
  unfold ShapeB; decide +kernel

/-- The whole hierarchy of six distinct integer marks is a tree of `trees 5 63`. -/
theorem root_tree {m : Fin 6 → ℤ} (hm : Function.Injective m) :
    ∃ t ∈ trees 5 63, Good m 63 t := by
  have h63 : ball m 0 0 = 63 := by
    apply mask_ext (ball_lt 0 0) (by norm_num)
    intro i
    rw [show (ball m 0 0).testBit i = true from mem_ball.mpr (Or.inr (Nat.zero_le _))]
    fin_cases i <;> rfl
  have hc : card (ball m 0 0) ≤ 5 + 1 := (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨t, ht, hg⟩ := exists_tree hm 5 0 0 hc
  rw [h63] at ht hg
  exact ⟨t, ht, hg⟩

/-! ## Additive root grids -/

/-- Labels of the row and column marks. -/
def rowL : Fin 3 → Fin 6 := ![0, 1, 2]
def colL : Fin 3 → Fin 6 := ![3, 4, 5]

/-- The six marks of a root grid: `r i = g i 0 ^ 3` and `c j = g 0 0 ^ 3 - g 0 j ^ 3`. -/
def marks (g : Fin 3 → Fin 3 → ℤ) : Fin 6 → ℤ :=
  ![g 0 0 ^ 3, g 1 0 ^ 3, g 2 0 ^ 3, g 0 0 ^ 3 - g 0 0 ^ 3, g 0 0 ^ 3 - g 0 1 ^ 3,
    g 0 0 ^ 3 - g 0 2 ^ 3]

theorem marks_cell (g : Fin 3 → Fin 3 → ℤ)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) (i j : Fin 3) :
    marks g (rowL i) - marks g (colL j) = g i j ^ 3 := by
  have := hadd i j
  fin_cases i <;> fin_cases j <;> simp [marks, rowL, colL] at this ⊢ <;> linarith

theorem marks_injective (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j) :
    Function.Injective (marks g) := by
  have cube : ∀ {x y : ℤ}, 0 < x → x < y → x ^ 3 < y ^ 3 :=
    fun hx hxy => pow_lt_pow_left₀ hxy hx.le (by norm_num)
  have h01 := cube (hpos 0 0) (hcol 0 (show (0 : Fin 3) < 1 by decide))
  have h12 := cube (hpos 1 0) (hcol 0 (show (1 : Fin 3) < 2 by decide))
  have c01 := cube (hpos 0 0) (hrow 0 (show (0 : Fin 3) < 1 by decide))
  have c12 := cube (hpos 0 1) (hrow 0 (show (1 : Fin 3) < 2 by decide))
  have h0 : 0 < g 0 0 ^ 3 := pow_pos (hpos 0 0) 3
  beta_reduce at h01 h12
  have := hpos 0 0; have := hpos 1 0; have := hpos 2 0; have := hpos 0 1; have := hpos 0 2
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [marks] at h ⊢ <;> linarith

/-- Rows `i, k` and columns `j, l` of rectangle `(p, q)`, as mark labels. -/
theorem pair_ne (p : Fin 3) : (indexPair p).1 ≠ (indexPair p).2 := by
  fin_cases p <;> decide

theorem rowL_ne_colL (x y : Fin 3) : rowL x ≠ colL y := by
  fin_cases x <;> fin_cases y <;> decide

theorem rowL_inj {x y : Fin 3} (h : x ≠ y) : rowL x ≠ rowL y := by
  fin_cases x <;> fin_cases y <;> simp_all [rowL]

theorem colL_inj {x y : Fin 3} (h : x ≠ y) : colL x ≠ colL y := by
  fin_cases x <;> fin_cases y <;> simp_all [colL]

theorem mod_two_toNat (n : ℕ) : n % 2 = (decide (n % 2 = 1)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem pair_lt (p : Fin 3) : (indexPair p).1 < (indexPair p).2 := by
  fin_cases p <;> decide

/-- The five shapes of `RestrictedRectangleShape` for a pattern of rectangles. -/
def FiveShapes (M : Fin 3 → Fin 3 → Prop) : Prop :=
  (∀ i j, ¬ M i j) ∨ (∃ r c, ∀ i j, M i j ↔ i ≠ r ∧ j ≠ c) ∨ (∃ r, ∀ i j, M i j ↔ i ≠ r) ∨
    (∃ c, ∀ i j, M i j ↔ j ≠ c) ∨ (∃ r c, ∀ i j, M i j ↔ i ≠ r ∨ j ≠ c)

theorem FiveShapes.congr {M N : Fin 3 → Fin 3 → Prop} (hM : FiveShapes M)
    (h : ∀ i j, M i j ↔ N i j) : FiveShapes N := by
  have : M = N := funext fun i => funext fun j => propext (h i j)
  rwa [← this]

/-- Excess count of rectangle `(p, q)` (rows `indexPair p`, columns `indexPair q`). -/
def gridE (m : Fin 6 → ℤ) (p q : Fin 3) : ℕ :=
  rectExcess (m (rowL (indexPair p).1)) (m (rowL (indexPair p).2))
    (m (colL (indexPair q).1)) (m (colL (indexPair q).2))

/-- Depth sum of rectangle `(p, q)`: its two pair valuations and `rectMixedMin`. -/
def gridDepth (m : Fin 6 → ℤ) (p q : Fin 3) : ℕ :=
  padicValInt 3 (m (colL (indexPair q).1) - m (colL (indexPair q).2)) +
    padicValInt 3 (m (rowL (indexPair p).2) - m (rowL (indexPair p).1)) +
    rectMixedMin (m (rowL (indexPair p).1)) (m (rowL (indexPair p).2))
      (m (colL (indexPair q).1)) (m (colL (indexPair q).2))

/-- **Tree core.** For six distinct integer marks, a pattern `M` of rectangles has one of the
five shapes as soon as each rectangle is marked exactly when its excess count is odd and its
depth sum satisfies the parity equation of the residues `2, 3` modulo four. -/
theorem shape_of_parity {m : Fin 6 → ℤ} (hm : Function.Injective m) (M : Fin 3 → Fin 3 → Prop)
    (rect : ∀ p q : Fin 3, (M p q ↔ gridE m p q % 2 = 1) ∧
      gridDepth m p q % 2 = ((2 + gridE m p q % 2 + gridE m p q) / 2) % 2) :
    FiveShapes M := by
  obtain ⟨t, ht, hgood⟩ := root_tree hm
  have R : ∀ p q : Fin 3, RectOK (t.zip parityColumns')
      (bitsToNat (t.map fun x => decide (depth m x % 2 = 1)))
      (2 ^ ((rowL (indexPair p).1 : Fin 6) : ℕ)) (2 ^ ((rowL (indexPair p).2 : Fin 6) : ℕ))
      (2 ^ ((colL (indexPair q).1 : Fin 6) : ℕ)) (2 ^ ((colL (indexPair q).2 : Fin 6) : ℕ))
      (gridE m p q % 2) := fun p q =>
    rect_ok hm hgood (rowL_inj (pair_ne p)) (rowL_ne_colL _ _) (rowL_ne_colL _ _)
      (rowL_ne_colL _ _) (rowL_ne_colL _ _) (colL_inj (pair_ne q)) (rect p q).2
  set E := gridE m with hE
  obtain ⟨hbit, hmask⟩ := classify_spec t _ (alpha_lt hgood)
    (E 0 0 % 2) (E 0 1 % 2) (E 0 2 % 2) (E 1 0 % 2) (E 1 1 % 2) (E 1 2 % 2)
    (E 2 0 % 2) (E 2 1 % 2) (E 2 2 % 2)
    (R 0 0) (R 0 1) (R 0 2) (R 1 0) (R 1 1) (R 1 2) (R 2 0) (R 2 1) (R 2 2)
  have hA : (classify t).1 ≠ 0 := fun h => by rw [h] at hbit; simp at hbit
  have hk : (classify t).2 < 512 := by
    rw [hmask]
    have hlt : ∀ p q, E p q % 2 < 2 := fun p q => Nat.mod_lt _ (by norm_num)
    have := hlt 0 0; have := hlt 0 1; have := hlt 0 2; have := hlt 1 0; have := hlt 1 1
    have := hlt 1 2; have := hlt 2 0; have := hlt 2 1; have := hlt 2 2
    omega
  have allowed := surviving_allowed t ht hA hk
  rw [hmask] at allowed
  rw [mod_two_toNat (E 0 0), mod_two_toNat (E 0 1), mod_two_toNat (E 0 2), mod_two_toNat (E 1 0),
    mod_two_toNat (E 1 1), mod_two_toNat (E 1 2), mod_two_toNat (E 2 0), mod_two_toNat (E 2 1),
    mod_two_toNat (E 2 2)] at allowed
  have shape := shape_of_allowed _ _ _ _ _ _ _ _ _ allowed
  have hM : ∀ p q : Fin 3, (![![decide (E 0 0 % 2 = 1), decide (E 0 1 % 2 = 1),
      decide (E 0 2 % 2 = 1)], ![decide (E 1 0 % 2 = 1), decide (E 1 1 % 2 = 1),
      decide (E 1 2 % 2 = 1)], ![decide (E 2 0 % 2 = 1), decide (E 2 1 % 2 = 1),
      decide (E 2 2 % 2 = 1)]] p q = true ↔ M p q) := by
    intro p q
    rw [(rect p q).1]
    fin_cases p <;> fin_cases q <;> simp
  unfold ShapeB at shape
  simp only [hM] at shape
  unfold FiveShapes
  rcases shape with h | h | h | h | h
  · exact Or.inl fun i j hij => by have := (hM i j).mpr hij; rw [h i j] at this; simp at this
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Slope `n / m²` of rectangle `(p, q)` of a root grid, with corners
`a, b, c, d = g i j, g i l, g k j, g k l`, as in `EdgeProductGluing.slope`. -/
def rectSlope (g : Fin 3 → Fin 3 → ℤ) (p q : Fin 3) : ℚ :=
  ((g (indexPair p).1 (indexPair q).2 ^ 2 + g (indexPair p).2 (indexPair q).1 ^ 2 -
      g (indexPair p).1 (indexPair q).1 ^ 2 - g (indexPair p).2 (indexPair q).2 ^ 2 : ℤ) : ℚ) /
    ((g (indexPair p).1 (indexPair q).2 + g (indexPair p).2 (indexPair q).1 -
      g (indexPair p).1 (indexPair q).1 - g (indexPair p).2 (indexPair q).2 : ℤ) : ℚ) ^ 2

/-- **One rectangle of an actual grid, without class assumptions.** With
`w = v₃ (rectangleProduct g p q)`: `w ≢ 1 (mod 4)`, the slope trichotomy, `w ≡ e (mod 2)` and
the depth parity equation with `w mod 4` as its arithmetic input. -/
theorem grid_rect (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) (p q : Fin 3) :
    padicValInt 3 (rectangleProduct g p q) % 4 ≠ 1 ∧
    (padicValInt 3 (rectangleProduct g p q) % 4 = 3 ↔ 0 ≤ padicValRat 3 (rectSlope g p q)) ∧
    (padicValInt 3 (rectangleProduct g p q) % 4 = 2 ↔
      padicValRat 3 (rectSlope g p q) < 0 ∧ Odd (padicValRat 3 (rectSlope g p q))) ∧
    (padicValInt 3 (rectangleProduct g p q) % 4 = 0 ↔
      padicValRat 3 (rectSlope g p q) < 0 ∧ Even (padicValRat 3 (rectSlope g p q))) ∧
    padicValInt 3 (rectangleProduct g p q) % 2 = gridE (marks g) p q % 2 ∧
    gridDepth (marks g) p q % 2 =
      ((padicValInt 3 (rectangleProduct g p q) % 4 + gridE (marks g) p q) / 2) % 2 := by
  have hm := marks_injective g hpos hrow hcol
  set i := (indexPair p).1
  set k := (indexPair p).2
  set j := (indexPair q).1
  set l := (indexPair q).2
  have hP : rectangleProduct g p q =
      (g i l - g i j) * (g k j - g i j) * (g k l - g i l) * (g k l - g k j) := by
    unfold rectangleProduct horizontalStep verticalStep; ring
  have hij := marks_cell g hadd i j
  have hil := marks_cell g hadd i l
  have hkj := marks_cell g hadd k j
  have hkl := marks_cell g hadd k l
  have hcube : g i j ^ 3 + g k l ^ 3 = g i l ^ 3 + g k j ^ 3 := by linarith
  have h1 : g i j < g i l := hrow i (pair_lt q)
  have h2 : g i j < g k j := hcol j (pair_lt p)
  have h3 : g i l < g k l := hcol l (pair_lt p)
  have h4 : g k j < g k l := hrow k (pair_lt q)
  have hmix := mixed_difference_pos (g i j) (g i l) (g k j) (g k l) (hpos i j) h1 h2 hcube
  have hP0 : (g i l - g i j) * (g k j - g i j) * (g k l - g i l) * (g k l - g k j) ≠ 0 := by
    have := mul_pos (mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (sub_pos.mpr h3))
      (sub_pos.mpr h4)
    exact this.ne'
  obtain ⟨-, -⟩ := edge_product_val_three hcube hmix.ne' hP0
  have h14 := (edge_product_val_three hcube hmix.ne' hP0)
  have tri := edge_product_slope_three hcube hmix.ne' hP0
  obtain ⟨hres2, hres⟩ := rectangle_residue hij hil hkj hkl (hpos i j).ne' (hpos i l).ne'
    (hpos k j).ne' (hpos k l).ne' (fun h => rowL_inj (pair_ne p) (hm h))
    (fun h => colL_inj (pair_ne q) (hm h))
  rw [← hP] at h14 tri hres2 hres
  refine ⟨?_, tri.1, tri.2.1, tri.2.2, hres2, hres⟩
  obtain ⟨hA, hB⟩ := h14
  by_cases hc : (g i l ^ 2 + g k j ^ 2 - g i j ^ 2 - g k l ^ 2 = 0 ∨
      2 * padicValInt 3 (g i l + g k j - g i j - g k l) ≤
        padicValInt 3 (g i l ^ 2 + g k j ^ 2 - g i j ^ 2 - g k l ^ 2))
  · have := hA hc; omega
  · obtain ⟨hn, hlt⟩ := not_or.mp hc
    have := hB hn (by omega); omega

/-- **Shape theorem without the class assumption.** In a positive sorted additive root grid in
which no edge product has `v₃ P ≡ 0 (mod 4)`, the rectangles with `v₃ P ≡ 3 (mod 4)` form one of
the five shapes. Nothing is assumed about `P` away from 3 or about its unit part. -/
theorem regularShape (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (hnz : ∀ p q, padicValInt 3 (rectangleProduct g p q) % 4 ≠ 0) :
    FiveShapes fun p q => padicValInt 3 (rectangleProduct g p q) % 4 = 3 := by
  apply shape_of_parity (marks_injective g hpos hrow hcol)
  intro p q
  obtain ⟨h1, -, -, -, h2, hpar⟩ := grid_rect g hpos hrow hcol hadd p q
  have h0 := hnz p q
  refine ⟨by omega, ?_⟩
  rw [hpar]; omega

/-- **Odd-pole form.** If every slope with a pole at 3 has a pole of odd order, the rectangles
with 3-integral slope form one of the five shapes. -/
theorem oddPoleShape (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (hpole : ∀ p q, padicValRat 3 (rectSlope g p q) < 0 → Odd (padicValRat 3 (rectSlope g p q))) :
    FiveShapes fun p q => 0 ≤ padicValRat 3 (rectSlope g p q) := by
  refine (regularShape g hpos hrow hcol hadd fun p q h => ?_).congr fun p q =>
    (grid_rect g hpos hrow hcol hadd p q).2.1
  obtain ⟨hneg, heven⟩ := (grid_rect g hpos hrow hcol hadd p q).2.2.2.1.mp h
  exact (Int.not_even_iff_odd.mpr (hpole p q hneg)) heven

theorem val_class {g : Fin 3 → Fin 3 → ℤ} {p q : Fin 3} {D t : ℤ} (ht : t ≠ 0)
    (hD : D = 9 ∨ D = 27) (h : rectangleProduct g p q = D * t ^ 4) :
    padicValInt 3 (rectangleProduct g p q) % 4 = if D = 27 then 3 else 2 := by
  have hD0 : D ≠ 0 := by rcases hD with rfl | rfl <;> norm_num
  rw [h, padicValInt.mul hD0 (pow_ne_zero 4 ht), val_pow ht]
  rcases hD with rfl | rfl
  · rw [val_eq (z := 9) (n := 2) (by norm_num) (by norm_num)]; simp
  · rw [val_eq (z := 27) (n := 3) (by norm_num) (by norm_num)]; simp

/-- **The tree bridge** (`RestrictedRectangleShape`), now a corollary of `regularShape`: the
class hypothesis only supplies `v₃ P mod 4 ∈ {2, 3}`. -/
theorem restrictedRectangleShape : RestrictedRectangleShape := by
  intro g _ hpos hrow hcol hadd hclass marked
  have key : ∀ p q, (padicValInt 3 (rectangleProduct g p q) % 4 = 2 ∨
      padicValInt 3 (rectangleProduct g p q) % 4 = 3) ∧
      (marked p q ↔ padicValInt 3 (rectangleProduct g p q) % 4 = 3) := by
    intro p q
    obtain ⟨t, ht, h9 | h27⟩ := hclass p q
    · have h := val_class ht.ne' (Or.inl rfl) h9
      simp at h
      refine ⟨Or.inl h, ⟨fun ⟨t', ht', h'⟩ => ?_, fun h' => by omega⟩⟩
      simpa using val_class ht'.ne' (Or.inr rfl) h'
    · have h := val_class ht.ne' (Or.inr rfl) h27
      simp at h
      exact ⟨Or.inr h, ⟨fun _ => h, fun _ => ⟨t, ht, h27⟩⟩⟩
  exact (regularShape g hpos hrow hcol hadd fun p q => by
    rcases (key p q).1 with h | h <;> omega).congr fun p q => (key p q).2.symm

end OMA.SemiMagicCubes.ThreeAdicTree

#print axioms OMA.SemiMagicCubes.ThreeAdicTree.exists_tree
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.root_tree
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.rect_ok
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.surviving_allowed
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.shape_of_parity
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.grid_rect
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.regularShape
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.oddPoleShape
#print axioms OMA.SemiMagicCubes.ThreeAdicTree.restrictedRectangleShape
