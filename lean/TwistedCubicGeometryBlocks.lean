import Mathlib

/-!
# Base-point block configurations (finite check)

A real base point `z` of the twisted cubic carries the block `R × C` of cells vanishing at `z`
with `|R|, |C| ≥ 2` (`twisted_cubic_reduction.md`, section "Base-point configurations"). There
are fifteen such blocks other than `3 × 3`. A configuration is a set of blocks, one per base point.
Its admissibility conditions are:

* the rectangles of distinct blocks are disjoint (a rectangle has one base point,
  `TwGrid.base_point_unique`);
* each cell lies in at most three blocks (a nonzero cubic has at most three roots);
* each pair of rows and each pair of columns carries one or three base-point rectangles
  (Corollary 5 of the note with `TwGrid.pair_count`).

`admissible_iff` lists the 41 admissible configurations, and `orbit_reps` shows that each is the
image of one of five representatives under row and column permutations and transposition. This
is the enumeration of the note's script `twisted_cubic_base_points.py`; its premises are those
listed, of which the last is not proved in Lean.

Encoding: a row or column set is a 3-bit mask, a block is `(R, C)`, a configuration is a 15-bit
mask over `blocks`, and a rectangle `(row pair p, column pair q)` is bit `3 p + q` of a 9-bit
mask, with pairs `{0,1}, {0,2}, {1,2}` as masks `3, 5, 6`.
-/

namespace OMA.SemiMagicCubes.TwistedCubicGeometryBlocks

def sets : List ℕ := [3, 5, 6, 7]

/-- The fifteen blocks `(R, C)`, excluding `3 × 3`. -/
def blocks : List (ℕ × ℕ) :=
  (sets.flatMap fun R => sets.map fun C => (R, C)).filter fun b => !(b.1 == 7 && b.2 == 7)

def pairMasks : List ℕ := [3, 5, 6]

def sub (a b : ℕ) : Bool := a &&& b == a

/-- The rectangles of a block, as a 9-bit mask. -/
def rectsOf (b : ℕ × ℕ) : ℕ :=
  ((List.range 3).flatMap fun p => (List.range 3).map fun q => (p, q)).foldl
    (fun acc pq => if sub (pairMasks.getD pq.1 0) b.1 && sub (pairMasks.getD pq.2 0) b.2
      then acc ||| (1 <<< (3 * pq.1 + pq.2)) else acc) 0

def chosen (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range 15).filter fun k => m.testBit k).map fun k => blocks.getD k (0, 0)

/-- Rectangles of distinct blocks are disjoint; returns the union, or `none` on overlap. -/
def union (bs : List (ℕ × ℕ)) : Option ℕ :=
  bs.foldl (fun acc b => acc.bind fun U => if rectsOf b &&& U == 0 then some (U ||| rectsOf b)
    else none) (some 0)

def cellsOK (bs : List (ℕ × ℕ)) : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun j =>
    (bs.filter fun b => b.1.testBit i && b.2.testBit j).length ≤ 3

def countOK (n : ℕ) : Bool := n == 1 || n == 3

def pairsOK (U : ℕ) : Bool :=
  ((List.range 3).all fun p => countOK ((List.range 3).filter fun q => U.testBit (3 * p + q)).length)
    && ((List.range 3).all fun q =>
      countOK ((List.range 3).filter fun p => U.testBit (3 * p + q)).length)

/-- Admissibility of a configuration. -/
def ok (m : ℕ) : Bool :=
  match union (chosen m) with
  | none => false
  | some U => cellsOK (chosen m) && pairsOK U

/-- The 41 admissible configurations. -/
def admissibleList : List ℕ := [279, 280, 292, 322, 369, 385, 532, 551, 552, 577, 626, 642, 1042, 1057, 1095, 1096, 1140, 1156, 1809, 1826, 1860, 1928, 2065, 2082, 2116, 2168, 2183, 2184, 4102, 4192, 5632, 8197, 8272, 9472, 13380, 16387, 16432, 17152, 21026, 24849, 28672]

/-! ### Symmetries -/

def perms : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def permMask (p : List ℕ) (R : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc i => if R.testBit i then acc ||| (1 <<< p.getD i 0) else acc) 0

def actBlock (p q : List ℕ) (t : Bool) (b : ℕ × ℕ) : ℕ × ℕ :=
  let b' := (permMask p b.1, permMask q b.2)
  if t then (b'.2, b'.1) else b'

def indexOf (b : ℕ × ℕ) : ℕ := (List.range 15).foldl (fun acc k =>
  if blocks.getD k (0, 0) == b then k else acc) 0

def act (p q : List ℕ) (t : Bool) (m : ℕ) : ℕ :=
  (chosen m).foldl (fun acc b => acc ||| (1 <<< indexOf (actBlock p q t b))) 0

/-- Representatives: permutation of three `2 × 2` blocks, three `2 × 3` blocks, two `2 × 2` and
one `3 × 2`, the cross of five `2 × 2`, three `2 × 2` and two `2 × 3`. -/
def reps : List ℕ := [279, 280, 292, 1928, 2184]

theorem blocks_length : blocks.length = 15 := by decide

theorem slice0 : (List.range 1024).all (fun r => ok (0 * 1024 + r) == admissibleList.contains (0 * 1024 + r)) = true := by
  decide +kernel

theorem slice1 : (List.range 1024).all (fun r => ok (1 * 1024 + r) == admissibleList.contains (1 * 1024 + r)) = true := by
  decide +kernel

theorem slice2 : (List.range 1024).all (fun r => ok (2 * 1024 + r) == admissibleList.contains (2 * 1024 + r)) = true := by
  decide +kernel

theorem slice3 : (List.range 1024).all (fun r => ok (3 * 1024 + r) == admissibleList.contains (3 * 1024 + r)) = true := by
  decide +kernel

theorem slice4 : (List.range 1024).all (fun r => ok (4 * 1024 + r) == admissibleList.contains (4 * 1024 + r)) = true := by
  decide +kernel

theorem slice5 : (List.range 1024).all (fun r => ok (5 * 1024 + r) == admissibleList.contains (5 * 1024 + r)) = true := by
  decide +kernel

theorem slice6 : (List.range 1024).all (fun r => ok (6 * 1024 + r) == admissibleList.contains (6 * 1024 + r)) = true := by
  decide +kernel

theorem slice7 : (List.range 1024).all (fun r => ok (7 * 1024 + r) == admissibleList.contains (7 * 1024 + r)) = true := by
  decide +kernel

theorem slice8 : (List.range 1024).all (fun r => ok (8 * 1024 + r) == admissibleList.contains (8 * 1024 + r)) = true := by
  decide +kernel

theorem slice9 : (List.range 1024).all (fun r => ok (9 * 1024 + r) == admissibleList.contains (9 * 1024 + r)) = true := by
  decide +kernel

theorem slice10 : (List.range 1024).all (fun r => ok (10 * 1024 + r) == admissibleList.contains (10 * 1024 + r)) = true := by
  decide +kernel

theorem slice11 : (List.range 1024).all (fun r => ok (11 * 1024 + r) == admissibleList.contains (11 * 1024 + r)) = true := by
  decide +kernel

theorem slice12 : (List.range 1024).all (fun r => ok (12 * 1024 + r) == admissibleList.contains (12 * 1024 + r)) = true := by
  decide +kernel

theorem slice13 : (List.range 1024).all (fun r => ok (13 * 1024 + r) == admissibleList.contains (13 * 1024 + r)) = true := by
  decide +kernel

theorem slice14 : (List.range 1024).all (fun r => ok (14 * 1024 + r) == admissibleList.contains (14 * 1024 + r)) = true := by
  decide +kernel

theorem slice15 : (List.range 1024).all (fun r => ok (15 * 1024 + r) == admissibleList.contains (15 * 1024 + r)) = true := by
  decide +kernel

theorem slice16 : (List.range 1024).all (fun r => ok (16 * 1024 + r) == admissibleList.contains (16 * 1024 + r)) = true := by
  decide +kernel

theorem slice17 : (List.range 1024).all (fun r => ok (17 * 1024 + r) == admissibleList.contains (17 * 1024 + r)) = true := by
  decide +kernel

theorem slice18 : (List.range 1024).all (fun r => ok (18 * 1024 + r) == admissibleList.contains (18 * 1024 + r)) = true := by
  decide +kernel

theorem slice19 : (List.range 1024).all (fun r => ok (19 * 1024 + r) == admissibleList.contains (19 * 1024 + r)) = true := by
  decide +kernel

theorem slice20 : (List.range 1024).all (fun r => ok (20 * 1024 + r) == admissibleList.contains (20 * 1024 + r)) = true := by
  decide +kernel

theorem slice21 : (List.range 1024).all (fun r => ok (21 * 1024 + r) == admissibleList.contains (21 * 1024 + r)) = true := by
  decide +kernel

theorem slice22 : (List.range 1024).all (fun r => ok (22 * 1024 + r) == admissibleList.contains (22 * 1024 + r)) = true := by
  decide +kernel

theorem slice23 : (List.range 1024).all (fun r => ok (23 * 1024 + r) == admissibleList.contains (23 * 1024 + r)) = true := by
  decide +kernel

theorem slice24 : (List.range 1024).all (fun r => ok (24 * 1024 + r) == admissibleList.contains (24 * 1024 + r)) = true := by
  decide +kernel

theorem slice25 : (List.range 1024).all (fun r => ok (25 * 1024 + r) == admissibleList.contains (25 * 1024 + r)) = true := by
  decide +kernel

theorem slice26 : (List.range 1024).all (fun r => ok (26 * 1024 + r) == admissibleList.contains (26 * 1024 + r)) = true := by
  decide +kernel

theorem slice27 : (List.range 1024).all (fun r => ok (27 * 1024 + r) == admissibleList.contains (27 * 1024 + r)) = true := by
  decide +kernel

theorem slice28 : (List.range 1024).all (fun r => ok (28 * 1024 + r) == admissibleList.contains (28 * 1024 + r)) = true := by
  decide +kernel

theorem slice29 : (List.range 1024).all (fun r => ok (29 * 1024 + r) == admissibleList.contains (29 * 1024 + r)) = true := by
  decide +kernel

theorem slice30 : (List.range 1024).all (fun r => ok (30 * 1024 + r) == admissibleList.contains (30 * 1024 + r)) = true := by
  decide +kernel

theorem slice31 : (List.range 1024).all (fun r => ok (31 * 1024 + r) == admissibleList.contains (31 * 1024 + r)) = true := by
  decide +kernel


/-- **Exact list of admissible configurations.** -/
theorem admissible_iff (m : ℕ) (hm : m < 2 ^ 15) : ok m = true ↔ m ∈ admissibleList := by
  have key : ∀ m < 2 ^ 15, (ok m == admissibleList.contains m) = true := by
    intro m hm
    obtain ⟨s, hs, r, hr, rfl⟩ : ∃ s < 32, ∃ r < 1024, m = s * 1024 + r :=
      ⟨m / 1024, by omega, m % 1024, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases s
    · exact List.all_eq_true.mp slice0 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice1 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice2 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice3 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice4 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice5 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice6 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice7 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice8 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice9 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice10 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice11 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice12 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice13 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice14 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice15 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice16 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice17 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice18 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice19 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice20 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice21 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice22 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice23 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice24 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice25 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice26 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice27 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice28 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice29 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice30 r (List.mem_range.mpr hr)
    · exact List.all_eq_true.mp slice31 r (List.mem_range.mpr hr)
  have := key m hm
  rw [beq_iff_eq] at this
  rw [this, List.contains_iff_mem]

/-- **Five classes.** Every admissible configuration is the image of a representative under
row and column permutations and transposition. -/
theorem orbit_reps : admissibleList.all (fun m => reps.any fun r => perms.any fun p =>
    perms.any fun q => [false, true].any fun t => act p q t r == m) = true := by
  decide +kernel

end OMA.SemiMagicCubes.TwistedCubicGeometryBlocks

#print axioms OMA.SemiMagicCubes.TwistedCubicGeometryBlocks.admissible_iff
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometryBlocks.orbit_reps
