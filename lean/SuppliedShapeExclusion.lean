import ShapeTranslate

/-!
# The supplied shapes reduce to one rank-zero quotient

`ShapeTranslate.Realizable D`: one positive base and one positive scale make every offset of `D`
a positive rational cube.  Each of the supplied tables forces marks on the quotient curves below.

* `offset_mark`: four offsets `o, o + n k, o + m k, o + (m+n) k` of a realization give a marked
  point `IsMark m n r`. By `mark_point` this gives a point with `X > 0` on `E(m,n)`.
* `second_marks`: the table `H = 3, 228, 231`, `V = 60, 70, 130` gives marked points at
  `m/n = 19/5, 3/70, 114/65`.  `second_excluded`: excluding marked points at any one of
  them excludes the table at every positive scale.
* `first_marks`, `first_excluded`: the table `H = 1, 13, 14`, `V = 45, 60, 105` with
  `m/n = 1/45, 13/60, 1/105, 13/105`.
* `*_excluded_of_points`: the same from `¬ PositivePoint`, the form PARI's rank bounds address.

`SuppliedSecondDescent.second_not_realizable` discharges the second table via 19/5.
`SuppliedShapeTriples` realizes every three-offset subset of both tables.
-/

namespace OMA.SemiMagicCubes.SuppliedShapeExclusion

open RectangleQuotient ShapeTranslate

/-- Four offsets forming a rectangle of a realization give a marked point. -/
theorem offset_mark {D : Set ℚ} (h : Realizable D) {o m n k : ℚ} (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (h1 : o ∈ D) (h2 : o + n * k ∈ D) (h3 : o + m * k ∈ D)
    (h4 : o + m * k + n * k ∈ D) : ∃ r, IsMark m n r := by
  obtain ⟨base, L, _, hL, hD⟩ := h
  obtain ⟨a, ha, ea⟩ := hD o h1
  obtain ⟨b, -, eb⟩ := hD _ h2
  obtain ⟨c, -, ec⟩ := hD _ h3
  obtain ⟨d, -, ed⟩ := hD _ h4
  exact ⟨_, rectangle_mark (L := k * L) ha hm hn (mul_pos hk hL)
    (by rw [eb, ea]; ring) (by rw [ec, ea]; ring) (by rw [ed, ea]; ring)⟩

/-- A marked point is a point with `X > 0`. -/
theorem mark_point {m n r : ℚ} (hm : 0 < m) (h : IsMark m n r) : PositivePoint m n := by
  obtain ⟨hr, hr1, Y, hY⟩ := h
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  exact ⟨abscissa m r, Y, by unfold abscissa; positivity, hY⟩

/-- The rectangles of `H = 3, 228, 231`, `V = 60, 70, 130` with rank-zero quotients:
offsets `3, 63, 231, 291` (`19/5`), `60, 63, 130, 133` (`3/70`), `3, 133, 231, 361` (`114/65`). -/
theorem second_marks (h : Realizable secondOffsets) :
    (∃ r, IsMark 19 5 r) ∧ (∃ r, IsMark 3 70 r) ∧ (∃ r, IsMark 114 65 r) :=
  ⟨offset_mark h (o := 3) (k := 12) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [secondOffsets]) (by norm_num [secondOffsets]) (by norm_num [secondOffsets])
      (by norm_num [secondOffsets]),
    offset_mark h (o := 60) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [secondOffsets]) (by norm_num [secondOffsets]) (by norm_num [secondOffsets])
      (by norm_num [secondOffsets]),
    offset_mark h (o := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [secondOffsets]) (by norm_num [secondOffsets]) (by norm_num [secondOffsets])
      (by norm_num [secondOffsets])⟩

/-- The rectangles of `H = 1, 13, 14`, `V = 45, 60, 105` with rank-zero quotients:
offsets `0, 1, 45, 46` (`1/45`), `46, 59, 106, 119` (`13/60`), `0, 1, 105, 106` (`1/105`),
`1, 14, 106, 119` (`13/105`). -/
theorem first_marks (h : Realizable firstOffsets) :
    (∃ r, IsMark 1 45 r) ∧ (∃ r, IsMark 13 60 r) ∧ (∃ r, IsMark 1 105 r) ∧
      (∃ r, IsMark 13 105 r) :=
  ⟨offset_mark h (o := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [firstOffsets]) (by norm_num [firstOffsets]) (by norm_num [firstOffsets])
      (by norm_num [firstOffsets]),
    offset_mark h (o := 46) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [firstOffsets]) (by norm_num [firstOffsets]) (by norm_num [firstOffsets])
      (by norm_num [firstOffsets]),
    offset_mark h (o := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [firstOffsets]) (by norm_num [firstOffsets]) (by norm_num [firstOffsets])
      (by norm_num [firstOffsets]),
    offset_mark h (o := 1) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [firstOffsets]) (by norm_num [firstOffsets]) (by norm_num [firstOffsets])
      (by norm_num [firstOffsets])⟩

/-- The exact missing input for the second table: no marked point at one of its three
rank-zero ratios. -/
theorem second_excluded
    (h : (∀ r, ¬ IsMark 19 5 r) ∨ (∀ r, ¬ IsMark 3 70 r) ∨ (∀ r, ¬ IsMark 114 65 r)) :
    ¬ Realizable secondOffsets := by
  intro hR
  obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩⟩ := second_marks hR
  rcases h with h | h | h
  exacts [h r1 h1, h r2 h2, h r3 h3]

/-- The exact missing input for the first table. -/
theorem first_excluded
    (h : (∀ r, ¬ IsMark 1 45 r) ∨ (∀ r, ¬ IsMark 13 60 r) ∨ (∀ r, ¬ IsMark 1 105 r) ∨
      (∀ r, ¬ IsMark 13 105 r)) :
    ¬ Realizable firstOffsets := by
  intro hR
  obtain ⟨⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩, ⟨r4, h4⟩⟩ := first_marks hR
  rcases h with h | h | h | h
  exacts [h r1 h1, h r2 h2, h r3 h3, h r4 h4]

/-- The same reductions from rank zero: no point with `X > 0` on one quotient. -/
theorem second_excluded_of_points
    (h : ¬ PositivePoint 19 5 ∨ ¬ PositivePoint 3 70 ∨ ¬ PositivePoint 114 65) :
    ¬ Realizable secondOffsets := by
  apply second_excluded
  rcases h with h | h | h
  · exact Or.inl fun r hr => h (mark_point (by norm_num) hr)
  · exact Or.inr (Or.inl fun r hr => h (mark_point (by norm_num) hr))
  · exact Or.inr (Or.inr fun r hr => h (mark_point (by norm_num) hr))

theorem first_excluded_of_points
    (h : ¬ PositivePoint 1 45 ∨ ¬ PositivePoint 13 60 ∨ ¬ PositivePoint 1 105 ∨
      ¬ PositivePoint 13 105) :
    ¬ Realizable firstOffsets := by
  apply first_excluded
  rcases h with h | h | h | h
  · exact Or.inl fun r hr => h (mark_point (by norm_num) hr)
  · exact Or.inr (Or.inl fun r hr => h (mark_point (by norm_num) hr))
  · exact Or.inr (Or.inr (Or.inl fun r hr => h (mark_point (by norm_num) hr)))
  · exact Or.inr (Or.inr (Or.inr fun r hr => h (mark_point (by norm_num) hr)))

#print axioms offset_mark
#print axioms mark_point
#print axioms second_marks
#print axioms first_marks
#print axioms second_excluded
#print axioms first_excluded
#print axioms second_excluded_of_points
#print axioms first_excluded_of_points

end OMA.SemiMagicCubes.SuppliedShapeExclusion
