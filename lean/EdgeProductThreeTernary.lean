import EdgeProductThreeTree

/-!
# Unconditional 3-adic residue patterns of the nine rectangles

For every positive sorted additive grid of integer cubes, each of the nine edge products has
`v₃ P mod 4 ∈ {0, 2, 3}` (`grid_rect`; `3` exactly for a 3-integral slope, `2`/`0` for a pole of
odd/even order). `gridCode_mem` shows, with no assumption on the products, that the pattern of
these residues is forced by a tree of `trees 5 63` and a parity assignment (`gridCode_tree`;
`treeCodes` reads, for each assignment, the residue each rectangle must have: 3 when its excess
count is odd, otherwise 2 or 0 as the depth parity equation dictates).

The kernel certificates `ternarySplit*` (one per root split of `children 63`) show that every
code produced by the enumeration is one of the 584 codes of `allowedCodes`, so
`gridCode_allowed` holds for every grid. The square product of the nine edge products alone
allows 9842 patterns (those with an even number of residue-3 rectangles). Consequences for the rectangles with residue 3 (3-integral
slope), with no assumption on the others (`regular_*`):

* their mask is one of the 124 masks of `regularMasks` (out of 256 even masks);
* their number is even, and two of them alone share a row pair or a column pair;
* as a 0/1 matrix they are singular modulo 2.

Build: as for `EdgeProductThreeTree.lean`, with that file's olean also in the private directory.
-/

namespace OMA.SemiMagicCubes.ThreeAdicTernary

open OMA.SemiMagicCubes OMA.SemiMagicCubes.ThreeAdicPatterns OMA.SemiMagicCubes.ThreeAdicTree

/-- The nine rectangles of `classify` (rows, then columns, as one-bit masks), in its order. -/
def rects : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 8, 16), (1, 2, 8, 32), (1, 2, 16, 32), (1, 4, 8, 16), (1, 4, 8, 32), (1, 4, 16, 32),
   (2, 4, 8, 16), (2, 4, 8, 32), (2, 4, 16, 32)]

/-- Base-3 digit of the residue `v₃ P mod 4` forced at assignment `α` for a rectangle with
excess count `ed.1` and parity column `ed.2`: `2` for residue 3, `1` for residue 2, `0` for
residue 0, and `none` when no residue fits. -/
def digit (ed : ℕ × ℕ) (α : ℕ) : Option ℕ :=
  if ed.1 % 2 = 1 then
    (if (ed.2.testBit α).toNat = (3 + ed.1) / 2 % 2 then some 2 else none)
  else some (if (ed.2.testBit α).toNat = (2 + ed.1) / 2 % 2 then 1 else 0)

/-- Base-3 code of the residue pattern forced at `α`, first rectangle most significant. -/
def code (nodes : List (ℕ × ℕ)) (α : ℕ) : Option ℕ :=
  rects.foldl (fun acc r => acc.bind fun c =>
    (digit (rectData nodes r.1 r.2.1 r.2.2.1 r.2.2.2) α).map fun x => 3 * c + x) (some 0)

def codeBit : Option ℕ → ℕ
  | some c => 1 <<< c
  | none => 0

/-- Residue codes forced by a tree over its parity assignments, as a bit set. -/
def treeCodes (t : List ℕ) : ℕ :=
  (List.range 32).foldl (fun acc α => acc ||| codeBit (code (t.zip parityColumns') α)) 0

/-- Residue codes of the trees below one root split, as a bit set. -/
def splitCodes (cs : List ℕ) : ℕ := (below 4 63 cs).foldl (fun acc t => acc ||| treeCodes t) 0

/-- Base-3 digit of a residue `w mod 4`. -/
def resDigit (w : ℕ) : ℕ := if w % 4 = 3 then 2 else if w % 4 = 2 then 1 else 0

/-- Base-3 code of the residues `v₃ P mod 4` of the nine rectangles of a root grid. -/
def gridCode (g : Fin 3 → Fin 3 → ℤ) : ℕ :=
  let d := fun p q => resDigit (padicValInt 3 (rectangleProduct g p q))
  3 * (3 * (3 * (3 * (3 * (3 * (3 * (3 * d 0 0 + d 0 1) + d 0 2) + d 1 0) + d 1 1) + d 1 2) +
    d 2 0) + d 2 1) + d 2 2

theorem testBit_foldl_or {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) {x : α} (hx : x ∈ l)
    {c : ℕ} (hc : (f x).testBit c = true) :
    (l.foldl (fun acc t => acc ||| f t) init).testBit c = true := by
  have mono : ∀ (l : List α) (init : ℕ), init.testBit c = true →
      (l.foldl (fun acc t => acc ||| f t) init).testBit c = true := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons y ys ih => intro init h; apply ih; simp [h]
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · apply mono; simp [hc]
    · exact ih _ hx

theorem mem_of_testBit {l : List ℕ} {x : ℕ}
    (h : (l.foldl (fun acc c => acc ||| 1 <<< c) 0).testBit x = true) : x ∈ l := by
  have key : ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc c => acc ||| 1 <<< c) init).testBit x = true →
        init.testBit x = true ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons y ys ih =>
      intro init h
      rcases ih _ h with h' | h'
      · simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq] at h'
        rcases h' with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h')
  rcases key l 0 h with h' | h'
  · simp at h'
  · exact h'

/-- The digit read by the tree is the actual residue digit, given the residue form of the
rectangle formula. -/
theorem digit_spec (ed : ℕ × ℕ) {α D w : ℕ} (hh : ed.2.testBit α = decide (D % 2 = 1))
    (hpar : D % 2 = ((w % 4 + ed.1) / 2) % 2) (h2 : w % 2 = ed.1 % 2) (h1 : w % 4 ≠ 1) :
    digit ed α = some (resDigit w) := by
  have hb : (ed.2.testBit α).toNat = D % 2 := by
    rw [hh]; rcases Nat.mod_two_eq_zero_or_one D with h | h <;> simp [h]
  unfold digit resDigit
  rw [hb]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem rect_digit (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) {t : List ℕ}
    (ht : Good (marks g) 63 t) (p q : Fin 3) :
    digit (rectData (t.zip parityColumns') (2 ^ ((rowL (indexPair p).1 : Fin 6) : ℕ))
        (2 ^ ((rowL (indexPair p).2 : Fin 6) : ℕ)) (2 ^ ((colL (indexPair q).1 : Fin 6) : ℕ))
        (2 ^ ((colL (indexPair q).2 : Fin 6) : ℕ)))
      (bitsToNat (t.map fun x => decide (depth (marks g) x % 2 = 1))) =
      some (resDigit (padicValInt 3 (rectangleProduct g p q))) := by
  have hm := marks_injective g hpos hrow hcol
  obtain ⟨he, hh⟩ := rect_data hm ht (rowL_inj (pair_ne p)) (rowL_ne_colL _ _)
    (rowL_ne_colL _ _) (rowL_ne_colL _ _) (rowL_ne_colL _ _) (colL_inj (pair_ne q))
  obtain ⟨h1, -, -, -, h2, hpar⟩ := grid_rect g hpos hrow hcol hadd p q
  refine digit_spec _ hh ?_ ?_ h1
  · rw [he]; exact hpar
  · rw [he]; exact h2

/-- **The residue pattern of a grid comes from a tree.** The residues `v₃ P mod 4` of the nine
edge products of a positive sorted additive root grid are read off some tree of `trees 5 63`. -/
theorem gridCode_tree (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) :
    ∃ t ∈ trees 5 63, (treeCodes t).testBit (gridCode g) = true := by
  have hm := marks_injective g hpos hrow hcol
  obtain ⟨t, ht, hgood⟩ := root_tree hm
  have hα := alpha_lt hgood
  set α := bitsToNat (t.map fun x => decide (depth (marks g) x % 2 = 1)) with hα_def
  have H := rect_digit g hpos hrow hcol hadd hgood
  set nodes := t.zip parityColumns' with hnodes
  set d := fun p q => resDigit (padicValInt 3 (rectangleProduct g p q)) with hd
  have d00 : digit (rectData nodes 1 2 8 16) α = some (d 0 0) := H 0 0
  have d01 : digit (rectData nodes 1 2 8 32) α = some (d 0 1) := H 0 1
  have d02 : digit (rectData nodes 1 2 16 32) α = some (d 0 2) := H 0 2
  have d10 : digit (rectData nodes 1 4 8 16) α = some (d 1 0) := H 1 0
  have d11 : digit (rectData nodes 1 4 8 32) α = some (d 1 1) := H 1 1
  have d12 : digit (rectData nodes 1 4 16 32) α = some (d 1 2) := H 1 2
  have d20 : digit (rectData nodes 2 4 8 16) α = some (d 2 0) := H 2 0
  have d21 : digit (rectData nodes 2 4 8 32) α = some (d 2 1) := H 2 1
  have d22 : digit (rectData nodes 2 4 16 32) α = some (d 2 2) := H 2 2
  have hcode : code nodes α = some (gridCode g) := by
    simp only [code, rects, List.foldl_cons, List.foldl_nil, d00, d01, d02, d10, d11, d12, d20,
      d21, d22, Option.bind_some, Option.map_some, Nat.mul_zero, Nat.zero_add]
    rfl
  refine ⟨t, ht, testBit_foldl_or _ _ _ (List.mem_range.mpr hα) ?_⟩
  rw [hcode]
  simp [codeBit, Nat.one_shiftLeft]

/-! ## The enumerated codes -/

/-- The 584 residue codes produced by the tree enumeration (computed; the certificates below
show that the enumeration produces no others). -/
def allowedCodes : List ℕ := [
  0, 1, 3, 4, 8, 9, 10, 12, 13, 17, 20, 23, 24, 25,
  27, 28, 51, 52, 56, 80, 81, 84, 101, 104, 108, 168, 188, 216,
  224, 225, 233, 243, 251, 252, 260, 270, 324, 351, 364, 459, 467, 468,
  476, 504, 512, 540, 543, 560, 563, 621, 624, 641, 644, 648, 649, 672,
  673, 675, 676, 699, 700, 704, 708, 720, 728, 729, 730, 753, 754, 756,
  757, 768, 769, 780, 781, 785, 809, 897, 953, 1054, 1065, 1081, 1233, 1289,
  1377, 1378, 1401, 1402, 1404, 1405, 1428, 1429, 1433, 1457, 1460, 1484, 1487, 1511,
  1512, 1513, 1515, 1516, 1520, 1521, 1522, 1524, 1525, 1529, 1532, 1535, 1536, 1537,
  1541, 1568, 1676, 1703, 1730, 1784, 1811, 1919, 2000, 2081, 2108, 2132, 2135, 2159,
  2160, 2161, 2184, 2185, 2187, 2190, 2207, 2210, 2243, 2268, 2271, 2278, 2281, 2288,
  2291, 2355, 2375, 2411, 2460, 2467, 2541, 2691, 2727, 2730, 2747, 2750, 2808, 2811,
  2828, 2831, 2859, 2895, 2915, 2916, 2972, 3028, 3033, 3084, 3140, 3163, 3168, 3392,
  3420, 3476, 3588, 3644, 4380, 4400, 4407, 4461, 4481, 4488, 4536, 4537, 4539, 4540,
  4544, 4545, 4546, 4548, 4549, 4553, 4556, 4559, 4560, 4561, 4596, 4623, 4650, 4704,
  4731, 4839, 4920, 4940, 5001, 5021, 5028, 5055, 5076, 5079, 5096, 5099, 5832, 5840,
  5841, 5849, 5867, 5888, 5921, 5948, 6000, 6048, 6049, 6051, 6052, 6056, 6057, 6058,
  6060, 6061, 6065, 6068, 6071, 6072, 6073, 6075, 6083, 6084, 6092, 6110, 6164, 6191,
  6291, 6299, 6300, 6308, 6336, 6344, 6380, 6392, 6461, 6488, 6504, 6515, 6552, 6560,
  6561, 6569, 6570, 6578, 6617, 6673, 6678, 6729, 6777, 6785, 6786, 6794, 6804, 6808,
  6812, 6813, 6817, 6821, 6921, 7020, 7028, 7029, 7037, 7065, 7073, 7121, 7233, 7281,
  7289, 7290, 7346, 7374, 7381, 7458, 7514, 7563, 7570, 7794, 7850, 7934, 7962, 8018,
  8748, 8776, 8787, 8804, 8916, 8972, 9073, 9084, 9252, 9308, 9420, 9448, 9476, 9477,
  9490, 9505, 9533, 9561, 9645, 9701, 9729, 9828, 9841, 9953, 9981, 10037, 10121, 10149,
  10177, 10205, 12393, 12401, 12402, 12410, 12449, 12518, 12561, 12609, 12617, 12618, 12626, 12636,
  12644, 12645, 12653, 12761, 12852, 12856, 12860, 12861, 12865, 12869, 12897, 12905, 12953, 13065,
  13113, 13121, 13140, 13148, 13167, 13221, 13248, 13356, 13364, 13383, 13391, 13410, 13464, 13491,
  13599, 13607, 13608, 13609, 13611, 13612, 13616, 13617, 13618, 13620, 13621, 13625, 13628, 13631,
  13632, 13633, 13680, 13761, 13788, 13815, 13824, 13832, 13833, 13841, 14580, 14583, 14600, 14603,
  14627, 14636, 14661, 14664, 14681, 14684, 14708, 14748, 14768, 14804, 14816, 14843, 14870, 14924,
  14951, 15059, 15084, 15120, 15121, 15123, 15124, 15128, 15129, 15130, 15132, 15133, 15137, 15140,
  15143, 15144, 15145, 15201, 15204, 15221, 15224, 15248, 15252, 15275, 15288, 15308, 16767, 16770,
  16787, 16790, 16823, 16848, 16851, 16868, 16871, 16935, 16955, 16991, 17060, 17141, 17271, 17307,
  17310, 17327, 17330, 17388, 17391, 17398, 17401, 17408, 17411, 17439, 17475, 17495, 17496, 17497,
  17520, 17521, 17523, 17524, 17547, 17548, 17552, 17576, 17601, 17628, 17664, 17720, 17736, 17763,
  17790, 17844, 17871, 17979, 18000, 18056, 18060, 18141, 18144, 18145, 18147, 18148, 18152, 18153,
  18154, 18156, 18157, 18161, 18164, 18167, 18168, 18169, 18171, 18172, 18195, 18196, 18200, 18224,
  18225, 18226, 18249, 18250, 18252, 18253, 18276, 18277, 18281, 18305, 18393, 18449, 18574, 18601,
  18729, 18785, 18873, 18874, 18897, 18898, 18900, 18901, 18912, 18913, 18924, 18925, 18929, 18953,
  18956, 18960, 18972, 18980, 18983, 19007, 19008, 19009, 19032, 19033, 19041, 19061, 19088, 19116,
  19119, 19136, 19139, 19188, 19196, 19215, 19223, 19250, 19304, 19331, 19431, 19439, 19440, 19448,
  19449, 19457, 19500, 19520, 19581, 19601, 19604, 19628, 19631, 19655, 19656, 19657, 19659, 19660,
  19664, 19665, 19666, 19668, 19669, 19673, 19676, 19679, 19680, 19681]

def allowedBits : ℕ := allowedCodes.foldl (fun acc c => acc ||| 1 <<< c) 0

/-- The codes of one root split are among `allowedCodes`. -/
def splitOK (cs : List ℕ) : Bool := (splitCodes cs ||| allowedBits) == allowedBits

open Lean Elab Command in
/-- One kernel certificate per root split, then their conjunction. -/
elab "check_ternary_splits" : command => do
  let splits := children 63
  let splitList := quote splits
  let mut certs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] := #[]
  for (cs, i) in splits.zipIdx do
    let name := mkIdent (Name.mkSimple s!"ternarySplit{i}")
    elabCommand (← `(theorem $name : splitOK $(quote cs) = true := by decide +kernel))
    certs := certs.push (← `(Parser.Tactic.simpLemma| $name:term))
  let finalName := mkIdent `all_splits_ok
  elabCommand (← `(theorem $finalName : ∀ cs ∈ children 63, splitOK cs = true := by
    have splits_checked : children 63 = $splitList := by decide +kernel
    rw [splits_checked]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      $[$certs],*]))

set_option maxRecDepth 100000 in
check_ternary_splits

/-- **Unconditional ternary obstruction.** For every positive sorted additive root grid, the
pattern of residues `v₃ P mod 4 ∈ {0, 2, 3}` of its nine edge products is one of the 584 codes
of `allowedCodes`. No assumption is made on the edge products. -/
theorem gridCode_allowed (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j)
    (hrow : ∀ i, StrictMono (g i)) (hcol : ∀ j, StrictMono fun i => g i j)
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) :
    gridCode g ∈ allowedCodes := by
  obtain ⟨t, ht, hbit⟩ := gridCode_tree g hpos hrow hcol hadd
  rw [trees_succ, if_neg (by decide)] at ht
  obtain ⟨cs, hcs, ht'⟩ := List.mem_flatMap.mp ht
  have h1 : (splitCodes cs).testBit (gridCode g) = true := testBit_foldl_or _ _ _ ht' hbit
  have h2 := all_splits_ok cs hcs
  simp only [splitOK, beq_iff_eq] at h2
  apply mem_of_testBit
  rw [← allowedBits, ← h2, Nat.testBit_or, h1, Bool.true_or]

/-! ## Rectangles with 3-integral slope -/

/-- Digit of rectangle `k = 3 p + q` of a code, first rectangle most significant. -/
def dig (c k : ℕ) : ℕ := c / 3 ^ (8 - k) % 3

/-- A 3 × 3 Boolean pattern of rectangles as a 9-bit mask in the order of `classify`. -/
def mask9 (b : Fin 3 → Fin 3 → Bool) : ℕ :=
  2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (b 0 0).toNat + (b 0 1).toNat) + (b 0 2).toNat) +
    (b 1 0).toNat) + (b 1 1).toNat) + (b 1 2).toNat) + (b 2 0).toNat) + (b 2 1).toNat) +
    (b 2 2).toNat

/-- Rectangle `(p, q)` of a 9-bit mask. -/
def maskPat (m : ℕ) (p q : Fin 3) : Bool := m.testBit (8 - (3 * p + q))

theorem maskPat_mask9_aux : ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool, ∀ p q : Fin 3,
    maskPat (mask9 ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]) p q =
      ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]] p q := by decide +kernel

theorem maskPat_mask9 (b : Fin 3 → Fin 3 → Bool) (p q : Fin 3) : maskPat (mask9 b) p q = b p q := by
  have hb : b = ![![b 0 0, b 0 1, b 0 2], ![b 1 0, b 1 1, b 1 2], ![b 2 0, b 2 1, b 2 2]] := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hb]; exact maskPat_mask9_aux _ _ _ _ _ _ _ _ _ p q

/-- The 124 masks of rectangles with residue 3 occurring in `allowedCodes`. -/
def regularMasks : List ℕ := [
  0, 3, 5, 6, 9, 15, 18, 23, 24, 27, 36, 39, 40, 45, 48, 54, 57, 58, 60, 63,
  65, 71, 72, 75, 77, 78, 89, 105, 113, 119, 120, 126, 130, 135, 144, 147, 149, 150, 154, 170,
  175, 178, 184, 189, 192, 195, 201, 210, 216, 219, 221, 222, 228, 231, 235, 237, 243, 246, 252, 255,
  260, 263, 284, 287, 288, 291, 293, 294, 300, 308, 312, 315, 320, 325, 329, 338, 343, 347, 349, 356,
  360, 363, 365, 366, 373, 374, 378, 383, 384, 390, 393, 399, 402, 411, 414, 420, 429, 430, 432, 435,
  437, 438, 441, 447, 449, 450, 452, 455, 456, 462, 464, 469, 476, 479, 480, 483, 490, 495, 497, 503,
  504, 507, 509, 510]

theorem codes_regular : ∀ c ∈ allowedCodes,
    mask9 (fun p q => decide (dig c (3 * p + q) = 2)) ∈ regularMasks := by decide +kernel

/-- GF(2) determinant of a 3 × 3 Boolean matrix. -/
def detB (M : Fin 3 → Fin 3 → Bool) : Bool :=
  (M 0 0 && M 1 1 && M 2 2) ^^ (M 0 1 && M 1 2 && M 2 0) ^^ (M 0 2 && M 1 0 && M 2 1) ^^
    (M 0 2 && M 1 1 && M 2 0) ^^ (M 0 0 && M 1 2 && M 2 1) ^^ (M 0 1 && M 1 0 && M 2 2)

theorem masks_singular : ∀ m ∈ regularMasks, detB (maskPat m) = false := by decide +kernel

theorem masks_even : ∀ m ∈ regularMasks,
    (Finset.univ.filter fun pq : Fin 3 × Fin 3 => maskPat m pq.1 pq.2 = true).card % 2 = 0 := by
  decide +kernel

theorem masks_two : ∀ m ∈ regularMasks, ∀ p q p' q' : Fin 3, maskPat m p q = true →
    maskPat m p' q' = true → (p, q) ≠ (p', q') →
    (∀ p'' q'', maskPat m p'' q'' = true → (p'' = p ∧ q'' = q) ∨ (p'' = p' ∧ q'' = q')) →
    p = p' ∨ q = q' := by decide +kernel

theorem dig_gridCode (g : Fin 3 → Fin 3 → ℤ) (p q : Fin 3) :
    dig (gridCode g) (3 * p + q) = resDigit (padicValInt 3 (rectangleProduct g p q)) := by
  have hb : ∀ p q, resDigit (padicValInt 3 (rectangleProduct g p q)) ≤ 2 := fun p q => by
    unfold resDigit; split_ifs <;> omega
  have := hb 0 0; have := hb 0 1; have := hb 0 2; have := hb 1 0; have := hb 1 1
  have := hb 1 2; have := hb 2 0; have := hb 2 1; have := hb 2 2
  unfold dig gridCode
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk, Fin.isValue] <;> norm_num <;> omega

/-- The rectangles with `v₃ P ≡ 3 (mod 4)`, equivalently with 3-integral slope. -/
abbrev Regular (g : Fin 3 → Fin 3 → ℤ) (p q : Fin 3) : Prop :=
  padicValInt 3 (rectangleProduct g p q) % 4 = 3

/-- The mask of `Regular` rectangles in the order of `classify`. -/
def regularMask (g : Fin 3 → Fin 3 → ℤ) : ℕ := mask9 fun p q => decide (Regular g p q)

theorem maskPat_regular (g : Fin 3 → Fin 3 → ℤ) (p q : Fin 3) :
    maskPat (regularMask g) p q = decide (Regular g p q) := maskPat_mask9 _ p q

theorem regularMask_eq (g : Fin 3 → Fin 3 → ℤ) :
    regularMask g = mask9 fun p q => decide (dig (gridCode g) (3 * p + q) = 2) := by
  unfold regularMask
  congr 1; funext p q
  rw [dig_gridCode]
  by_cases h3 : padicValInt 3 (rectangleProduct g p q) % 4 = 3 <;>
    by_cases h2 : padicValInt 3 (rectangleProduct g p q) % 4 = 2 <;> simp [Regular, resDigit, h3, h2]

theorem maskPat_regular_eq (g : Fin 3 → Fin 3 → ℤ) :
    maskPat (regularMask g) = fun p q => decide (Regular g p q) :=
  funext fun p => funext fun q => maskPat_regular g p q

section
variable (g : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < g i j) (hrow : ∀ i, StrictMono (g i))
  (hcol : ∀ j, StrictMono fun i => g i j)
  (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
include hpos hrow hcol hadd

/-- **Regular rectangles, unconditionally.** In every positive sorted additive root grid the
rectangles with `v₃ P ≡ 3 (mod 4)` (3-integral slope) form one of the 124 masks of
`regularMasks`, whatever the other residues. -/
theorem regularMask_allowed : regularMask g ∈ regularMasks := by
  rw [regularMask_eq]; exact codes_regular _ (gridCode_allowed g hpos hrow hcol hadd)

/-- The regular rectangles form a singular 0/1 matrix modulo 2. -/
theorem regular_singular : detB (fun p q => decide (Regular g p q)) = false := by
  have h := masks_singular _ (regularMask_allowed g hpos hrow hcol hadd)
  rwa [maskPat_regular_eq] at h

/-- An even number of rectangles are regular (also a consequence of the square product). -/
theorem regular_even :
    (Finset.univ.filter fun pq : Fin 3 × Fin 3 => Regular g pq.1 pq.2).card % 2 = 0 := by
  have h := masks_even _ (regularMask_allowed g hpos hrow hcol hadd)
  rw [maskPat_regular_eq] at h
  simpa only [decide_eq_true_eq] using h

/-- If exactly two rectangles are regular, they share a row pair or a column pair. -/
theorem regular_two (p q p' q' : Fin 3) (h : Regular g p q) (h' : Regular g p' q')
    (hne : (p, q) ≠ (p', q'))
    (honly : ∀ p'' q'', Regular g p'' q'' → (p'' = p ∧ q'' = q) ∨ (p'' = p' ∧ q'' = q')) :
    p = p' ∨ q = q' :=
  masks_two _ (regularMask_allowed g hpos hrow hcol hadd) p q p' q'
    (by simpa [maskPat_regular] using h) (by simpa [maskPat_regular] using h') hne
    (fun p'' q'' h'' => honly p'' q'' (by simpa [maskPat_regular] using h''))

end

end OMA.SemiMagicCubes.ThreeAdicTernary

#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.gridCode_tree
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.all_splits_ok
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.gridCode_allowed
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.regularMask_allowed
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.regular_singular
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.regular_even
#print axioms OMA.SemiMagicCubes.ThreeAdicTernary.regular_two
