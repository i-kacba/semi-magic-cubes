import WholeSquareDeterminantCount

/-! Simultaneous axial and diagonal label incidence before marked closure. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityJointLabels

open ResearchClaims AxialSearch
open WholeSquareDeterminantCount (Box Rectangle anchor horizontal vertical
  farHorizontal farVertical)

abbrev Values := Fin 3 → Fin 3 → ℤ

def Additive (x : Values) : Prop :=
  ∀ i j, x i j + x 0 0 = x i 0 + x 0 j

def level (x : Values) : ℤ := x 0 0 + x 1 1 + x 2 2

def sumLabel (x : Values) (i j : Fin 3) : ℤ := level x - x i j

theorem label_additive (x : Values) (hx : Additive x) :
    Additive (sumLabel x) := by
  intro i j
  unfold sumLabel
  linarith only [hx i j]

theorem axial_from_sum (x : Values) (i j k l : Fin 3) :
    sumLabel x i j - sumLabel x k j = x k j - x i j ∧
    sumLabel x i j - sumLabel x i l = x i l - x i j := by
  unfold sumLabel
  constructor <;> ring

/-- Each gap triple determines the three sum labels on its strip by pair addition. -/
theorem strip_labels (x : Values) (hx : Additive x) (j : Fin 3) :
    sumLabel x 2 j =
      ∑ k : Fin 3, x 0 k - x 0 j + (x 1 0 - x 0 0) := by
  fin_cases j <;> simp [sumLabel, level, Fin.sum_univ_three] <;>
    linarith only [hx 0 0, hx 1 1, hx 2 0, hx 2 1, hx 2 2]

/-- The diagonal sums retain the raw data of the cube values, up to scale. -/
theorem sum_label_inverse (x : Values) (i j : Fin 3) :
    2 * x i j =
      sumLabel x 0 0 + sumLabel x 1 1 + sumLabel x 2 2 - 2 * sumLabel x i j := by
  unfold sumLabel level
  ring

theorem collision_rebucket (a b c d : ℤ) :
    a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3 ↔ b ^ 3 - a ^ 3 = d ^ 3 - c ^ 3 := by
  constructor <;> intro h <;> linarith only [h]


/-- The sorted sum record yields two different strictly positive axis records. -/
theorem positive_rebucket {a b c d : ℤ} (ab : a < b) (bc : b < c) (cd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    0 < b ^ 3 - a ^ 3 ∧ b ^ 3 - a ^ 3 < c ^ 3 - a ^ 3 ∧
    b ^ 3 - a ^ 3 = d ^ 3 - c ^ 3 ∧ c ^ 3 - a ^ 3 = d ^ 3 - b ^ 3 ∧
    d ^ 3 - a ^ 3 ≠ c ^ 3 - b ^ 3 := by
  have mono : StrictMono (fun x : ℤ => x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have hab := mono ab
  have hbc := mono bc
  have hcd := mono cd
  exact ⟨by linarith only [hab], by linarith only [hbc], (collision_rebucket ..).mp h,
    by linarith only [h], by linarith only [hab, hcd]⟩

/-- Order an equal-gap record by its smaller start to recover the unique extreme sum. -/
theorem ordered_gap_to_sum {a b c d : ℤ} (ac : a < c)
    (h : b ^ 3 - a ^ 3 = d ^ 3 - c ^ 3) :
    b < d ∧ a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3 := by
  have mono : StrictMono (fun x : ℤ => x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have hac := mono ac
  exact ⟨mono.lt_iff_lt.mp (by linarith only [h, hac]), (collision_rebucket ..).mpr h⟩

/-- The same ordered strict collision records underlie the two factorial moments. -/
def collisionEquiv (B : ℤ) :
    {r : Rectangle // (∀ i j, 0 < r i j ∧ r i j ≤ B) ∧ r.Injective2 ∧
      (r 0 0)^3 + (r 1 1)^3 = (r 0 1)^3 + (r 1 0)^3} ≃
    {r : Rectangle // (∀ i j, 0 < r i j ∧ r i j ≤ B) ∧ r.Injective2 ∧
      (r 0 1)^3 - (r 0 0)^3 = (r 1 1)^3 - (r 1 0)^3} where
  toFun r := ⟨r.val, r.property.1, r.property.2.1, (collision_rebucket ..).mp r.property.2.2⟩
  invFun r := ⟨r.val, r.property.1, r.property.2.1, (collision_rebucket ..).mpr r.property.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Known representation and common partner condition for the four hole-incident rectangles. -/
theorem hole_square (x : Values) (hx : Additive x) (i j : Fin 3) :
    x i 2 + x 2 j = x i j + x 2 2 := by
  linarith only [hx i j, hx i 2, hx 2 j, hx 2 2]

theorem hole_marked_iff (x : Values) (hx : Additive x) (i j : Fin 3) (y : ℤ) :
    x i 2 + x 2 j = x i j + y ^ 3 ↔ y ^ 3 = x 2 2 := by
  rw [hole_square x hx i j]
  constructor <;> intro h <;> omega

/-- Four probe sums reuse two lists of known cubes in an additive rectangle. -/
theorem hole_probes (x : Values) :
    let t := fun (i j : Fin 2) => x (Fin.castLE (by decide : 2 ≤ 3) i) 2 +
      x 2 (Fin.castLE (by decide : 2 ≤ 3) j)
    t 0 0 + t 1 1 = t 0 1 + t 1 0 := by
  dsimp
  ring


/-- The arithmetic content read is exact at any integral closure. -/
theorem hole_content_iff (c y : ℤ) :
    c ^ 3 ∣ y ^ 3 ↔ c ∣ y := Int.pow_dvd_pow_iff (by decide : (3 : ℕ) ≠ 0)

/-- Each of the four sum probes of a full grid has two disjoint bounded
representations. The second uses the known mark and the common hole. -/
theorem probes_pass (B : ℕ) (G : Box B) (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) :
    ∃ r ∈ WholeSquareDeterminantCount.RectangleBox B,
      (r 0 1)^3 + (r 1 0)^3 = (G.val i 2)^3 + (G.val 2 j)^3 := by
  let row : Fin 2 → Fin 3 := ![i, 2]
  let col : Fin 2 → Fin 3 := ![j, 2]
  let r : Rectangle := fun a b => G.val (row a) (col b)
  have hg := G.property.1
  have rowI : Function.Injective row := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [row, eq_comm]
  have colI : Function.Injective col := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [col, eq_comm]
  refine ⟨r, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro a b
    refine ⟨hg.2.1 _ _, le_trans ?_ G.property.2⟩
    exact ((hg.2.2.1 _).monotone (Fin.le_last (col b))).trans
      ((hg.2.2.2.1 _).monotone (Fin.le_last (row a)))
  · intro a c b d e
    have h := hg.1 e
    exact ⟨rowI h.1, colI h.2⟩
  · change (G.val i j)^3 + (G.val 2 2)^3 = (G.val i 2)^3 + (G.val 2 j)^3
    rw [add_comm ((G.val i 2)^3)]
    exact rectangle hg i 2 j 2


/-- Four exterior endpoints and one anchor step determine the full grid.
The exterior difference gaps are read before any hole condition is used. -/
theorem exterior_reconstruct {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (e02 : g 0 2 = h 0 2) (e12 : g 1 2 = h 1 2)
    (e20 : g 2 0 = h 2 0) (e21 : g 2 1 = h 2 1)
    (steps : g 0 1 - g 0 0 = h 0 1 - h 0 0) : g = h := by
  have farH : farHorizontal g = farHorizontal h := by simp [farHorizontal, e20, e21]
  have farV : farVertical g = farVertical h := by simp [farVertical, e02, e12]
  have pg := WholeSquareDeterminantCount.far_gaps hg
  have ph := WholeSquareDeterminantCount.far_gaps hh
  have sameH : horizontal (anchor g) = horizontal (anchor h) := by
    rw [← pg.1, ← ph.1, e20, e21]
  have sameV : vertical (anchor g) = vertical (anchor h) := by
    rw [← pg.2, ← ph.2, e02, e12]
  have stepP : 0 < g 0 1 - g 0 0 := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have delta : g 0 1 ^ 3 - g 0 0 ^ 3 = h 0 1 ^ 3 - h 0 0 ^ 3 := sameH
  have e00 := (WholeSquareSumsetAmplification.gap_step_injective
    (hg.2.1 0 0) (hh.2.1 0 0) stepP
    (by
      have gstep : g 0 0 + (g 0 1 - g 0 0) = g 0 1 := by omega
      have hstep : h 0 0 + (g 0 1 - g 0 0) = h 0 1 := by omega
      rw [gstep, hstep]
      exact delta)).2
  have e01 : g 0 1 = h 0 1 := by omega
  have mono : StrictMono (fun x : ℤ => x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have e10 : g 1 0 = h 1 0 := by
    apply mono.injective
    change g 1 0 ^ 3 - g 0 0 ^ 3 = h 1 0 ^ 3 - h 0 0 ^ 3 at sameV
    rw [e00] at sameV
    linarith only [sameV]
  have e11 : g 1 1 = h 1 1 := by
    apply mono.injective
    have gh := hg.2.2.2.2 1 1
    rw [e00, e01, e10] at gh
    linarith only [gh, hh.2.2.2.2 1 1]
  apply WholeSquareDeterminantCount.reconstruct hg hh _ farH farV
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- An arbitrary anchor cover may be used for
a specified residual predicate. The two far step labels retain multiplicity. -/
theorem residual_card (B : ℕ) (P : Box B → Prop) (R : Finset Rectangle)
    (cover : ∀ G : Box B, P G → anchor G.val ∈ R)
    (W : ℕ)
    (weight : ∀ r ∈ R, (horizontal r).toNat.divisors.card *
      (vertical r).toNat.divisors.card ≤ W) :
    Nat.card {G : Box B // P G} ≤ R.card * W := by
  classical
  let C := Σ r : ↥R, ↥((horizontal r.val).toNat.divisors) × ↥((vertical r.val).toNat.divisors)
  let encode : {G : Box B // P G} → C := fun G => ⟨
    ⟨anchor G.val.val, cover G.val G.property⟩,
    ⟨⟨(farHorizontal G.val.val).toNat, by
      have h := WholeSquareDeterminantCount.far_gaps G.val.property.1
      have b := G.val.property.1.2.2.1 2 (by decide : (0 : Fin 3) < 1)
      have e : farHorizontal G.val.val > 0 := sub_pos.mpr b
      have hp : horizontal (anchor G.val.val) > 0 := by
        rw [← h.1]
        exact sub_pos.mpr (Odd.strictMono_pow (by decide : Odd 3) b)
      apply Nat.mem_divisors.mpr
      change (farHorizontal G.val.val).toNat ∣ (horizontal (anchor G.val.val)).toNat ∧
        (horizontal (anchor G.val.val)).toNat ≠ 0
      refine ⟨?_, by omega⟩
      have hdiv : farHorizontal G.val.val ∣ horizontal (anchor G.val.val) := by
        rw [← h.1]
        unfold farHorizontal
        refine ⟨G.val.val 2 1 ^ 2 + G.val.val 2 1 * G.val.val 2 0 + G.val.val 2 0 ^ 2, ?_⟩
        ring
      have dt : ((farHorizontal G.val.val).toNat : ℤ) ∣
          ((horizontal (anchor G.val.val)).toNat : ℤ) := by
        rwa [Int.toNat_of_nonneg e.le, Int.toNat_of_nonneg hp.le]
      exact_mod_cast dt⟩,
     ⟨(farVertical G.val.val).toNat, by
      have h := WholeSquareDeterminantCount.far_gaps G.val.property.1
      have b := G.val.property.1.2.2.2.1 2 (by decide : (0 : Fin 3) < 1)
      have e : farVertical G.val.val > 0 := sub_pos.mpr b
      have hp : vertical (anchor G.val.val) > 0 := by
        rw [← h.2]
        exact sub_pos.mpr (Odd.strictMono_pow (by decide : Odd 3) b)
      apply Nat.mem_divisors.mpr
      change (farVertical G.val.val).toNat ∣ (vertical (anchor G.val.val)).toNat ∧
        (vertical (anchor G.val.val)).toNat ≠ 0
      refine ⟨?_, by omega⟩
      have hdiv : farVertical G.val.val ∣ vertical (anchor G.val.val) := by
        rw [← h.2]
        unfold farVertical
        refine ⟨G.val.val 1 2 ^ 2 + G.val.val 1 2 * G.val.val 0 2 + G.val.val 0 2 ^ 2, ?_⟩
        ring
      have dt : ((farVertical G.val.val).toNat : ℤ) ∣
          ((vertical (anchor G.val.val)).toNat : ℤ) := by
        rwa [Int.toNat_of_nonneg e.le, Int.toNat_of_nonneg hp.le]
      exact_mod_cast dt⟩⟩⟩
  have inj : Function.Injective encode := by
    intro G H eq
    have same := congrArg (fun z : C => z.1.val) eq
    have eh := congrArg (fun z : C => z.2.1.val) eq
    have ev := congrArg (fun z : C => z.2.2.val) eq
    change (farHorizontal G.val.val).toNat = (farHorizontal H.val.val).toNat at eh
    change (farVertical G.val.val).toNat = (farVertical H.val.val).toNat at ev
    have hG : 0 < farHorizontal G.val.val :=
      sub_pos.mpr (G.val.property.1.2.2.1 2 (by decide))
    have hH : 0 < farHorizontal H.val.val :=
      sub_pos.mpr (H.val.property.1.2.2.1 2 (by decide))
    have vG : 0 < farVertical G.val.val :=
      sub_pos.mpr (G.val.property.1.2.2.2.1 2 (by decide))
    have vH : 0 < farVertical H.val.val :=
      sub_pos.mpr (H.val.property.1.2.2.2.1 2 (by decide))
    exact Subtype.ext (Subtype.ext
      (WholeSquareDeterminantCount.reconstruct G.val.property.1 H.val.property.1 same (by omega) (by omega)))
  calc
    Nat.card {G : Box B // P G} ≤ Nat.card C := Nat.card_le_card_of_injective encode inj
    _ = ∑ r ∈ R, (horizontal r).toNat.divisors.card * (vertical r).toNat.divisors.card := by
      change Nat.card (Σ r : ↥R, ↥((horizontal r.val).toNat.divisors) ×
        ↥((vertical r.val).toNat.divisors)) = _
      rw [Nat.card_sigma]
      simp only [Nat.card_prod, Nat.card_eq_finsetCard]
      exact Finset.sum_coe_sort R (fun r =>
        (horizontal r).toNat.divisors.card * (vertical r).toNat.divisors.card)
    _ ≤ R.card * W := by
      simpa using Finset.sum_le_sum weight

/-- The uncentered ordered representation moment contains at least B² diagonal records. -/
theorem diagonal_floor (B : ℕ) :
    B ^ 2 ≤ Nat.card {p : (Fin B × Fin B) × (Fin B × Fin B) //
      ((p.1.1.val : ℤ) + 1)^3 + ((p.1.2.val : ℤ) + 1)^3 =
      ((p.2.1.val : ℤ) + 1)^3 + ((p.2.2.val : ℤ) + 1)^3} := by
  have h := Nat.card_le_card_of_injective
    (f := fun p : Fin B × Fin B => (⟨(p, p), rfl⟩ :
      {p : (Fin B × Fin B) × (Fin B × Fin B) //
        ((p.1.1.val : ℤ) + 1)^3 + ((p.1.2.val : ℤ) + 1)^3 =
        ((p.2.1.val : ℤ) + 1)^3 + ((p.2.2.val : ℤ) + 1)^3}))
    (fun _ _ h => congrArg (fun p => p.val.1) h)
  simpa [Nat.card_prod, pow_two] using h


/-- The linear value chart before adjoining any of its nine cell radicals. -/
def gridChart (u : Fin 5 → ℤ) : Values :=
  fun i j => u 0 + (![0, u 1, u 2] : Fin 3 → ℤ) i + (![0, u 3, u 4] : Fin 3 → ℤ) j

def linearReading (u : Fin 5 → ℤ) (i : Fin 24) : ℤ :=
  if h : i.val < 9 then gridChart u ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩
  else if h' : i.val < 18 then
    sumLabel (gridChart u) ⟨(i.val - 9) / 3, by omega⟩ ⟨(i.val - 9) % 3, by omega⟩
  else (![u 1, u 2, u 2 - u 1, u 3, u 4, u 4 - u 3] : Fin 6 → ℤ) ⟨i.val - 18, by omega⟩

def basis (a : Fin 5) : Fin 5 → ℤ := fun b => if a = b then 1 else 0

def coefficient (i : Fin 24) (a : Fin 5) : ℤ := linearReading (basis a) i

theorem reading_linear (u : Fin 5 → ℤ) (i : Fin 24) :
    linearReading u i = ∑ a : Fin 5, coefficient i a * u a := by
  fin_cases i <;>
    simp [linearReading, coefficient, basis, gridChart, sumLabel, level, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- All 24 hyperplanes (cells, sums, and gaps) are distinct projectively. -/
theorem private_orders_input :
    ∀ i j : Fin 24, i ≠ j →
      ∃ a b : Fin 5, coefficient i a * coefficient j b ≠ coefficient i b * coefficient j a := by
  decide +kernel

#print axioms label_additive
#print axioms axial_from_sum
#print axioms strip_labels
#print axioms sum_label_inverse
#print axioms collisionEquiv
#print axioms positive_rebucket
#print axioms ordered_gap_to_sum
#print axioms hole_marked_iff
#print axioms hole_probes
#print axioms hole_content_iff
#print axioms probes_pass
#print axioms exterior_reconstruct
#print axioms residual_card
#print axioms diagonal_floor
#print axioms reading_linear
#print axioms private_orders_input

end OMA.SemiMagicCubes.WholeSquareRarityJointLabels
