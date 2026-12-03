import WholeSquareRootPhaseDimension

/-! A same-phase rectangle or one fixed transversal difference supplies the
second power of a local gap modulus, away from 3. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

open ResearchClaims
open WholeSquareMixedCubicBand (lo hi)

def rectZero (f : Grid (ZMod 3)) (e : Cell) : Prop :=
  f (lo e.1) (lo e.2) + f (hi e.1) (hi e.2) =
    f (lo e.1) (hi e.2) + f (hi e.1) (lo e.2)

private instance (f : Grid (ZMod 3)) (e : Cell) : Decidable (rectZero f e) :=
  inferInstanceAs (Decidable (_ = _))

def rectZeros (f : Grid (ZMod 3)) : Finset Cell :=
  Finset.univ.filter (rectZero f)

def diagonalPhase (f : Grid (ZMod 3)) := f 0 0 + f 1 1 + f 2 2

def rotatedPhase (f : Grid (ZMod 3)) := f 0 1 + f 1 2 + f 2 0

private def center (f : Grid (ZMod 3)) : Grid (ZMod 3) :=
  fun i j => f i j - f i 0 - f 0 j + f 0 0

private def pattern (a b c d : ZMod 3) : Grid (ZMod 3) :=
  ![![0,0,0], ![0,a,b], ![0,c,d]]

private theorem center_pattern (f : Grid (ZMod 3)) :
    center f = pattern (center f 1 1) (center f 1 2) (center f 2 1) (center f 2 2) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [center, pattern]

private theorem center_rect (f : Grid (ZMod 3)) (e : Cell) :
    rectZero (center f) e ↔ rectZero f e := by
  unfold rectZero center
  constructor <;> intro h <;> linear_combination h

private theorem center_transversal (f : Grid (ZMod 3)) :
    diagonalPhase (center f) = rotatedPhase (center f) ↔ diagonalPhase f = rotatedPhase f := by
  unfold diagonalPhase rotatedPhase center
  constructor <;> intro h <;> linear_combination h

private theorem pattern_check : ∀ a b c d : ZMod 3,
    2 ≤ (rectZeros (pattern a b c d)).card ∨
      ((rectZeros (pattern a b c d)).card = 0 ∧
        diagonalPhase (pattern a b c d) = rotatedPhase (pattern a b c d)) := by
  decide +kernel

/-- Every ternary phase pattern supplies at least two same-phase rectangles
or supplies the same fixed pair of transversals, even when it has none. -/
theorem rectangles_or_transversal (f : Grid (ZMod 3)) :
    2 ≤ (rectZeros f).card ∨
      ((rectZeros f).card = 0 ∧ diagonalPhase f = rotatedPhase f) := by
  have eq : rectZeros (center f) = rectZeros f := by
    ext e
    simpa [rectZeros] using center_rect f e
  have h := pattern_check (center f 1 1) (center f 1 2) (center f 2 1) (center f 2 2)
  rw [← center_pattern f, eq, center_transversal] at h
  exact h

theorem rectangle_cube_gap {G A a b c d : ℤ}
    (ha : G ∣ a^3-A) (hb : G ∣ b^3-A) (hc : G ∣ c^3-A) (hd : G ∣ d^3-A)
    (hs : a^3+b^3=c^3+d^3) :
    G^2 ∣ (a*b)^3-(c*d)^3 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨x, hx⟩ := hd
  refine ⟨u*v-w*x, ?_⟩
  have hsum : G*(u+v-w-x)=0 := by
    linear_combination hs - hu - hv + hw + hx
  simp only [mul_pow]
  rw [show a^3 = A+G*u by linarith, show b^3 = A+G*v by linarith,
      show c^3 = A+G*w by linarith, show d^3 = A+G*x by linarith]
  linear_combination A*hsum

theorem transversal_cube_gap {G A a b c d e f : ℤ}
    (ha : G ∣ a^3-A) (hb : G ∣ b^3-A) (hc : G ∣ c^3-A)
    (hd : G ∣ d^3-A) (he : G ∣ e^3-A) (hf : G ∣ f^3-A)
    (hs : a^3+b^3+c^3=d^3+e^3+f^3) :
    G^2 ∣ (a*b*c)^3-(d*e*f)^3 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨x, hx⟩ := hd
  obtain ⟨y, hy⟩ := he
  obtain ⟨z, hz⟩ := hf
  refine ⟨A*(u*v+u*w+v*w-x*y-x*z-y*z) + G*(u*v*w-x*y*z), ?_⟩
  have hsum : G*(u+v+w-x-y-z)=0 := by
    linear_combination hs - hu - hv - hw + hx + hy + hz
  simp only [mul_pow]
  rw [show a^3 = A+G*u by linarith, show b^3 = A+G*v by linarith,
      show c^3 = A+G*w by linarith, show d^3 = A+G*x by linarith,
      show e^3 = A+G*y by linarith, show f^3 = A+G*z by linarith]
  linear_combination A^2*hsum

/-- A same-phase collision spends the square credit on three times the
ordinary product difference, including at the ramified prime. -/
theorem lift_product_gap_ramified {L P Q : ℤ} (hQ : IsCoprime L Q)
    (hphase : L ∣ P-Q) (hcube : L^2 ∣ P^3-Q^3) :
    L^2 ∣ 3*(P-Q) := by
  obtain ⟨n, hn⟩ := hphase
  have hP : IsCoprime L P := by
    obtain ⟨a,b,eq⟩ := hQ
    exact ⟨a-b*n, b, by linear_combination eq + b*hn⟩
  have hd : L^2 ∣ (P-Q)^3 := ⟨L*n^3, by rw [hn]; ring⟩
  have h := dvd_sub hcube hd
  rw [show P^3-Q^3-(P-Q)^3 = (3*(P-Q))*(P*Q) by ring] at h
  exact ((hP.mul_right hQ).pow_left (m := 2)).dvd_of_dvd_mul_right h

/-- At modulus prime to 3, the entire square credit goes into the difference. -/
theorem lift_product_gap {L P Q : ℤ} (h3 : IsCoprime L 3) (hQ : IsCoprime L Q)
    (hphase : L ∣ P-Q) (hcube : L^2 ∣ P^3-Q^3) :
    L^2 ∣ P-Q :=
  (h3.pow_left (m := 2)).dvd_of_dvd_mul_left (lift_product_gap_ramified hQ hphase hcube)

def diagonalProduct (g : Grid ℤ) := g 0 0 * g 1 1 * g 2 2

def rotatedProduct (g : Grid ℤ) := g 0 1 * g 1 2 * g 2 0

private theorem ordered_rectangle {a b c d : ℤ} (hab : a < b) (hac : a < c)
    (h : a^3+d^3=b^3+c^3) :
    a*d < b*c := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  apply (mono.lt_iff_lt).mp
  have eq : (b*c)^3-(a*d)^3 = (b^3-a^3)*(c^3-a^3) := by
    simp only [mul_pow]
    linear_combination -a^3*h
  rw [← sub_pos, eq]
  exact mul_pos (sub_pos.mpr (mono hab)) (sub_pos.mpr (mono hac))

private theorem cube_rect {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    g i j^3+g k l^3=g i l^3+g k j^3 := by
  linarith only [hg.2.2.2.2 i j, hg.2.2.2.2 i l, hg.2.2.2.2 k j, hg.2.2.2.2 k l]

/-- The diagonal and its cyclic rotation give a fixed nonzero integer difference
for every positive sorted grid. -/
theorem transversal_strict {g : Grid ℤ} (hg : SortedRootGrid g) :
    diagonalProduct g < rotatedProduct g := by
  have a := ordered_rectangle (hg.2.2.1 0 (by decide : (0 : Fin 3) < 1))
    (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1)) (cube_rect hg 0 1 0 1)
  have b := ordered_rectangle (hg.2.2.1 1 (by decide : (0 : Fin 3) < 2))
    (hg.2.2.2.1 0 (by decide : (1 : Fin 3) < 2)) (cube_rect hg 1 2 0 2)
  calc
    diagonalProduct g < g 0 1 * g 1 0 * g 2 2 := mul_lt_mul_of_pos_right a (hg.2.1 2 2)
    _ < rotatedProduct g := by
      simpa only [rotatedProduct, mul_assoc] using mul_lt_mul_of_pos_left b (hg.2.1 0 1)

open WholeSquarePrimitiveFiniteness
open WholeSquareRectangleDefectShape (gapGcd)

/-- If a common modulus prime to 3 agrees on the fixed transversals, its square
divides their strictly positive ordinary product difference. -/
theorem transversal_square_credit {g : Grid ℤ} (hg : g ∈ candidates) {L : ℕ}
    (hL : (L : ℤ) ∣ gapGcd g) (h3 : IsCoprime (L : ℤ) 3)
    (hphase : (diagonalProduct g : ZMod L) = (rotatedProduct g : ZMod L)) :
    (L : ℤ)^2 ∣ rotatedProduct g - diagonalProduct g := by
  have offs (i j : Fin 3) : (L : ℤ) ∣ g i j^3-g 0 0^3 := by
    apply dvd_neg.mp
    rw [neg_sub]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp
    simpa only [Int.cast_pow] using common_cube hg.1 hL i j
  have t := transversal_cube_gap (offs 0 1) (offs 1 2) (offs 2 0) (offs 0 0) (offs 1 1)
    (offs 2 2) (by
      linarith only [hg.1.2.2.2.2 0 1, hg.1.2.2.2.2 1 2, hg.1.2.2.2.2 2 0,
        hg.1.2.2.2.2 1 1, hg.1.2.2.2.2 2 2])
  apply lift_product_gap h3 ?_ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hphase) t
  exact ((root_coprime hg hL 0 0).mul_right (root_coprime hg hL 1 1)).mul_right
    (root_coprime hg hL 2 2)


private def binaryCode : Grid ℕ := ![![0,1,2], ![3,4,5], ![6,8,10]]

private def digit (i : Cell) (k : Fin 4) : Fin 2 :=
  ⟨binaryCode i.1 i.2 / 2^k.val % 2, Nat.mod_lt _ (by decide)⟩

def binaryPhase (i : Cell) (k : Fin 4) : ZMod 3 := (digit i k).val

def binaryRoot (i : Cell) : ℕ :=
  ∏ k : Fin 4, (![2,3,7,43] : Fin 4 → ℕ) k ^ (digit i k).val

/-- Rank four supports a product-reflecting control with no rectangle collision. -/
theorem binary_reflects (i j k l : Cell)
    (h : binaryPhase i + binaryPhase j = binaryPhase k + binaryPhase l) :
    binaryRoot i * binaryRoot j = binaryRoot k * binaryRoot l := by
  have check : ∀ a b c d : Fin 2, (a.val : ZMod 3)+b.val=(c.val : ZMod 3)+d.val →
      a.val+b.val=c.val+d.val := by decide +kernel
  simp only [binaryRoot, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  have eq := check (digit i t) (digit j t) (digit k t) (digit l t) (congrFun h t)
  rw [← pow_add, ← pow_add, eq]

theorem binary_rectangle_free : ∀ e : Cell,
    binaryPhase (lo e.1, lo e.2) + binaryPhase (hi e.1, hi e.2) ≠
    binaryPhase (lo e.1, hi e.2) + binaryPhase (hi e.1, lo e.2) := by
  decide +kernel

theorem binary_has_basis :
    binaryPhase (0,0) = 0 ∧
    ∀ k : Fin 4, ∃ i : Cell, binaryPhase i = Pi.single k 1 := by
  decide +kernel

#print axioms binary_reflects
#print axioms binary_rectangle_free
#print axioms binary_has_basis

#print axioms transversal_strict
#print axioms transversal_square_credit

#print axioms rectangles_or_transversal
#print axioms rectangle_cube_gap
#print axioms transversal_cube_gap
#print axioms lift_product_gap_ramified
#print axioms lift_product_gap

end OMA.SemiMagicCubes.WholeSquareRootPhaseDimension

