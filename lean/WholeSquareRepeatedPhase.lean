import WholeSquareSplitPhaseHeight

/-! Cross-minor credit for repeated split phases and a shared norm product. -/
namespace OMA.SemiMagicCubes.WholeSquareRepeatedPhase

open ResearchClaims WholeSquareSplitPhase WholeSquareMixedResidualHeight
open WholeSquareRectangleContent (blockPair blockPair_ne)
open MixedGapObstruction (quad)
open scoped BigOperators

def crossMinor (g : Grid ℤ) (r s : Fin 3) : ℤ :=
  let (i,k) := indexPair r
  let (j,l) := indexPair s
  g i l * g k j - g i j * g k l

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

private theorem vertical_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = g (indexPair r).2 j^3-g (indexPair r).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]

private theorem transport {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {x y : ℤ} {n : ℕ} (ux : (x : ZMod p) ≠ 0) (same : (x : ZMod p) = (y : ZMod p))
    (cube : (p : ℤ)^n ∣ y^3-x^3) : (p : ℤ)^n ∣ y-x := by
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d)
  have un : ¬ (p : ℤ) ∣ quad x y := by
    intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    unfold quad at z
    push_cast at z
    rw [← same] at z
    apply mul_ne_zero three (pow_ne_zero 2 ux)
    linear_combination z
  have cop := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr un
  apply cop.pow_left.dvd_of_dvd_mul_right
  rwa [show (y-x)*quad x y = y^3-x^3 by unfold quad; ring]

/-- Equal phases lift the full row-gap power to the cross minor. This works
with either a nontrivial or a trivial common phase. -/
theorem equal_phase_dvd {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {g : Grid ℤ}
    (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) (r s : Fin 3)
    (eq : ratio p g r (indexPair s).1 = ratio p g r (indexPair s).2) :
    (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ crossMinor g r s := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  let x := g i j * g k l
  let y := g i l * g k j
  have nz (a b : Fin 3) : (g a b : ZMod p) ≠ 0 :=
    fun h => hu a b ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have ux : (x : ZMod p) ≠ 0 := by
    dsimp [x]
    rw [Int.cast_mul]
    exact mul_ne_zero (nz _ _) (nz _ _)
  have same : (x : ZMod p) = (y : ZMod p) := by
    change (g k j : ZMod p) / g i j = (g k l : ZMod p) / g i l at eq
    have e := (div_eq_div_iff (nz i j) (nz i l)).mp eq
    simp only [x,y,Int.cast_mul]
    simpa only [mul_comm] using e.symm
  have ident : y^3-x^3 = SixGaps.gap g r*(g i l^3-g i j^3) := by
    dsimp [x,y]
    linear_combination g i l^3 * (vertical_gap hg r j).symm -
      g i j^3 * (vertical_gap hg r l).symm
  have d : (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ y^3-x^3 := by
    rw [ident]
    exact dvd_mul_of_dvd_left (padicValInt_dvd _) _
  change _ ∣ y-x
  exact transport hp3 ux same d

/-- The two axial gaps multiply to the minor times its exact quadratic quotient. -/
theorem cross_identity {g : Grid ℤ} (hg : SortedRootGrid g) (r s : Fin 3) :
    let (i,k) := indexPair r
    let (j,l) := indexPair s
    crossMinor g r s * quad (g i j * g k l) (g i l * g k j) =
      SixGaps.gap g r * SixGaps.gap (SixGaps.transpose g) s := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  change (g i l*g k j-g i j*g k l)*quad (g i j*g k l) (g i l*g k j) =
    SixGaps.gap g r * (g 0 l^3-g 0 j^3)
  unfold quad
  linear_combination (g i l^3 - g i j^3) * (vertical_gap hg r j).symm -
    g i j^3 * (AxialSearch.rectangle hg i k j l) +
    SixGaps.gap g r * (AxialSearch.rectangle hg 0 i j l)

theorem cross_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (r s : Fin 3) :
    let (i,k) := indexPair r
    let (j,l) := indexPair s
    let G := SixGaps.gap g r
    let H := SixGaps.gap (SixGaps.transpose g) s
    let M := crossMinor g r s
    0 < M ∧ M^3 < G*H ∧ 3*(g i j*g k l)^2*M < G*H := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  let M := crossMinor g r s
  let x := g i j*g k l
  let y := g i l*g k j
  let G := SixGaps.gap g r
  let H := SixGaps.gap (SixGaps.transpose g) s
  have hor : H = g i l^3-g i j^3 := by
    change g 0 l^3-g 0 j^3 = g i l^3-g i j^3
    linarith only [AxialSearch.rectangle hg 0 i j l]
  have gv : G = g k j^3-g i j^3 := vertical_gap hg r j
  obtain ⟨mp, cube⟩ := WholeSquareUniformGap.minor (a := g i j) (b := g i l)
    (c := g k j) (d := g k l) (hg.2.1 i j) (hg.2.1 k l)
    (hg.2.2.1 i (pair_order s)) (hg.2.2.2.1 j (pair_order r))
    (by linarith only [AxialSearch.rectangle hg i k j l])
  change 0 < M at mp
  change M^3 < (g i l^3-g i j^3)*(g k j^3-g i j^3) at cube
  change 0 < M ∧ M^3 < G*H ∧ 3*x^2*M < G*H
  refine ⟨mp, ?_, ?_⟩
  · rw [hor, gv, mul_comm]
    exact cube
  · have xp : 0 < x := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    have d : 0 < y-x := mp
    have q : 3*x^2 < quad x y := by
      unfold quad
      nlinarith only [mul_pos (show 0 < 2*x+y by linarith) d]
    have id : M*quad x y = G*H := cross_identity hg r s
    rw [← id, mul_comm M]
    exact mul_lt_mul_of_pos_right q mp

/-- Exactly one ordinary step is divisible by the colliding prime. -/
structure OneTrivial (p : ℕ) (g : Grid ℤ) (r c : Fin 3) : Prop where
  collision : SingleRowCollision p g r
  trivial : (p : ℤ) ∣ verticalStep g r c
  others : ∀ j ≠ c, ¬ (p : ℤ) ∣ verticalStep g r j

def repeatedContent (g : Grid ℤ) (r c : Fin 3) : ℤ :=
  Int.gcd (distinctContent g r c) (crossMinor g r (blockPair c))

private theorem single_depth {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : Fin 3} (h : SingleRowCollision p g r) {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) :
    padicValInt p N ≤ padicValInt p (SixGaps.gap g r) := by
  have v : padicValInt p (SixGaps.gapProduct g) = padicValInt p (SixGaps.gap g r) := by
    rw [ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single r]
    · simp only [fun s => padicValInt.eq_zero_of_not_dvd (h.2.2 s), Finset.sum_const_zero, add_zero]
    · intro s _ hs
      exact padicValInt.eq_zero_of_not_dvd (h.2.1 s hs)
    · simp
  rw [← v]
  exact ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd N).trans hN)).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'

theorem no_trivial_has_equal_pair {p : ℕ} [Fact p.Prime] {g : Grid ℤ}
    (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) (r : Fin 3)
    (hr : SingleRowCollision p g r) (hn : ∀ j, ¬ (p : ℤ) ∣ verticalStep g r j) :
    ∃ s, ratio p g r (indexPair s).1 = ratio p g r (indexPair s).2 := by
  by_contra! none
  have cover : ∀ j l : Fin 3, j ≠ l →
      ∃ s, indexPair s = (j,l) ∨ indexPair s = (l,j) := by decide
  have inj : Function.Injective (ratio p g r) := by
    intro j l e
    by_contra h
    obtain ⟨s,hs | hs⟩ := cover j l h
    · apply none s
      simpa only [hs] using e
    · apply none s
      simpa only [hs] using e.symm
  obtain ⟨j,hj⟩ := distinct_has_trivial hg r hr.1 hu inj
  exact hn j hj

/-- Every chosen prime can use its own pair of row and column labels.
The same cross-minor product works with and without a trivial phase. -/
theorem equal_pair_aggregate {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ) (E : Finset (Fin 3 × Fin 3))
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (he : ∀ p (h : p ∈ S), ∃ t ∈ E, SingleRowCollision p g t.1 ∧
      @ratio p ⟨hp p h⟩ g t.1 (indexPair t.2).1 =
        @ratio p ⟨hp p h⟩ g t.1 (indexPair t.2).2) :
    selectedPart N S ∣ ∏ t ∈ E, crossMinor g t.1 t.2 := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨t,ht,hr,eq⟩ := he p h
  have p3 : p ≠ 3 := by have := hs p h; omega
  exact (pow_dvd_pow (p : ℤ) (single_depth hg hr hN)).trans
    ((equal_phase_dvd p3 hg (hu p h) t.1 t.2 eq).trans (Finset.dvd_prod_of_mem _ ht))

private theorem shared_dvd {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {g : Grid ℤ}
    (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) {r c : Fin 3}
    (h : OneTrivial p g r c) :
    (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ distinctContent g r c := by
  have n₁ : c+1 ≠ c := by fin_cases c <;> decide
  have n₂ : c+2 ≠ c := by fin_cases c <;> decide
  exact Int.dvd_coe_gcd (gap_power_dvd_step hp3 hg r c (hu _ _) h.trivial)
    (Int.dvd_coe_gcd (gap_power_dvd_norm hg r _ (h.others _ n₁))
      (gap_power_dvd_norm hg r _ (h.others _ n₂)))

theorem one_trivial_aggregate {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hs : ∀ p ∈ S, p % 3 = 1) (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (he : ∀ p ∈ S, ∃ r c, OneTrivial p g r c) :
    selectedPart N S ∣ ∏ r, ∏ c, distinctContent g r c := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨r,c,hc⟩ := he p h
  have p3 : p ≠ 3 := by have := hs p h; omega
  have d := (pow_dvd_pow (p : ℤ) (single_depth hg hc.collision hN)).trans
    (shared_dvd p3 hg (hu p h) hc)
  exact d.trans ((Finset.dvd_prod_of_mem (distinctContent g r) (Finset.mem_univ c)).trans
    (Finset.dvd_prod_of_mem (fun r => ∏ c, distinctContent g r c) (Finset.mem_univ r)))

theorem repeated_aggregate {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hs : ∀ p ∈ S, p % 3 = 1) (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (he : ∀ p (h : p ∈ S), ∃ r c, OneTrivial p g r c ∧
      @ratio p ⟨hp p h⟩ g r (indexPair (blockPair c)).1 =
        @ratio p ⟨hp p h⟩ g r (indexPair (blockPair c)).2) :
    selectedPart N S ∣ ∏ r, ∏ c, repeatedContent g r c := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨r,c,hc,eq⟩ := he p h
  have p3 : p ≠ 3 := by have := hs p h; omega
  have d : (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ repeatedContent g r c :=
    Int.dvd_coe_gcd (shared_dvd p3 hg (hu p h) hc)
      (equal_phase_dvd p3 hg (hu p h) r (blockPair c) eq)
  exact (pow_dvd_pow (p : ℤ) (single_depth hg hc.collision hN)).trans
    (d.trans ((Finset.dvd_prod_of_mem (repeatedContent g r) (Finset.mem_univ c)).trans
      (Finset.dvd_prod_of_mem (fun r => ∏ c, repeatedContent g r c) (Finset.mem_univ r))))

def allNorms (g : Grid ℤ) : ℤ := ∏ r : Fin 3, ∏ j : Fin 3, rowNorm g r j

private theorem all_norms_dvd {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) :
    (NoTrivial p g → (p : ℤ)^(padicValInt p N * 3) ∣ allNorms g) ∧
      ((∃ r c, OneTrivial p g r c) → (p : ℤ)^(padicValInt p N * 2) ∣ allNorms g) := by
  have edge {r : Fin 3} (h : SingleRowCollision p g r) {j : Fin 3}
      (hn : ¬ (p : ℤ) ∣ verticalStep g r j) :
      (p : ℤ)^padicValInt p N ∣ rowNorm g r j :=
    (pow_dvd_pow _ (single_depth hg h hN)).trans (gap_power_dvd_norm hg r j hn)
  have tail (r : Fin 3) : (∏ j, rowNorm g r j) ∣ allNorms g :=
    Finset.dvd_prod_of_mem (fun r => ∏ j, rowNorm g r j) (Finset.mem_univ r)
  constructor
  · rintro ⟨r,h,hn⟩
    apply Dvd.dvd.trans _ (tail r)
    rw [pow_mul,pow_succ,pow_succ,pow_one,Fin.prod_univ_three]
    exact mul_dvd_mul (mul_dvd_mul (edge h (hn 0)) (edge h (hn 1))) (edge h (hn 2))
  · rintro ⟨r,c,h⟩
    let j := (indexPair (blockPair c)).1
    let l := (indexPair (blockPair c)).2
    have d := mul_dvd_mul (edge h.collision (h.others j (blockPair_ne c).1))
      (edge h.collision (h.others l (blockPair_ne c).2))
    have product : (∏ v, rowNorm g r v) = (rowNorm g r j * rowNorm g r l)*rowNorm g r c := by
      rw [Fin.prod_univ_three]
      fin_cases c
      · change _ = (rowNorm g r 1*rowNorm g r 2)*rowNorm g r 0
        ring
      · change _ = (rowNorm g r 0*rowNorm g r 2)*rowNorm g r 1
        ring
      · change _ = (rowNorm g r 0*rowNorm g r 1)*rowNorm g r 2
        rfl
    apply Dvd.dvd.trans _ (tail r)
    rw [product,pow_mul,pow_two]
    exact dvd_mul_of_dvd_left d _

/-- In the same norm product, a prime with no trivial edge contributes three
copies and a prime with one trivial edge contributes two, irrespective of labels. -/
theorem joint_norm_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (A B : Finset ℕ) (disj : Disjoint A B)
    (hp : ∀ p ∈ A ∪ B, p.Prime) (ha : ∀ p ∈ A, NoTrivial p g)
    (hb : ∀ p ∈ B, ∃ r c, OneTrivial p g r c) :
    (selectedPart N A)^3 * (selectedPart N B)^2 ∣ allNorms g := by
  classical
  let e (p : ℕ) := padicValInt p N * (if p ∈ A then 3 else 2)
  have d := DeterminantCredit.combine_primes e hp (D := allNorms g) (by
    intro p h
    let : Fact p.Prime := ⟨hp p h⟩
    have a := all_norms_dvd (p := p) hg hN
    by_cases hA : p ∈ A
    · simpa only [e,if_pos hA] using a.1 (ha p hA)
    · have hB := (Finset.mem_union.mp h).resolve_left hA
      simpa only [e,if_neg hA] using a.2 (hb p hB))
  rw [Finset.prod_union disj] at d
  have a : (∏ p ∈ A, (p : ℤ)^e p) = (selectedPart N A)^3 := by
    rw [selectedPart,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p h => by
      dsimp only [e]
      rw [if_pos h,pow_mul]
  have b : (∏ p ∈ B, (p : ℤ)^e p) = (selectedPart N B)^2 := by
    rw [selectedPart,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p h => by
      dsimp only [e]
      rw [if_neg (fun hA => Finset.disjoint_left.mp disj hA h),pow_mul]
  rwa [a,b] at d

#print axioms equal_phase_dvd
#print axioms cross_identity
#print axioms cross_bounds
#print axioms no_trivial_has_equal_pair
#print axioms equal_pair_aggregate
#print axioms one_trivial_aggregate
#print axioms repeated_aggregate
#print axioms joint_norm_dvd

end OMA.SemiMagicCubes.WholeSquareRepeatedPhase
