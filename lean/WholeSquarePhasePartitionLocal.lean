import WholeSquarePhasePartition
import WholeSquareRowProductCredit

/-! Exact supports of the positive row-pair factors at a split prime. -/
namespace OMA.SemiMagicCubes.WholeSquarePhasePartition

open ResearchClaims WholeSquareRowProduct
open SixGapSharpness (indexPair)
open WholeSquareSplitPhase (ratio)
open scoped BigOperators

variable {p : ℕ} [prime : Fact p.Prime]

structure SingleCollision (g : Grid ℤ) (p : ℕ) [Fact p.Prime] (i : Fin 3) : Prop where
  split : p % 3 = 1
  units : ∀ a j, ¬ (p:ℤ) ∣ g a j
  collides : (p:ℤ) ∣ SixGaps.gap g i
  rowUnits : ∀ k, k ≠ i → ¬ (p:ℤ) ∣ SixGaps.gap g k
  colUnits : ∀ k, ¬ (p:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) k
  nonconstant : ∃ j k, ratio p g i j ≠ ratio p g i k

open Classical in
noncomputable def agreementCount (g : Grid ℤ) (p : ℕ) [Fact p.Prime] (i : Fin 3) : ℕ :=
  ∑ j : Fin 3, if ratio p g i j = 1 then 1 else 0

def e (g : Grid ℤ) (p : ℕ) : ℕ := padicValInt p (SixGaps.gapProduct g)

theorem factorization_natAbs (a : ℤ) : a.natAbs.factorization p = padicValInt p a :=
  Nat.factorization_def _ prime.out

theorem single_gap_depth {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) : padicValInt p (SixGaps.gap g i) = e g p := by
  have hr : (∑ k, padicValInt p (SixGaps.gap g k)) = padicValInt p (SixGaps.gap g i) := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      exact padicValInt.eq_zero_of_not_dvd (h.rowUnits k hki)
    · simp
  have hc : (∑ k, padicValInt p (SixGaps.gap (SixGaps.transpose g) k)) = 0 :=
    Finset.sum_eq_zero fun k _ => padicValInt.eq_zero_of_not_dvd (h.colUnits k)
  rw [e, ResidualGapProduct.val_gapProduct hg, hr, hc, add_zero]

theorem single_gap_depth_pos {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) : 0 < e g p := by
  rw [← single_gap_depth hg h]
  exact ((padicValInt_dvd_iff (p := p) 1 _).mp (by simpa only [pow_one] using h.collides)).resolve_left
    (ResidualGapProduct.gap_pos hg i).1.ne'

private theorem cast_unit {x : ℤ} (hx : ¬ (p:ℤ) ∣ x) : (x : ZMod p) ≠ 0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx

theorem ratio_eq_one_iff {g : Grid ℤ} {i j : Fin 3}
    (h : SingleCollision g p i) :
    ratio p g i j = 1 ↔ (p:ℤ) ∣ g (indexPair i).2 j - g (indexPair i).1 j := by
  rw [WholeSquareSplitPhase.ratio, div_eq_iff (cast_unit (h.units _ _)), one_mul, ← sub_eq_zero,
    ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ratio_cube {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) (j : Fin 3) : ratio p g i j ^ 3 = 1 := by
  rw [WholeSquareSplitPhase.ratio, div_pow, div_eq_iff (pow_ne_zero _ (cast_unit (h.units _ _))), one_mul,
    ← sub_eq_zero, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← gap_eq_cubes hg i j]
  exact h.collides

private theorem factorization_d_of_ratio {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) (j : Fin 3) :
    (d g i j).factorization p = if ratio p g i j = 1 then e g p else 0 := by
  rw [Nat.factorization_def _ prime.out, ← padicValInt.of_nat, d_cast hg]
  by_cases hj : ratio p g i j = 1
  · rw [if_pos hj]
    have lift := WholeSquareSplitPhase.gap_power_dvd_step (p := p) (by have := h.split; omega)
      hg i j (h.units (indexPair i).1 j) ((ratio_eq_one_iff h).mp hj)
    rw [single_gap_depth hg h] at lift
    have nz : g (indexPair i).2 j - g (indexPair i).1 j ≠ 0 := by
      rw [← d_cast hg]
      exact_mod_cast (pair_nz hg i j).1
    have lower := ((padicValInt_dvd_iff (p := p) _ _).mp lift).resolve_left nz
    have upper : padicValInt p (g (indexPair i).2 j - g (indexPair i).1 j) ≤ e g p := by
      have dd : g (indexPair i).2 j - g (indexPair i).1 j ∣ SixGaps.gap g i := by
        rw [gap_eq_cubes hg i j]
        let x := g (indexPair i).1 j
        let y := g (indexPair i).2 j
        exact ⟨x^2 + x*y + y^2, by dsimp [x,y]; ring⟩
      rw [← single_gap_depth hg h]
      exact ((padicValInt_dvd_iff (p := p) _ _).mp ((padicValInt_dvd _).trans dd)).resolve_left
        (ResidualGapProduct.gap_pos hg i).1.ne'
    exact le_antisymm upper lower
  · rw [if_neg hj]
    exact padicValInt.eq_zero_of_not_dvd (mt (ratio_eq_one_iff h).mpr hj)

omit prime in
private theorem depth_l {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (l g i).factorization p = max (max ((d g i 0).factorization p) ((d g i 1).factorization p))
      ((d g i 2).factorization p) :=
  factorization_lcmThree (pair_nz hg i 0).1 (pair_nz hg i 1).1 (pair_nz hg i 2).1 p

omit prime in
private theorem depth_c {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (c g i).factorization p =
      max (max (min ((d g i 0).factorization p) ((d g i 1).factorization p))
        (min ((d g i 0).factorization p) ((d g i 2).factorization p)))
        (min ((d g i 1).factorization p) ((d g i 2).factorization p)) := by
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have gn (j k : Fin 3) : Nat.gcd (d g i j) (d g i k) ≠ 0 := by
    simp [Nat.gcd_eq_zero_iff, dn j]
  unfold c
  rw [factorization_lcmThree (gn 0 1) (gn 0 2) (gn 1 2)]
  simp [Nat.factorization_gcd (dn 0) (dn 1), Nat.factorization_gcd (dn 0) (dn 2),
    Nat.factorization_gcd (dn 1) (dn 2)]

private theorem depth_n {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) : (n g i).factorization p = e g p - (l g i).factorization p := by
  have x := congrArg (fun m : ℕ => m.factorization p) (gap_eq_nl hg i)
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have ln : l g i ≠ 0 := lcmThree_ne_zero (dn 0) (dn 1) (dn 2)
  have nn : n g i ≠ 0 := gcdThree_ne_zero (pair_nz hg i 0).2
  rw [factorization_natAbs, single_gap_depth hg h, Nat.factorization_mul nn ln,
    Finsupp.add_apply] at x
  omega

theorem pair_base_depths {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) :
    agreementCount g p i ≤ 2 ∧
    (n g i).factorization p = (if agreementCount g p i = 0 then e g p else 0) ∧
    (c g i).factorization p = (if agreementCount g p i = 2 then e g p else 0) ∧
    (s g i).factorization p = (if agreementCount g p i = 1 then e g p else 0) := by
  classical
  rw [depth_n hg h, s, Nat.factorization_div (c_dvd_l g i), Finsupp.tsub_apply]
  have dl := depth_l (p := p) hg i
  have dc := depth_c (p := p) hg i
  rw [factorization_d_of_ratio hg h 0, factorization_d_of_ratio hg h 1,
    factorization_d_of_ratio hg h 2] at dl dc
  rw [dl, dc, agreementCount, Fin.sum_univ_three]
  by_cases h0 : ratio p g i 0 = 1 <;>
    by_cases h1 : ratio p g i 1 = 1 <;>
    by_cases h2 : ratio p g i 2 = 1
  · obtain ⟨j,k,hjk⟩ := h.nonconstant
    have all (j : Fin 3) : ratio p g i j = 1 := by fin_cases j <;> assumption
    exact (hjk ((all j).trans (all k).symm)).elim
  all_goals simp [h0, h1, h2]


private theorem injective_three {T : Type*} (f : Fin 3 → T) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  constructor
  · intro h
    exact ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction | exact False.elim (by aesop)

private theorem phase_mul_eq_one {a b : ZMod p}
    (ha : a^3 = 1) (hb : b^3 = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a * b = 1 ↔ a ≠ b := by
  constructor
  · intro h eq
    subst b
    apply ha1
    linear_combination ha - a*h
  · intro h
    have quad {z : ZMod p} (hz : z^3 = 1) (hz1 : z ≠ 1) : z^2+z+1 = 0 := by
      exact (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination hz)).resolve_left
        (sub_ne_zero.mpr hz1)
    have qa := quad ha ha1
    have qb := quad hb hb1
    have hs : a+b+1 = 0 :=
      (mul_eq_zero.mp (show (a-b)*(a+b+1) = 0 by linear_combination qa-qb)).resolve_left
        (sub_ne_zero.mpr h)
    linear_combination a*hs-qa

private theorem product_eq_one_iff {a : Fin 3 → ZMod p} (hc : ∀ j, a j ^ 3 = 1)
    (h : (∑ j : Fin 3, if a j = 1 then 1 else 0 : ℕ) = 1) :
    a 0 * a 1 * a 2 = 1 ↔ Function.Injective a := by
  rw [Fin.sum_univ_three] at h
  rw [injective_three]
  by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;> by_cases h2 : a 2 = 1 <;>
    simp [h0, h1, h2] at h
  · simpa [h0, h1, h2, Ne.symm h1, Ne.symm h2] using phase_mul_eq_one (hc 1) (hc 2) h1 h2
  · simpa [h0, h1, h2, Ne.symm h2] using phase_mul_eq_one (hc 0) (hc 2) h0 h2
  · simpa [h0, h1, h2] using phase_mul_eq_one (hc 0) (hc 1) h0 h1

private theorem row_product_mod {g : Grid ℤ} {i : Fin 3} (h : SingleCollision g p i) :
    (p:ℤ) ∣ r g (indexPair i).2 - r g (indexPair i).1 ↔
      ratio p g i 0 * ratio p g i 1 * ratio p g i 2 = 1 := by
  have hn (j : Fin 3) := cast_unit (h.units (indexPair i).1 j)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  unfold WholeSquareSplitPhase.ratio r
  simp only [Int.cast_mul]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2)),
    one_mul]

theorem row_product_dvd_iff_distinct {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) (one : agreementCount g p i = 1) :
    (p:ℤ) ∣ r g (indexPair i).2 - r g (indexPair i).1 ↔
      Function.Injective (ratio p g i) := by
  rw [row_product_mod h]
  exact product_eq_one_iff (ratio_cube hg h) one

theorem factorization_gcd_int_of_depth {a : ℕ} (ha : a ≠ 0) {b : ℤ}
    (hd : (p:ℤ)^a.factorization p ∣ b) :
    (Int.gcd (a:ℤ) b).factorization p = a.factorization p := by
  rw [Int_gcd_eq]
  by_cases hz : b = 0
  · simp [hz]
  rw [Nat.factorization_gcd ha (Int.natAbs_ne_zero.mpr hz), Finsupp.inf_apply,
    min_eq_left]
  rw [factorization_natAbs]
  exact ((padicValInt_dvd_iff (p := p) _ _).mp hd).resolve_left hz

omit prime in
theorem factorization_gcd_int_of_not_dvd (a : ℕ) {b : ℤ} (hb : ¬ (p:ℤ) ∣ b) :
    (Int.gcd (a:ℤ) b).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  apply hb
  exact (show (p:ℤ) ∣ (Int.gcd (a:ℤ) b : ℤ) by exact_mod_cast hd).trans
    (Int.gcd_dvd_right _ _)

theorem pair_factors_ne_zero {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    n g i ≠ 0 ∧ c g i ≠ 0 ∧ A g i ≠ 0 ∧ B g i ≠ 0 := by
  have h := Int.natAbs_ne_zero.mpr (ResidualGapProduct.gap_pos hg i).1.ne'
  rw [gap_eq_factors hg i] at h
  simpa only [mul_ne_zero_iff, and_assoc] using h

/-- At one ordinary agreement, distinct phases fill the gcd with the row-product
difference, while a repeated nontrivial phase fills its complementary quotient. -/
theorem pair_split_depths {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) :
    (A g i).factorization p =
      (if agreementCount g p i = 1 ∧ Function.Injective (ratio p g i) then e g p else 0) ∧
    (B g i).factorization p =
      (if agreementCount g p i = 1 ∧ ¬ Function.Injective (ratio p g i) then e g p else 0) := by
  classical
  have nz := pair_factors_ne_zero hg i
  have add := congrArg (fun m : ℕ => m.factorization p) (s_eq_AB g i)
  rw [Nat.factorization_mul nz.2.2.1 nz.2.2.2, Finsupp.add_apply] at add
  rw [(pair_base_depths hg h).2.2.2] at add
  by_cases h1 : agreementCount g p i = 1
  · by_cases hi : Function.Injective (ratio p g i)
    · have hA : (A g i).factorization p = e g p := by
        have sd : (s g i).factorization p = e g p := by
          simpa [h1] using (pair_base_depths hg h).2.2.2
        have sn : s g i ≠ 0 := by rw [s_eq_AB]; exact mul_ne_zero nz.2.2.1 nz.2.2.2
        unfold A
        rw [factorization_gcd_int_of_depth sn, sd]
        rw [sd]
        rw [← single_gap_depth hg h]
        exact WholeSquareRowProduct.row_product_dvd (by have := h.split; omega) hg h.units i h.collides hi
      simp [h1, hi, hA] at add ⊢
      omega
    · have hA : (A g i).factorization p = 0 :=
        factorization_gcd_int_of_not_dvd _ (mt (row_product_dvd_iff_distinct hg h h1).mp hi)
      simp [h1, hi, hA] at add ⊢
      omega
  · simp [h1] at add ⊢
    omega

#print axioms single_gap_depth
#print axioms single_gap_depth_pos
#print axioms ratio_cube
#print axioms pair_base_depths
#print axioms row_product_dvd_iff_distinct
#print axioms pair_split_depths

end OMA.SemiMagicCubes.WholeSquarePhasePartition
