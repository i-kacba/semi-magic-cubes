import SixGapSharpness

/-!
# No prime beyond 2, 3, 7, 13 is forced into the six-gap product

`noFurtherForcedPrime` proves `SixGapSharpness.NoFurtherForcedPrime`, in the stronger form
`unforced_all`: for every prime `p ∉ {2, 3, 7, 13}` there is a positive additive integer value
grid with nine distinct cells, an actual cube root in `ℤ_[p]` for every cell, and gap product
not divisible by `p`.

* `lift`: residue lifting. Distinct row residues, distinct column residues and nine sums that
  are nonzero cubes modulo `p ≠ 3` lift to such a grid (cells `α' i + β' j + 2p(i + 3j)`).
* `unforced_two_mod_three`: every `p ≡ 2 (mod 3)`, `p > 5`, from the residues `0,1,2` and
  `1,2,3` with the Fermat cube root `s^((2p-1)/3)`.
* `unforced_large`: every prime `p ≥ 67`, by double counting. The nonzero cubes number at least
  `(p-1)/3` (`card_cubes`). Each column residue meets that many row residues. If no three rows
  had three common columns, `p·C(m,3) ≤ 2·C(p,3)` would follow (`exists_triple`), which fails
  for `p ≥ 67` (`choose_ineq`).
* Explicit residue grids at 37, 43, 61, and explicit integer grids with a cell of valuation 3
  at 5, 19, 31, where no zero-free residue grid exists.
-/

namespace OMA.SemiMagicCubes.SixGapUnforced

open OMA.SemiMagicCubes.SixGapSharpness

/-- `p` is not forced: a positive additive integer value grid with nine distinct cells, actual
cube roots in `ℤ_[p]`, and gap product prime to `p`. -/
def Unforced (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ y : Fin 3 → Fin 3 → ℤ, IsAdditive y ∧ (∀ i j, 0 < y i j) ∧
    (∀ i j i' j', y i j = y i' j' → i = i' ∧ j = j') ∧
    (∀ i j, ∃ x : ℤ_[p], x ^ 3 = (y i j : ℤ_[p])) ∧ ¬ (p : ℤ) ∣ gapProduct y

lemma not_dvd_of_sub {P x z : ℤ} (h : P ∣ x - z) (hz : ¬ P ∣ z) : ¬ P ∣ x := fun hx =>
  hz (by simpa using dvd_sub hx h)

lemma not_dvd_mul {P a b : ℤ} (hP : Prime P) (ha : ¬ P ∣ a) (hb : ¬ P ∣ b) : ¬ P ∣ a * b :=
  fun h => (hP.dvd_or_dvd h).elim ha hb

lemma not_dvd_three {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) : ¬ (p : ℤ) ∣ 3 := by
  intro h
  have : p ∣ 3 := by exact_mod_cast h
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this)

/-- A residue `s` with a cube root `w` modulo `p ≠ 3`, `p ∤ w`, is a cube in `ℤ_[p]`. -/
lemma seed_cube {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {w s : ℤ} (hw : ¬ (p : ℤ) ∣ w)
    (hd : (p : ℤ) ∣ w ^ 3 - s) : ∃ x : ℤ_[p], x ^ 3 = (s : ℤ_[p]) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  refine cube_of_mod_p (a := w) (fun h => ?_) hd
  rcases hpz.dvd_or_dvd h with h | h
  · exact not_dvd_three hp3 h
  · exact hw (hpz.dvd_of_dvd_pow h)

/-- Residue lifting without zero cells. -/
theorem lift {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) (α β : Fin 3 → ℤ)
    (hα : ∀ i k : Fin 3, i ≠ k → ¬ (p : ℤ) ∣ α k - α i)
    (hβ : ∀ j l : Fin 3, j ≠ l → ¬ (p : ℤ) ∣ β l - β j)
    (hc : ∀ i j, ∃ w : ℤ, ¬ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ w ^ 3 - (α i + β j)) : Unforced p := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  let A : Fin 3 → ℤ := fun i => α i % (p : ℤ) + 2 * (p : ℤ) * ((i : ℕ) : ℤ)
  let B : Fin 3 → ℤ := fun j => β j % (p : ℤ) + 6 * (p : ℤ) * ((j : ℕ) : ℤ)
  let y : Fin 3 → Fin 3 → ℤ := fun i j => A i + B j
  have hA : ∀ i, (p : ℤ) ∣ A i - α i := fun i =>
    ⟨-(α i / (p : ℤ)) + 2 * ((i : ℕ) : ℤ), by simp only [A]; rw [Int.emod_def]; ring⟩
  have hB : ∀ j, (p : ℤ) ∣ B j - β j := fun j =>
    ⟨-(β j / (p : ℤ)) + 6 * ((j : ℕ) : ℤ), by simp only [B]; rw [Int.emod_def]; ring⟩
  have hy : ∀ i j, (p : ℤ) ∣ y i j - (α i + β j) := fun i j => by
    have e : y i j - (α i + β j) = (A i - α i) + (B j - β j) := by
      show A i + B j - (α i + β j) = _; ring
    rw [e]; exact dvd_add (hA i) (hB j)
  have hcell : ∀ i j, ¬ (p : ℤ) ∣ (α i + β j) := fun i j h => by
    obtain ⟨w, hw, hd⟩ := hc i j
    exact hw (hpz.dvd_of_dvd_pow (by simpa using dvd_add hd h))
  have hrow : ∀ i k : Fin 3, i ≠ k → ¬ (p : ℤ) ∣ y k 0 - y i 0 := fun i k hik => by
    refine not_dvd_of_sub (z := α k - α i) ?_ (hα i k hik)
    have e : y k 0 - y i 0 - (α k - α i) = (A k - α k) - (A i - α i) := by
      show A k + B 0 - (A i + B 0) - (α k - α i) = _; ring
    rw [e]; exact dvd_sub (hA k) (hA i)
  have hcol : ∀ j l : Fin 3, j ≠ l → ¬ (p : ℤ) ∣ y 0 l - y 0 j := fun j l hjl => by
    refine not_dvd_of_sub (z := β l - β j) ?_ (hβ j l hjl)
    have e : y 0 l - y 0 j - (β l - β j) = (B l - β l) - (B j - β j) := by
      show A 0 + B l - (A 0 + B j) - (β l - β j) = _; ring
    rw [e]; exact dvd_sub (hB l) (hB j)
  refine ⟨y, fun i j => by simp only [y]; ring, fun i j => ?_, fun i j i' j' h => ?_,
    fun i j => ?_, ?_⟩
  · have h1 := Int.emod_nonneg (α i) hp0.ne'
    have h2 := Int.emod_nonneg (β j) hp0.ne'
    have h0 : 0 ≤ y i j := by simp only [y, A, B]; positivity
    have hne : y i j ≠ 0 := fun h => not_dvd_of_sub (hy i j) (hcell i j) (by rw [h]; exact dvd_zero _)
    exact lt_of_le_of_ne h0 (Ne.symm hne)
  · have a1 := Int.emod_nonneg (α i) hp0.ne'
    have a2 := Int.emod_lt_of_pos (α i) hp0
    have a3 := Int.emod_nonneg (α i') hp0.ne'
    have a4 := Int.emod_lt_of_pos (α i') hp0
    have b1 := Int.emod_nonneg (β j) hp0.ne'
    have b2 := Int.emod_lt_of_pos (β j) hp0
    have b3 := Int.emod_nonneg (β j') hp0.ne'
    have b4 := Int.emod_lt_of_pos (β j') hp0
    simp only [y, A, B] at h
    set D : ℤ := ((i' : ℕ) : ℤ) + 3 * ((j' : ℕ) : ℤ) - (((i : ℕ) : ℤ) + 3 * ((j : ℕ) : ℤ)) with hD
    have hD2 : 2 * (p : ℤ) * D = α i % (p : ℤ) + β j % (p : ℤ) - (α i' % (p : ℤ) + β j' % (p : ℤ)) := by rw [hD]; linarith
    have hlt : D < 1 := by
      by_contra hc'; push Not at hc'; nlinarith
    have hgt : -1 < D := by
      by_contra hc'; push Not at hc'; nlinarith
    have hD0 : D = 0 := by omega
    have key : (i : ℕ) + 3 * (j : ℕ) = (i' : ℕ) + 3 * (j' : ℕ) := by
      have : ((i : ℕ) : ℤ) + 3 * ((j : ℕ) : ℤ) = ((i' : ℕ) : ℤ) + 3 * ((j' : ℕ) : ℤ) := by
        rw [hD] at hD0; linarith
      exact_mod_cast this
    have hi := i.isLt; have hj := j.isLt; have hi' := i'.isLt; have hj' := j'.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · obtain ⟨w, hw, hd⟩ := hc i j
    refine seed_cube hp3 hw ?_
    have e : w ^ 3 - y i j = (w ^ 3 - (α i + β j)) - (y i j - (α i + β j)) := by ring
    rw [e]; exact dvd_sub hd (hy i j)
  · unfold gapProduct
    simp only [Fin.prod_univ_three, indexPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine not_dvd_mul hpz (not_dvd_mul hpz (not_dvd_mul hpz ?_ ?_) ?_)
      (not_dvd_mul hpz (not_dvd_mul hpz ?_ ?_) ?_)
    · exact hrow 0 1 (by decide)
    · exact hrow 0 2 (by decide)
    · exact hrow 1 2 (by decide)
    · exact hcol 0 1 (by decide)
    · exact hcol 0 2 (by decide)
    · exact hcol 1 2 (by decide)

/-! ## `p ≡ 2 (mod 3)` -/

/-- Fermat: `s^((2p-1)/3)` is a cube root of `s` modulo `p ≡ 2 (mod 3)`. -/
lemma fermat_seed {p : ℕ} [hp : Fact p.Prime] (h2 : p % 3 = 2) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) :
    ∃ w : ℤ, ¬ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ w ^ 3 - s := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  refine ⟨s ^ ((2 * p - 1) / 3), fun h => hs (hpz.dvd_of_dvd_pow h), ?_⟩
  have hcop : IsCoprime s p := (hpz.coprime_iff_not_dvd.mpr hs).symm
  have hf := Int.ModEq.pow_card_sub_one_eq_one hp.out hcop
  have hexp : (2 * p - 1) / 3 * 3 = 1 + (p - 1) * 2 := by
    have := hp.out.two_le; omega
  rw [← pow_mul, hexp, pow_add, pow_one, pow_mul]
  have : s * 1 ^ 2 ≡ s * (s ^ (p - 1)) ^ 2 [ZMOD p] := ((hf.pow 2).mul_left s).symm
  simpa using this.dvd

lemma small_not_dvd {p : ℕ} (h5 : 5 < p) {d : ℤ} (hd0 : d ≠ 0) (hd : d.natAbs ≤ 5) :
    ¬ (p : ℤ) ∣ d := fun h =>
  hd0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simp; omega))

/-- Every prime `p ≡ 2 (mod 3)` with `p > 5` is unforced. -/
theorem unforced_two_mod_three {p : ℕ} [hp : Fact p.Prime] (h2 : p % 3 = 2) (h5 : 5 < p) :
    Unforced p := by
  refine lift (by omega) ![0, 1, 2] ![1, 2, 3] ?_ ?_ ?_
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first
      | exact absurd rfl hik
      | exact small_not_dvd h5 (by decide) (by decide)
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl hjl
      | exact small_not_dvd h5 (by decide) (by decide)
  · intro i j
    refine fermat_seed h2 (small_not_dvd h5 ?_ ?_) <;> fin_cases i <;> fin_cases j <;> decide

/-! ## Every prime `p ≥ 67`, by double counting -/

section Counting

variable {p : ℕ} [hp : Fact p.Prime]

/-- Nonzero cubes of `ZMod p`. -/
def cubes (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x => x ≠ 0 ∧ ∃ w : ZMod p, w ^ 3 = x

/-- Every fibre of cubing has at most three points. -/
lemma card_cubes : p - 1 ≤ 3 * (cubes p).card := by
  classical
  set S : Finset (ZMod p) := Finset.univ.erase 0
  have hS : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have himg : S.image (fun w => w ^ 3) ⊆ cubes p := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    simp only [cubes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨pow_ne_zero _ (Finset.ne_of_mem_erase hw), w, rfl⟩
  have hfib : ∀ a ∈ S.image (fun w => w ^ 3), (S.filter fun w => w ^ 3 = a).card ≤ 3 := by
    intro a _
    calc (S.filter fun w => w ^ 3 = a).card ≤ (Polynomial.nthRoots 3 a).toFinset.card := by
          apply Finset.card_le_card
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
          exact hw.2
      _ ≤ (Polynomial.nthRoots 3 a).card := Multiset.toFinset_card_le _
      _ ≤ 3 := Polynomial.card_nthRoots 3 a
  have h1 := Finset.card_le_mul_card_image S 3 hfib
  have h2 := Finset.card_le_card himg
  omega

/-- Row residues joined to the column residue `β`. -/
def nbhd (β : ZMod p) : Finset (ZMod p) := Finset.univ.filter fun a => a + β ∈ cubes p

lemma card_nbhd (β : ZMod p) : (nbhd β).card = (cubes p).card := by
  have : nbhd β = (cubes p).image (fun c => c - β) := by
    ext a
    simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨a + β, h, by ring⟩
    · rintro ⟨c, hc, rfl⟩; simpa using hc
  rw [this, Finset.card_image_of_injective _ sub_left_injective]

/-- If `p·C(m,3) > 2·C(p,3)`, some three row residues have three common column residues. -/
lemma exists_triple (h : 2 * p.choose 3 < p * (cubes p).card.choose 3) :
    ∃ T ∈ (Finset.univ : Finset (ZMod p)).powersetCard 3,
      2 < (Finset.univ.filter fun β => T ⊆ nbhd β).card := by
  by_contra hcon
  push Not at hcon
  have e : ∀ β : ZMod p, (nbhd β).powersetCard 3 =
      ((Finset.univ : Finset (ZMod p)).powersetCard 3).filter (fun T => T ⊆ nbhd β) := by
    intro β; ext T; simp [Finset.mem_powersetCard, and_comm]
  have key : ∑ β : ZMod p, ((nbhd β).powersetCard 3).card =
      ∑ T ∈ (Finset.univ : Finset (ZMod p)).powersetCard 3,
        (Finset.univ.filter fun β => T ⊆ nbhd β).card := by
    simp_rw [e, Finset.card_filter]
    exact Finset.sum_comm
  have lhs : ∑ β : ZMod p, ((nbhd β).powersetCard 3).card = p * (cubes p).card.choose 3 := by
    simp [Finset.card_powersetCard, card_nbhd, ZMod.card]
  have rhs : ∑ T ∈ (Finset.univ : Finset (ZMod p)).powersetCard 3,
      (Finset.univ.filter fun β => T ⊆ nbhd β).card ≤ 2 * p.choose 3 := by
    calc _ ≤ ∑ T ∈ (Finset.univ : Finset (ZMod p)).powersetCard 3, 2 := Finset.sum_le_sum hcon
      _ = 2 * p.choose 3 := by simp [Finset.card_powersetCard, ZMod.card, mul_comm]
  omega

end Counting

lemma choose_three (n : ℕ) (hn : 2 ≤ n) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial, Nat.factorial] at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have : ((k + 2 - 2) * ((k + 2 - 1) * ((k + 2 - 0) * 1)) : ℕ) = k * ((k + 1) * (k + 2)) := by
    simp only [Nat.add_sub_cancel, Nat.sub_zero, mul_one]; congr 2
  rw [this] at h
  have h' : ((k * ((k + 1) * (k + 2)) : ℕ) : ℤ) = ((3 * (2 * (1 * 1)) * (k + 2).choose 3 : ℕ) : ℤ) := by
    rw [h]
  push_cast at h' ⊢
  linarith

/-- The counting inequality holds once `p ≥ 67`. -/
lemma choose_ineq {p m : ℕ} (hp : 67 ≤ p) (hm : p - 1 ≤ 3 * m) :
    2 * p.choose 3 < p * m.choose 3 := by
  have hm22 : 22 ≤ m := by omega
  have cp := choose_three p (by omega)
  have cm := choose_three m (by omega)
  have hP : (67 : ℤ) ≤ p := by exact_mod_cast hp
  have hM : (p : ℤ) - 1 ≤ 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) ≤ ((3 * m : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this; linarith
  have hprod : ((p : ℤ) - 1) * ((p : ℤ) - 4) * ((p : ℤ) - 7) ≤
      (3 * (m : ℤ)) * (3 * (m : ℤ) - 3) * (3 * (m : ℤ) - 6) := by
    have h1 : ((p : ℤ) - 1) * ((p : ℤ) - 4) ≤ (3 * (m : ℤ)) * (3 * (m : ℤ) - 3) :=
      mul_le_mul hM (by linarith) (by linarith) (by linarith)
    exact mul_le_mul h1 (by linarith) (by linarith) (by nlinarith)
  have hgap : 54 * (((p : ℤ) - 1) * ((p : ℤ) - 2)) < ((p : ℤ) - 1) * ((p : ℤ) - 4) * ((p : ℤ) - 7) := by
    have : 0 < ((p : ℤ) - 1) * ((p : ℤ) * ((p : ℤ) - 65) + 136) := by
      apply mul_pos <;> nlinarith
    nlinarith
  have key : 2 * ((p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 2)) <
      (p : ℤ) * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) := by
    have hp0 : (0 : ℤ) < p := by linarith
    have : 2 * (((p : ℤ) - 1) * ((p : ℤ) - 2)) < (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
      nlinarith
    nlinarith
  have : (2 * p.choose 3 : ℤ) < (p * m.choose 3 : ℤ) := by nlinarith
  exact_mod_cast this

lemma val_sub_dvd {p : ℕ} [Fact p.Prime] {x z : ZMod p}
    (h : (p : ℤ) ∣ ((x.val : ℕ) : ℤ) - ((z.val : ℕ) : ℤ)) : x = z := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at this
  simpa [sub_eq_zero] using this

/-- Every prime `p ≥ 67` is unforced. -/
theorem unforced_large {p : ℕ} [hp : Fact p.Prime] (hp67 : 67 ≤ p) : Unforced p := by
  obtain ⟨T, hT, hβs⟩ := exists_triple (choose_ineq hp67 card_cubes)
  obtain ⟨a0, a1, a2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hT).2
  obtain ⟨b0, hb0, b1, hb1, b2, hb2, hb01, hb02, hb12⟩ := Finset.two_lt_card.mp hβs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb0 hb1 hb2
  let α : Fin 3 → ZMod p := ![a0, a1, a2]
  let β : Fin 3 → ZMod p := ![b0, b1, b2]
  have hab : ∀ i j, α i + β j ∈ cubes p := by
    intro i j
    have hi : α i ∈ ({a0, a1, a2} : Finset (ZMod p)) := by fin_cases i <;> simp [α]
    have hsub : ({a0, a1, a2} : Finset (ZMod p)) ⊆ nbhd (β j) := by
      fin_cases j
      · exact hb0
      · exact hb1
      · exact hb2
    have := hsub hi
    simpa [nbhd] using this
  have hαd : ∀ i k : Fin 3, i ≠ k → α k ≠ α i := by
    intro i k hik; fin_cases i <;> fin_cases k <;> simp_all [α, eq_comm]
  have hβd : ∀ j l : Fin 3, j ≠ l → β l ≠ β j := by
    intro j l hjl; fin_cases j <;> fin_cases l <;> simp_all [β, eq_comm]
  refine lift (by omega) (fun i => (((α i).val : ℕ) : ℤ)) (fun j => (((β j).val : ℕ) : ℤ))
    (fun i k hik h => hαd i k hik (val_sub_dvd h)) (fun j l hjl h => hβd j l hjl (val_sub_dvd h))
    (fun i j => ?_)
  have hm := Finset.mem_filter.mp (hab i j)
  obtain ⟨hne, w, hw⟩ := hm.2
  refine ⟨((w.val : ℕ) : ℤ), fun h => hne ?_, ?_⟩
  · have : (w : ZMod p) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
      simpa using this
    rw [← hw, this]; ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simp [hw]

/-! ## Small primes -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 61) := ⟨by norm_num⟩

-- p = 37
def α37 : Fin 3 → ℤ := ![0, 2, 9]
def β37 : Fin 3 → ℤ := ![27, 29, 36]
def w37 : Fin 3 → Fin 3 → ℤ := ![![3, 17, 11], ![17, 6, 1], ![11, 1, 2]]

-- p = 43
def α43 : Fin 3 → ℤ := ![0, 3, 10]
def β43 : Fin 3 → ℤ := ![1, 32, 41]
def w43 : Fin 3 → Fin 3 → ℤ := ![![1, 26, 9], ![13, 14, 1], ![10, 7, 2]]

-- p = 61
def α61 : Fin 3 → ℤ := ![0, 1, 4]
def β61 : Fin 3 → ℤ := ![23, 33, 37]
def w61 : Fin 3 → Fin 3 → ℤ := ![![31, 6, 18], ![8, 22, 7], ![3, 18, 27]]

-- p = 5
def grid5 : Fin 3 → Fin 3 → ℤ := ![![750, 2626, 4502], ![1251, 3127, 5003], ![1877, 3753, 5629]]
def k5 : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def u5 : Fin 3 → Fin 3 → ℤ := ![![6, 2626, 4502], ![1251, 3127, 5003], ![1877, 3753, 5629]]
def a5 : Fin 3 → Fin 3 → ℤ := ![![1, 1, 3], ![1, 3, 2], ![3, 2, 4]]

-- p = 19
def grid19 : Fin 3 → Fin 3 → ℤ := ![![137180, 528144, 919114], ![267493, 658457, 1049427], ![397821, 788785, 1179755]]
def k19 : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
def u19 : Fin 3 → Fin 3 → ℤ := ![![20, 528144, 919114], ![267493, 658457, 153], ![397821, 115, 1179755]]
def a19 : Fin 3 → Fin 3 → ℤ := ![![1, 1, 2], ![5, 10, 1], ![8, 1, 4]]

-- p = 31
def grid31 : Fin 3 → Fin 3 → ℤ := ![![953312, 3723876, 6494440], ![1876831, 4647395, 7417959], ![2800353, 5570917, 8341481]]
def k31 : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
def u31 : Fin 3 → Fin 3 → ℤ := ![![32, 3723876, 6494440], ![1876831, 4647395, 249], ![2800353, 187, 8341481]]
def a31 : Fin 3 → Fin 3 → ℤ := ![![1, 1, 4], ![11, 6, 1], ![6, 1, 1]]


theorem unforced_37 : Unforced 37 :=
  lift (by norm_num) α37 β37 (by decide) (by decide) fun i j => ⟨w37 i j, by revert i j; decide⟩

theorem unforced_43 : Unforced 43 :=
  lift (by norm_num) α43 β43 (by decide) (by decide) fun i j => ⟨w43 i j, by revert i j; decide⟩

theorem unforced_61 : Unforced 61 :=
  lift (by norm_num) α61 β61 (by decide) (by decide) fun i j => ⟨w61 i j, by revert i j; decide⟩

theorem unforced_5 : Unforced 5 := by
  refine ⟨grid5, by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, by decide⟩
  refine cell_cube (k5 i j) (u := u5 i j) (by revert i j; decide) ?_
  exact cube_of_mod_p (a := a5 i j) (by revert i j; decide) (by revert i j; decide)

theorem unforced_19 : Unforced 19 := by
  refine ⟨grid19, by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, by decide⟩
  refine cell_cube (k19 i j) (u := u19 i j) (by revert i j; decide) ?_
  exact cube_of_mod_p (a := a19 i j) (by revert i j; decide) (by revert i j; decide)

theorem unforced_31 : Unforced 31 := by
  refine ⟨grid31, by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, by decide⟩
  refine cell_cube (k31 i j) (u := u31 i j) (by revert i j; decide) ?_
  exact cube_of_mod_p (a := a31 i j) (by revert i j; decide) (by revert i j; decide)

/-! ## All primes -/

/-- Every prime other than 2, 3, 7, 13 is unforced. -/
theorem unforced_all {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) (h7 : p ≠ 7)
    (h13 : p ≠ 13) : Unforced p := by
  by_cases hl : 67 ≤ p
  · exact unforced_large hl
  have hpr := hp.out
  by_cases hm : p % 3 = 2 ∧ 5 < p
  · exact unforced_two_mod_three hm.1 hm.2
  push Not at hl
  interval_cases p <;> first
    | (exfalso; revert hpr; norm_num; done)
    | (exfalso; exact h2 rfl) | (exfalso; exact h3 rfl) | (exfalso; exact h7 rfl)
    | (exfalso; exact h13 rfl)
    | (exfalso; apply hm; constructor <;> norm_num; done)
    | exact unforced_5 | exact unforced_19 | exact unforced_31
    | exact unforced_37 | exact unforced_43 | exact unforced_61

theorem noFurtherForcedPrime : NoFurtherForcedPrime := by
  intro p _ h2 h3 h7 h13
  obtain ⟨y, ha, hpos, hd, hc, hg⟩ := unforced_all h2 h3 h7 h13
  exact ⟨y, ha, hd, fun i j => ⟨(hpos i j).ne', hc i j⟩, hg⟩

end OMA.SemiMagicCubes.SixGapUnforced

#print axioms OMA.SemiMagicCubes.SixGapUnforced.lift
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_two_mod_three
#print axioms OMA.SemiMagicCubes.SixGapUnforced.card_cubes
#print axioms OMA.SemiMagicCubes.SixGapUnforced.exists_triple
#print axioms OMA.SemiMagicCubes.SixGapUnforced.choose_ineq
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_large
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_5
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_19
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_31
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_37
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_43
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_61
#print axioms OMA.SemiMagicCubes.SixGapUnforced.unforced_all
#print axioms OMA.SemiMagicCubes.SixGapUnforced.noFurtherForcedPrime
