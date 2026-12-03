import WholeSquareThirdStarts

/-! Four closures on one cross and a deterministic second-moment cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCount

open ResearchClaims PrimitiveRoots
open scoped BigOperators

abbrev I := Fin 3

@[ext] structure Cross where
  row : I → ℤ
  col : I → ℤ

def Cross.value (A : Cross) (i j : I) := A.col i ^ 3 + A.row j ^ 3 - A.row 0 ^ 3

def Cross.primitive (A : Cross) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((∀ j, (p : ℤ) ∣ A.row j) ∧ (∀ i, (p : ℤ) ∣ A.col i))

def Cross.admissible (A : Cross) (Z : ℤ) : Prop :=
  A.row 0 = A.col 0 ∧ StrictMono A.row ∧ StrictMono A.col ∧
  (∀ i, 0 < A.row i ∧ 0 < A.col i) ∧ A.value.Injective2 ∧
  Z ^ 3 ≤ A.value 2 2 ∧ A.value 2 2 < (2 * Z) ^ 3 ∧ A.primitive

def Cross.closes (A : Cross) (i j : I) : Prop := ∃ r : ℤ, r ^ 3 = A.value i j

private theorem cubeMono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem four_closures {A : Cross} {Z : ℤ} (h : A.admissible Z) :
    (∀ i j, A.closes i j) ↔
      A.closes 1 1 ∧ A.closes 1 2 ∧ A.closes 2 1 ∧ A.closes 2 2 := by
  constructor
  · intro c
    exact ⟨c 1 1, c 1 2, c 2 1, c 2 2⟩
  · rintro ⟨c11, c12, c21, c22⟩ i j
    have row : ∀ j, A.closes 0 j := fun j => ⟨A.row j, by simp [Cross.value, ← h.1]⟩
    have col : ∀ i, A.closes i 0 := fun i => ⟨A.col i, by simp [Cross.value]⟩
    fin_cases i <;> fin_cases j <;> first | apply row | apply col | assumption

def extract (g : Grid ℤ) : Cross := ⟨g 0, fun i => g i 0⟩

theorem primitive_iff_cross {g : Grid ℤ}
    (h : ∀ i j, g i j ^ 3 = (extract g).value i j) :
    Primitive g ↔ (extract g).primitive := by
  constructor
  · intro pr p pp arms
    apply pr p pp
    intro i j
    have dv {x : ℤ} (hx : (p : ℤ) ∣ x) : (p : ℤ) ∣ x ^ 3 :=
      dvd_pow hx (by decide)
    apply (Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow (n := 3)
    rw [h]
    exact dvd_sub (dvd_add (dv (arms.2 i)) (dv (arms.1 j))) (dv (arms.1 0))
  · intro pr p pp all
    exact pr p pp ⟨fun j => all 0 j, fun i => all i 0⟩

theorem values_of_grid {g : Grid ℤ} (h : SortedRootGrid g) :
    ∀ i j, g i j ^ 3 = (extract g).value i j := by
  intro i j
  have eq := h.2.2.2.2 i j
  dsimp [extract, Cross.value]
  omega

def DyadicGrids (Z : ℤ) :=
  {g : Grid ℤ // SortedRootGrid g ∧ Primitive g ∧ Z ≤ g 2 2 ∧ g 2 2 < 2 * Z}

def ClosedCrosses (Z : ℤ) :=
  {A : Cross // A.admissible Z ∧
    A.closes 1 1 ∧ A.closes 1 2 ∧ A.closes 2 1 ∧ A.closes 2 2}

private def encode {Z : ℤ} (G : DyadicGrids Z) : ClosedCrosses Z := by
  have h := G.property.1
  have v := values_of_grid h
  refine ⟨extract G.val, ⟨rfl, h.2.2.1 0, h.2.2.2.1 0,
    fun i => ⟨h.2.1 0 i, h.2.1 i 0⟩, ?_, ?_, ?_,
    (primitive_iff_cross v).mp G.property.2.1⟩, ?_⟩
  · intro i k j l e
    exact h.1 (cubeMono.injective ((v i j).trans (e.trans (v k l).symm)))
  · rw [← v]
    exact cubeMono.monotone G.property.2.2.1
  · rw [← v]
    exact cubeMono G.property.2.2.2
  · exact ⟨⟨_, v 1 1⟩, ⟨_, v 1 2⟩, ⟨_, v 2 1⟩, ⟨_, v 2 2⟩⟩

private theorem encode_bijective (Z : ℤ) :
    Function.Bijective (encode (Z := Z)) := by
  constructor
  · intro G H eq
    have same := congrArg Subtype.val eq
    apply Subtype.ext
    funext i j
    apply cubeMono.injective
    change G.val i j ^ 3 = H.val i j ^ 3
    rw [values_of_grid G.property.1, values_of_grid H.property.1]
    exact congrArg (fun A : Cross => A.value i j) same
  · intro A
    have h := A.property.1
    choose g eq using (four_closures h).mpr A.property.2
    have arm : extract g = A.val := by
      apply Cross.ext
      · funext j
        apply cubeMono.injective
        simpa [extract, Cross.value, ← h.1] using eq 0 j
      · funext i
        apply cubeMono.injective
        simpa [extract, Cross.value] using eq i 0
    have vg : ∀ i j, g i j ^ 3 = (extract g).value i j := by
      simpa only [arm] using eq
    refine ⟨⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, (primitive_iff_cross vg).mpr (arm ▸ h.2.2.2.2.2.2.2),
      cubeMono.le_iff_le.mp ((eq 2 2) ▸ h.2.2.2.2.2.1),
      cubeMono.lt_iff_lt.mp ((eq 2 2) ▸ h.2.2.2.2.2.2.1)⟩, Subtype.ext arm⟩
    · intro i k j l e
      exact h.2.2.2.2.1 ((eq i j).symm.trans (e ▸ eq k l))
    · intro i j
      apply cubeMono.lt_iff_lt.mp
      rw [eq]
      have r := cubeMono.monotone (h.2.1.monotone (Fin.zero_le j))
      have c := cubeMono (h.2.2.2.1 i).2
      dsimp [Cross.value]
      nlinarith only [r, c]
    · intro i j k jk
      apply cubeMono.lt_iff_lt.mp
      rw [eq, eq]
      have a : A.val.row j ^ 3 < A.val.row k ^ 3 := cubeMono (h.2.1 jk)
      dsimp [Cross.value]
      omega
    · intro j i k ik
      apply cubeMono.lt_iff_lt.mp
      rw [eq, eq]
      have a : A.val.col i ^ 3 < A.val.col k ^ 3 := cubeMono (h.2.2.1 ik)
      dsimp [Cross.value]
      omega
    · intro i j
      rw [eq, eq, eq, eq]
      dsimp [Cross.value]
      linarith

noncomputable def crossEquiv (Z : ℤ) : DyadicGrids Z ≃ ClosedCrosses Z :=
  Equiv.ofBijective encode (encode_bijective Z)

theorem exact_count (Z : ℤ) : Nat.card (DyadicGrids Z) = Nat.card (ClosedCrosses Z) :=
  Nat.card_congr (crossEquiv Z)

section Moment

variable {A P : Type*} [DecidableEq P]

def offDiagonal (S : Finset A) (Q : Finset P) (w : A → P → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ p ∈ Q, ∑ q ∈ Q.erase p, w a p * w a q

def positiveDispersion (S : Finset A) (Q : Finset P) (w : A → P → ℝ) : ℝ :=
  ∑ a ∈ S, max (∑ p ∈ Q, ∑ q ∈ Q.erase p, w a p * w a q) 0

theorem offDiagonal_le_dispersion (S : Finset A) (Q : Finset P) (w : A → P → ℝ) :
    offDiagonal S Q w ≤ positiveDispersion S Q w :=
  Finset.sum_le_sum fun _ _ => le_max_left _ _

theorem second_moment (S : Finset A) (Q : Finset P) (w : A → P → ℝ) :
    ∑ a ∈ S, (∑ p ∈ Q, w a p) ^ 2 =
      (∑ a ∈ S, ∑ p ∈ Q, (w a p) ^ 2) + offDiagonal S Q w := by
  rw [offDiagonal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, pow_two, add_comm, Finset.sum_erase_add _ _ hp]

theorem count_le_second_moment [DecidableEq A] (T S : Finset A) (Q : Finset P)
    (includeTS : T ⊆ S) (w : A → P → ℝ) (signal : ℝ) (hs : 0 ≤ signal)
    (seen : ∀ a ∈ T, signal ≤ ∑ p ∈ Q, w a p)
    (bound : ∀ a ∈ S, ∀ p ∈ Q, (w a p) ^ 2 ≤ 1) :
    (T.card : ℝ) * signal ^ 2 ≤ (S.card : ℝ) * Q.card + offDiagonal S Q w := by
  calc
    _ = ∑ a ∈ T, signal ^ 2 := by simp
    _ ≤ ∑ a ∈ T, (∑ p ∈ Q, w a p) ^ 2 :=
      Finset.sum_le_sum fun a ha => pow_le_pow_left₀ hs (seen a ha) 2
    _ ≤ ∑ a ∈ S, (∑ p ∈ Q, w a p) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg includeTS fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      rw [second_moment]
      apply add_le_add_left
      calc
        _ ≤ ∑ _a ∈ S, ∑ _p ∈ Q, (1 : ℝ) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun p hp => bound a ha p hp
        _ = _ := by simp

theorem dyadic_cutoff [DecidableEq A] (T S : ℕ → Finset A) (Q : ℕ → Finset P)
    (w : ℕ → A → P → ℝ) (B : ℕ)
    (h : ∀ Z ≥ B, T Z ⊆ S Z ∧
      (∀ a ∈ T Z, ∀ p ∈ Q Z, w Z a p = 1) ∧
      (∀ a ∈ S Z, ∀ p ∈ Q Z, (w Z a p) ^ 2 ≤ 1) ∧
      (S Z).card * ((Q Z).card : ℝ) + positiveDispersion (S Z) (Q Z) (w Z) <
        ((Q Z).card : ℝ) ^ 2) :
    ∀ Z ≥ B, T Z = ∅ := by
  intro Z hZ
  obtain ⟨incl, seen, bound, small⟩ := h Z hZ
  have count := count_le_second_moment (T Z) (S Z) (Q Z) incl (w Z) (Q Z).card
    (by positivity) (fun a ha => by
      rw [Finset.sum_congr rfl (fun p hp => seen a ha p hp)]
      simp) bound
  apply Finset.card_eq_zero.mp
  by_contra hn
  have one : (1 : ℝ) ≤ (T Z).card := by exact_mod_cast (show 1 ≤ (T Z).card by omega)
  have excess := mul_le_mul_of_nonneg_right one (sq_nonneg ((Q Z).card : ℝ))
  rw [one_mul] at excess
  have compare := add_le_add_right (offDiagonal_le_dispersion (S Z) (Q Z) (w Z))
    ((S Z).card * ((Q Z).card : ℝ))
  exact (not_lt_of_ge (excess.trans (count.trans compare))) small

end Moment

noncomputable def cubeScore (m : ℤ) (p : ℕ) : ℝ := by
  classical
  exact if (m : ZMod p) = 0 then 0
    else if ∃ t : ZMod p, t ^ 3 = (m : ZMod p) then 1 else -(1 / 2)

theorem cubeScore_sq_le (m : ℤ) (p : ℕ) : (cubeScore m p) ^ 2 ≤ 1 := by
  classical
  unfold cubeScore
  split
  · norm_num
  · split <;> norm_num

theorem cubeScore_on_cube {r : ℤ} {p : ℕ} (pp : p.Prime)
    (pos : 0 < r) (small : r < p) : cubeScore (r ^ 3) p = 1 := by
  classical
  have nz : ((r ^ 3 : ℤ) : ZMod p) ≠ 0 := by
    intro zero
    have powdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
    have dvd := (Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow (n := 3) powdvd
    exact (not_le_of_gt small) (Int.le_of_dvd pos dvd)
  have cube : ∃ t : ZMod p, t ^ 3 = ((r ^ 3 : ℤ) : ZMod p) :=
    ⟨(r : ZMod p), by push_cast; rfl⟩
  simp only [cubeScore, if_neg nz, if_pos cube]

/-- Every closed cross is represented in the candidate set of its dyadic band. -/
theorem grid_cutoff (B : ℕ) (S : ℕ → Finset Cross) (Q : ℕ → Finset ℕ)
    (cover : ∀ Z ≥ B, ∀ A : ClosedCrosses (Z : ℤ), A.val ∈ S Z)
    (primes : ∀ Z ≥ B, ∀ p ∈ Q Z, p.Prime ∧ 2 * Z < p)
    (small : ∀ Z ≥ B, (S Z).card * ((Q Z).card : ℝ) +
      positiveDispersion (S Z) (Q Z) (fun A p => cubeScore (A.value 2 2) p) <
      ((Q Z).card : ℝ) ^ 2) :
    ∀ Z ≥ B, IsEmpty (DyadicGrids (Z : ℤ)) := by
  classical
  let T (Z : ℕ) := (S Z).filter fun A => A.admissible (Z : ℤ) ∧
    A.closes 1 1 ∧ A.closes 1 2 ∧ A.closes 2 1 ∧ A.closes 2 2
  have empty := dyadic_cutoff T S Q (fun _ A p => cubeScore (A.value 2 2) p) B (by
    intro Z hZ
    refine ⟨Finset.filter_subset _ _, ?_, fun A _ p _ => cubeScore_sq_le (A.value 2 2) p,
      small Z hZ⟩
    intro A aT p pq
    have h := (Finset.mem_filter.mp aT).2
    obtain ⟨r, hr⟩ := h.2.2.2.2
    have pos : 0 < r := by
      apply cubeMono.lt_iff_lt.mp
      have ra : A.row 0 ^ 3 ≤ A.row 2 ^ 3 := cubeMono.monotone (h.1.2.1.monotone (Fin.zero_le 2))
      have co : 0 < A.col 2 ^ 3 := pow_pos (h.1.2.2.2.1 2).2 3
      norm_num [hr, Cross.value]
      omega
    have high : r < 2 * (Z : ℤ) := cubeMono.lt_iff_lt.mp (hr ▸ h.1.2.2.2.2.2.2.1)
    have pZ : 2 * (Z : ℤ) < p := by exact_mod_cast (primes Z hZ p pq).2
    rw [← hr]
    exact cubeScore_on_cube (primes Z hZ p pq).1 pos (high.trans pZ))
  intro Z hZ
  refine ⟨fun G => ?_⟩
  let A := crossEquiv (Z : ℤ) G
  have mem : A.val ∈ T Z := Finset.mem_filter.mpr ⟨cover Z hZ A, A.property⟩
  simp [empty Z hZ] at mem

theorem eventual_empty_bounds_height (B : ℕ)
    (h : ∀ Z ≥ B, IsEmpty (DyadicGrids (Z : ℤ))) {g : Grid ℤ}
    (sorted : SortedRootGrid g) (primitive : Primitive g) : g 2 2 < (B : ℤ) := by
  by_contra large
  let Z := (g 2 2).toNat
  have pos := sorted.2.1 2 2
  have height : (Z : ℤ) = g 2 2 := Int.toNat_of_nonneg pos.le
  have band : B ≤ Z := by omega
  exact (h Z band).false ⟨g, sorted, primitive, by omega, by omega⟩

#print axioms four_closures
#print axioms primitive_iff_cross
#print axioms exact_count
#print axioms second_moment
#print axioms offDiagonal_le_dispersion
#print axioms count_le_second_moment
#print axioms dyadic_cutoff
#print axioms cubeScore_on_cube
#print axioms grid_cutoff
#print axioms eventual_empty_bounds_height

end OMA.SemiMagicCubes.WholeSquareRarityCount
