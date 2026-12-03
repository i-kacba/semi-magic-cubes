import WholeSquareSixShiftBands

/-! The nine shifted cubic classes and the six bands of a single primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftShared
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareParityRectangleShift
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range transpose)

noncomputable def remainder (n : ℕ) := (n.factorization.mapRange (· % 3) (by decide)).prod (· ^ ·)
noncomputable def cubeRootPart (n : ℕ) := (n.factorization.mapRange (· / 3) (by decide)).prod (· ^ ·)

theorem part_pos (n : ℕ) (f : ℕ → ℕ) (zero : f 0=0) :
    0 < (n.factorization.mapRange f zero).prod (· ^ ·) :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).pos _

theorem remainder_digit (n p : ℕ) : (remainder n).factorization p=n.factorization p%3 := by
  unfold remainder
  rw [Nat.prod_pow_factorization_eq_self (fun q h =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange h))]
  rfl

theorem decompose (n : ℕ) (nz : n≠0) : n=remainder n*(cubeRootPart n)^3 := by
  have ap : remainder n≠0 := (part_pos n (· % 3) (by decide)).ne'
  have bp : cubeRootPart n≠0 := (part_pos n (· / 3) (by decide)).ne'
  apply Nat.eq_of_factorization_eq nz (mul_ne_zero ap (pow_ne_zero _ bp))
  intro p
  rw [Nat.factorization_mul ap (pow_ne_zero _ bp),Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,remainder_digit,cubeRootPart,Nat.prod_pow_factorization_eq_self (fun q h =>
      Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange h))]
  exact (Nat.mod_add_div _ 3).symm

noncomputable def representative (q : ℚ) (pos : 0<q) : ShiftRep :=
  let n := q.num.natAbs^3+2*q.den^3
  { a := q.num.natAbs, b := q.den, d := remainder n, z := cubeRootPart n,
    a_pos := Int.natAbs_pos.mpr (Rat.num_pos.mpr pos).ne', b_pos := q.den_pos,
    reduced := q.reduced, eqn := decompose n (by have := q.den_pos; dsimp [n]; positivity) }

theorem rep_ratio (q : ℚ) (pos : 0<q) : (representative q pos).ratio=q := by
  change (q.num.natAbs:ℚ)/q.den=q
  have n : (q.num.natAbs:ℚ)=(q.num:ℚ) := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr pos).le)
  rw [n,Rat.num_div_den]

noncomputable def cells {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :=
  representative (ratio g i j) (ratio_range hg i j).1

theorem transposed {g : Grid ℤ} (hg : g∈candidates) : transpose g∈candidates :=
  ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩

theorem ratio_transpose (g : Grid ℤ) (i j : Fin 3) : ratio (transpose g) j i=ratio g i j := by
  change (g (WholeSquareMixedCubicBand.lo i) (WholeSquareMixedCubicBand.lo j):ℚ)*g (WholeSquareMixedCubicBand.hi i) (WholeSquareMixedCubicBand.hi j)/((g (WholeSquareMixedCubicBand.hi i) (WholeSquareMixedCubicBand.lo j):ℚ)*g (WholeSquareMixedCubicBand.lo i) (WholeSquareMixedCubicBand.hi j))=_
  unfold ratio
  congr 1
  apply mul_comm

theorem cells_transpose {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    cells (transposed hg) j i=cells hg i j := by
  unfold cells
  simp only [ratio_transpose]

def ProductLine (c : Fin 3 → ShiftRep) : Prop :=
  (c 2).a*(c 0).a*(c 1).b=(c 1).a*(c 2).b*(c 0).b

theorem row_product {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) : ProductLine (cells hg i) := by
  let c := cells hg i
  have r (j : Fin 3) : (c j).ratio=ratio g i j := rep_ratio ..
  have e : (c 2).ratio*(c 0).ratio=(c 1).ratio := by rw [r,r,r,ratio_mul hg]
  have bn (j : Fin 3) : ((c j).b:ℚ)≠0 := by exact_mod_cast (c j).b_pos.ne'
  unfold ShiftRep.ratio at e
  field_simp [bn] at e
  change (c 2).a*(c 0).a*(c 1).b=(c 1).a*(c 2).b*(c 0).b
  exact_mod_cast (show ((c 2).a:ℚ)*(c 0).a*(c 1).b=(c 1).a*(c 2).b*(c 0).b by linear_combination e)

noncomputable def lineClass (c : Fin 3 → ShiftRep) := remainder (bandRad (c 2) (c 0) (c 1))

theorem line_support {c : Fin 3 → ShiftRep} (line : ProductLine c) {p : ℕ}
    (hp : p.Prime) (good : ¬p∣6) : p∣lineClass c ↔ ∃ j, p∣(c j).d := by
  have nz : lineClass c≠0 := (part_pos _ (· % 3) (by decide)).ne'
  have pos : p∣lineClass c ↔ (lineClass c).factorization p≠0 :=
    ⟨fun h => (hp.factorization_pos_of_dvd nz h).ne',Nat.dvd_of_factorization_pos⟩
  rw [pos,lineClass,remainder_digit,
    bandRad_detect _ _ _ line hp good]
  constructor
  · rintro (a|a|a)
    · exact ⟨2,a⟩
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
  · rintro ⟨j,h⟩; fin_cases j <;> tauto

/-- Each cell uses the same canonical class in its row and its column. -/
theorem crossing_divisor {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    (cells hg i j).d ∣ (6*Nat.gcd (lineClass (cells hg i)) (lineClass (cells (transposed hg) j)))^2 := by
  have nz (l : Fin 3 → ShiftRep) : lineClass l≠0 := (part_pos _ (· % 3) (by decide)).ne'
  apply one_band_bound (cells hg i j).d_ne (Nat.gcd_ne_zero_left (nz _))
  · intro p _
    change (remainder _).factorization p<3
    rw [remainder_digit]; omega
  · intro p hp pd
    by_cases six : p∣6
    · exact Or.inl six
    apply Or.inr
    apply Nat.dvd_gcd
    · exact (line_support (row_product hg i) hp six).mpr ⟨j,pd⟩
    · exact (line_support (row_product (transposed hg) j) hp six).mpr ⟨i,by rwa [cells_transpose]⟩

theorem line_class_le {c : Fin 3 → ShiftRep} {K : ℕ} (bound : ∀ j, (c j).d≤K) :
    lineClass c≤K^3 := by
  let R := bandRad (c 2) (c 0) (c 1)
  have nz : R≠0 := mul_ne_zero (mul_ne_zero (primeRad_ne _) (primeRad_ne _)) (primeRad_ne _)
  have le : remainder R≤R := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    ⟨_,decompose R nz⟩
  have rad (j : Fin 3) : primeRad (c j).d≤K := by
    apply le_trans _ (bound j)
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero (c j).d_ne)
    apply (Nat.factorization_le_iff_dvd (primeRad_ne _) (c j).d_ne).mp
    intro p
    by_cases hp : p.Prime
    · rw [primeRad_digit _ _ hp (c j).d_ne]
      split_ifs with d
      · exact hp.factorization_pos_of_dvd (c j).d_ne d
      · exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact le.trans (by
    change primeRad _*primeRad _*primeRad _≤K^3
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul (rad 2) (rad 0)) (rad 1))

noncomputable def crossing {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :=
  Nat.gcd (lineClass (cells hg i)) (lineClass (cells (transposed hg) j))

/-- Uniformly bounding the three row-column intersections on one chosen line
is equivalent to uniformly bounding its three actual shifted cube classes. -/
theorem crossing_cutoff (S : Set (Grid ℤ)) :
    (∃ K : ℕ, ∀ g∈S, ∀ hg : g∈candidates, ∃ i : Fin 3,
      (∀ j, (cells hg i j).d≤K) ∨ (∀ j, (cells hg j i).d≤K)) ↔
    (∃ L : ℕ, ∀ g∈S, ∀ hg : g∈candidates, ∃ i : Fin 3,
      (∀ j, crossing hg i j≤L) ∨ (∀ j, crossing hg j i≤L)) := by
  constructor
  · rintro ⟨K,h⟩
    refine ⟨K^3,fun g gs hg => ?_⟩
    obtain ⟨i,r|c⟩ := h g gs hg
    · exact ⟨i,Or.inl (fun j => (Nat.le_of_dvd (part_pos _ (· % 3) (by decide)) (Nat.gcd_dvd_left ..)).trans
        (line_class_le r))⟩
    · have b : ∀ j, (cells (transposed hg) i j).d≤K := fun j => (cells_transpose hg j i).symm ▸ c j
      exact ⟨i,Or.inr (fun j => (Nat.le_of_dvd (part_pos _ (· % 3) (by decide)) (Nat.gcd_dvd_right ..)).trans
        (line_class_le b))⟩
  · rintro ⟨L,h⟩
    refine ⟨(6*L)^2,fun g gs hg => ?_⟩
    have le (i j : Fin 3) (b : crossing hg i j≤L) : (cells hg i j).d≤(6*L)^2 := by
      have pos : 0<crossing hg i j := Nat.gcd_pos_of_pos_left _ (part_pos _ (· % 3) (by decide))
      exact (Nat.le_of_dvd (pow_pos (Nat.mul_pos (by decide : 0<6) pos) 2)
        (crossing_divisor hg i j)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 b) 2)
    obtain ⟨i,r|c⟩ := h g gs hg
    · exact ⟨i,Or.inl fun j => le i j (r j)⟩
    · exact ⟨i,Or.inr fun j => le j i (c j)⟩

#print axioms line_class_le
#print axioms crossing_cutoff

#print axioms part_pos
#print axioms remainder_digit
#print axioms decompose
#print axioms rep_ratio
#print axioms transposed
#print axioms ratio_transpose
#print axioms cells_transpose
#print axioms row_product
#print axioms line_support
#print axioms crossing_divisor
end OMA.SemiMagicCubes.WholeSquareSixShiftShared

