import SixGapSharpness
import AdditiveGrid

/-! One additive integer grid whose cells are cubes at every prime dividing a prescribed modulus. -/

namespace OMA.SemiMagicCubes.SimultaneousLocal

open SixGapSharpness

/-- The cube root can be chosen with initial approximation `1+3s` modulo 9. -/
theorem cube_one_add_nine (s : ℤ) : ∃ x : ℤ_[3], x^3 = ((1+9*s : ℤ) : ℤ_[3]) := by
  apply cube_of_mod_27 (a := 1+3*s)
  · rintro ⟨k,hk⟩; omega
  · exact ⟨s^2+s^3,by ring⟩

def value (m : ℕ) (i j : Fin 3) : ℤ :=
  1+3*(m:ℤ)*((i.val:ℤ)+3*(j.val:ℤ))

/-- The same nine positive, distinct integers have roots in every indicated local ring. -/
theorem simultaneous_modulus (m : ℕ) (hm : 0 < m) :
    SixGapSharpness.IsAdditive (value m) ∧ (∀ i j, 0 < value m i j) ∧
    (value m).Injective2 ∧ value m 0 0 = 1 ∧
    ∀ p : ℕ, ∀ _ : Fact p.Prime, p ∣ m →
      ∀ i j, ∃ x : ℤ_[p], x^3=(value m i j : ℤ_[p]) := by
  have step : 0 < 3*(m:ℤ) := by positivity
  refine ⟨?_,?_,?_,by simp [value],?_⟩
  · intro i j; simp [value]; ring
  · intro i j; dsimp [value]; positivity
  · intro i k j l eq
    have e := mul_left_cancel₀ step.ne' (add_left_cancel eq)
    change (i.val:ℤ)+3*(j.val:ℤ)=(k.val:ℤ)+3*(l.val:ℤ) at e
    have hi := i.isLt
    have hk := k.isLt
    constructor <;> apply Fin.ext <;> omega
  · intro p hp hpm i j
    by_cases h3 : p=3
    · subst p
      obtain ⟨k,hk⟩ := hpm
      rw [hk]
      convert cube_one_add_nine ((k:ℤ)*((i.val:ℤ)+3*(j.val:ℤ))) using 3
      simp [value]
      ring
    · apply cube_of_mod_p (a := 1)
      · simp only [one_pow,mul_one]
        exact_mod_cast (show ¬p ∣ 3 from fun h =>
          h3 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h))
      · obtain ⟨k,hk⟩ := hpm
        refine ⟨-3*(k:ℤ)*((i.val:ℤ)+3*(j.val:ℤ)),?_⟩
        rw [hk]; simp [value]; ring

/-- In particular every finite set of primes admits a common integer value grid. -/
theorem simultaneous_finite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ y : Fin 3 → Fin 3 → ℤ, SixGapSharpness.IsAdditive y ∧ (∀ i j, 0 < y i j) ∧ y.Injective2 ∧ y 0 0=1 ∧
      ∀ p ∈ S, ∀ _ : Fact p.Prime, ∀ i j, ∃ x : ℤ_[p], x^3=(y i j : ℤ_[p]) := by
  obtain ⟨ha,hpos,hinj,hone,hloc⟩ := simultaneous_modulus (∏ p ∈ S, p)
    (Finset.prod_pos fun p hp => (hS p hp).pos)
  exact ⟨_,ha,hpos,hinj,hone,fun p hp inst => hloc p inst (Finset.dvd_prod_of_mem _ hp)⟩

/-- The same positive integer square has equal sums in all six lines and nine
distinct entries which are cubes at every prescribed prime. -/
theorem simultaneous_square (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ (m : Fin 3 → Fin 3 → ℕ) (t : ℕ), m.Injective2 ∧ (∀ i j, 0 < m i j) ∧
      (∀ i, ∑ j, m i j = t) ∧ (∀ j, ∑ i, m i j = t) ∧ m 1 0 = 1 ∧
      ∀ p ∈ S, ∀ _ : Fact p.Prime, ∀ i j, ∃ x : ℤ_[p], x^3=(m i j : ℤ_[p]) := by
  obtain ⟨y,ha,hpos,hinj,hone,hlocal⟩ := simultaneous_finite S hS
  let n := fun i j => (y i j).toNat
  have cast (i j : Fin 3) : (n i j : ℤ) = y i j := Int.toNat_of_nonneg (hpos i j).le
  have add : OMA.SemiMagicCubes.IsAdditive n := by
    intro i j
    have e := ha i j
    zify
    simp only [cast]
    exact e
  obtain ⟨hr,hc⟩ := toSquare_semiMagic add
  refine ⟨toSquare n,_,?_,?_,hr,hc,?_,?_⟩
  · intro i k j l e
    change n (cell (i,j)).1 (cell (i,j)).2 = n (cell (k,l)).1 (cell (k,l)).2 at e
    have eq := congrArg (Nat.cast : ℕ → ℤ) e
    simp only [cast] at eq
    obtain ⟨e1,e2⟩ := hinj eq
    exact Prod.mk_inj.mp (cell.injective (Prod.ext e1 e2))
  · intro i j
    change 0 < (y (cell (i,j)).1 (cell (i,j)).2).toNat
    have h := hpos (cell (i,j)).1 (cell (i,j)).2
    omega
  · change (y 0 0).toNat = 1
    rw [hone]; decide
  · intro p hp inst i j
    obtain ⟨z,hz⟩ := hlocal p hp inst (cell (i,j)).1 (cell (i,j)).2
    refine ⟨z,hz.trans ?_⟩
    change (y _ _ : ℤ_[p]) = (n _ _ : ℤ_[p])
    rw [← cast (cell (i,j)).1 (cell (i,j)).2]
    norm_cast

#print axioms simultaneous_square
#print axioms cube_one_add_nine
#print axioms simultaneous_modulus
#print axioms simultaneous_finite

end OMA.SemiMagicCubes.SimultaneousLocal
