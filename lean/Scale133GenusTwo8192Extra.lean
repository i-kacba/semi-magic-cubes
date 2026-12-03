import Scale133GenusTwo8192Height
import Scale133GenusTwo8192P1999
import Scale133GenusTwo8192P4789
import Scale133GenusTwo8192P7393

/-! Three extra split primes fix each of the marked branches. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

open Scale133GenusTwo

abbrev gainedPrimes : ℕ := twoPrimes*1999*4789*7393

def Expanded (a b c w i j : ℕ) := Common8192 a b c w i j ∧ D1999.Rep a b c w i j ∧
  D4789.Rep a b c w i j ∧ D7393.Rep a b c w i j

theorem gained_locks {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (r : Expanded a b c w i j) : Locks gainedPrimes a b c w i j :=
  (((two_locks bg cg r.1).join (by decide +kernel : Nat.Coprime twoPrimes 1999)
    (locks_of_place valid1999 (by unfold Place.AnchorLabels; decide +kernel) bg cg r.2.1)).join
    (by decide +kernel : Nat.Coprime (twoPrimes*1999) 4789)
    (locks_of_place valid4789 (by unfold Place.AnchorLabels; decide +kernel) bg cg r.2.2.1)).join
    (by decide +kernel : Nat.Coprime (twoPrimes*1999*4789) 7393)
    (locks_of_place valid7393 (by unfold Place.AnchorLabels; decide +kernel) bg cg r.2.2.2)

variable {G : Type*} [AddCommGroup G]

structure AllMaps (R A B : G) (a b c w : ℕ) : Prop extends Maps R A B a b c w where
  p1999 : SpecializesAt D1999 R A B a b c w
  p4789 : SpecializesAt D4789 R A B a b c w
  p7393 : SpecializesAt D7393 R A B a b c w

theorem expanded_from_upper {R A B : G} {a b c w : ℕ} (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4))
    (maps : AllMaps R A B a b c w) : ∃ i j : Fin 8192, Expanded a b c w i j := by
  obtain ⟨i,j,Q,e⟩ := lift_span (span_of_upper_bound upper maps.p1321) 13 R
  change R=i.val • A+j.val • B+8192 • Q at e
  exact ⟨i,j,common8192_of_rep e maps.toMaps,at_of_maps e maps.p1999,
    at_of_maps e maps.p4789,at_of_maps e maps.p7393⟩

theorem gained_products : products gainedPrimes := by unfold products; decide +kernel

/-- Consequence of the integral row equations and the ten simultaneous local
representations, using only the certified prime factors. -/
theorem certified_divisors {a b c w i j : ℕ} (bg : b^3=a^3+152551*w^3)
    (cg : c^3=a^3+8727992*w^3) (hi : i<8192) (hj : j<8192) (r : Expanded a b c w i j) :
    78015633608859720753277∣w ∨
    103*a*b ≡ 660*c*w [MOD 330864131548608111223857009227863387] ∨
    1857*a*b ≡ 20470*c*w [MOD 330864131548608111223857009227863387] := by
  obtain ⟨co,ca,_⟩ := gained_products
  have lock := gained_locks bg cg r
  rcases row_classes8192 bg cg hi hj r.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (co.mul_dvd_of_dvd_of_dvd
      (Sieve.branchO valid1321 bg cg r.1.1.1.1.2.1 (by decide)) (lock.origin rfl rfl))
  · exact Or.inr (Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul ca).mp
      ⟨affineA128 bg cg r.1.1.1,lock.first rfl rfl⟩))
  · exact Or.inr (Or.inr ((Nat.modEq_and_modEq_iff_modEq_mul ca).mp
      ⟨affineB128 bg cg r.1.1.1,lock.second rfl rfl⟩))

/-- Denominator bound from only the certified places, the mod-two upper bound
and compatible global specializations. -/
theorem height_verified_places {R A B : G} {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) (maps : AllMaps R A B a b c w) :
    10^9<w := by
  obtain ⟨i,j,r⟩ := expanded_from_upper upper maps
  obtain ⟨a',b'⟩ := separations_of_unknown hw bg cg newA newB
  by_contra! h
  rcases certified_divisors bg cg i.isLt j.isLt r with o|a₀|b₀
  · have bd := (Nat.le_of_dvd hw o).trans h
    exact (by decide : ¬78015633608859720753277≤10^9) bd
  · have bd := abscissa_height hw bg cg (by decide : 103≤660) a' (abscissa_dvd_of_modEq a₀)
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12))))
      (by decide +kernel)
  · have bd := abscissa_height hw bg cg (by decide : 1857≤20470) b' (abscissa_dvd_of_modEq b₀)
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12))))
      (by decide +kernel)

#print axioms certified_divisors
#print axioms height_verified_places

/-- Global inputs after the five new finite certificates: the mod-two upper
bound, compatible reductions at ten primes, and three explicit residual divisors. -/
theorem height_after_five {R A B : G} {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) (maps : AllMaps R A B a b c w)
    (o : Common8192 a b c w 0 0 → restO gainedPrimes∣w)
    (a' : Common8192 a b c w 1 0 → restA gainedPrimes∣abscissaSeparation a b c w 103 660)
    (b' : Common8192 a b c w 0 1 → restB gainedPrimes∣abscissaSeparation a b c w 1857 20470) :
    10^183 < w := by
  obtain ⟨i,j,r⟩ := expanded_from_upper upper maps
  exact height_of_locks hw bg cg newA newB ⟨i,j,r.1,gained_locks bg cg r⟩ gained_products o a' b'

#print axioms gained_locks
#print axioms expanded_from_upper
#print axioms gained_products
#print axioms height_after_five

end OMA.SemiMagicCubes.Scale133Local.High
