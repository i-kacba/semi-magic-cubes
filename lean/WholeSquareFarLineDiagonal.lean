import WholeSquareSplitPhase
import DeterminantCredit

/-! A common power in two colliding axes forces an ordinary diagonal
agreement in their intersection when all four edges have zero agreements. -/
namespace OMA.SemiMagicCubes.WholeSquareFarLineDiagonal

open ResearchClaims

variable {p : ℕ} [prime : Fact p.Prime]

private theorem lift_difference {a b : ℤ} {n : ℕ} (p3 : p ≠ 3)
    (u : (a : ZMod p) ≠ 0) (e : (a : ZMod p) = b)
    (h : (p : ℤ)^n ∣ b^3-a^3) : (p : ℤ)^n ∣ b-a := by
  have three : (3 : ZMod p) ≠ 0 := by
    intro z
    have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast z)
    exact p3 ((Nat.prime_dvd_prime_iff_eq prime.out Nat.prime_three).mp d)
  let N := b^2 + b*a + a^2
  have unit : ¬ (p : ℤ) ∣ N := by
    intro d
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr d
    dsimp only [N] at z
    push_cast at z
    rw [← e] at z
    apply mul_ne_zero three (pow_ne_zero 2 u)
    linear_combination z
  have f : b^3-a^3 = (b-a)*N := by dsimp only [N]; ring
  rw [f] at h
  exact ((Nat.prime_iff_prime_int.mp prime.out).coprime_iff_not_dvd.mpr unit).pow_left.dvd_of_dvd_mul_right h

private theorem diagonal_eq {F : Type*} [Field F] {a b c d : F}
    (ab : a^3 = b^3) (ac : a^3 = c^3) (bd : b^3 = d^3)
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : a = d ∨ b = c := by
  by_cases e : b = c
  · exact Or.inr e
  left
  have norm {x y : F} (h : x^3 = y^3) (ne : x ≠ y) : x^2+x*y+y^2=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2)=0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr ne
  have sum {x : F} (xb : x^3 = b^3) (xc : x^3 = c^3) (nb : x ≠ b) (nc : x ≠ c) :
      x+b+c = 0 := by
    apply (mul_eq_zero.mp (show (b-c)*(x+b+c)=0 by
      linear_combination norm xb nb - norm xc nc)).resolve_left
    exact sub_ne_zero.mpr e
  have va := sum ab ac hab hac
  have vd := sum bd.symm (bd.symm.trans (ab.symm.trans ac)) hbd.symm hcd.symm
  linear_combination va - vd

/-- Transverse zero-match powers can be charged to the ordinary diagonal
differences of the actual integral intersection rectangle. -/
theorem common_power_diagonal {g : Grid ℤ} (hg : SortedRootGrid g) (p3 : p ≠ 3)
    (i k j l : Fin 3) {n : ℕ} (hn : 0 < n)
    (hv : (p : ℤ)^n ∣ g k j^3-g i j^3) (hh : (p : ℤ)^n ∣ g i l^3-g i j^3)
    (u : (g i j : ZMod p) ≠ 0)
    (top : (g i j : ZMod p) ≠ g i l) (left : (g i j : ZMod p) ≠ g k j)
    (right : (g i l : ZMod p) ≠ g k l) (bottom : (g k j : ZMod p) ≠ g k l) :
    (p : ℤ)^n ∣ g k l-g i j ∨ (p : ℤ)^n ∣ g k j-g i l := by
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  change (p:ℤ)^n ∣ d-a ∨ (p:ℤ)^n ∣ c-b
  have square : a^3+d^3=c^3+b^3 := AxialSearch.rectangle hg i k j l
  have bd : (p : ℤ)^n ∣ d^3-b^3 := by
    rw [show d^3-b^3=c^3-a^3 by linear_combination square]
    exact hv
  have ad : (p : ℤ)^n ∣ d^3-a^3 := by
    rw [show d^3-a^3=(d^3-b^3)+(b^3-a^3) by ring]
    exact dvd_add bd hh
  have bc : (p : ℤ)^n ∣ c^3-b^3 := by
    rw [show c^3-b^3=(c^3-a^3)-(b^3-a^3) by ring]
    exact dvd_sub hv hh
  have red {x y : ℤ} (h : (p:ℤ)^n ∣ y^3-x^3) : (x : ZMod p)^3 = (y : ZMod p)^3 := by
    have h' := (dvd_pow (dvd_refl (p:ℤ)) hn.ne').trans h
    simpa only [Int.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr h'
  have bunit : (b : ZMod p) ≠ 0 := by
    intro e
    have za := red hh
    change (a : ZMod p)^3 = (b : ZMod p)^3 at za
    rw [e,zero_pow (by decide : 3 ≠ 0)] at za
    exact pow_ne_zero 3 u za
  rcases diagonal_eq (red hh) (red hv) (red bd) top left right bottom with e | e
  · exact Or.inl (lift_difference p3 u e ad)
  · exact Or.inr (lift_difference p3 bunit e bc)

/-- In an actual integral grid a single shared zero-match power is smaller
than the largest root. The two diagonal differences are nonzero by
injectivity of the grid. -/
theorem common_power_lt_height {g : Grid ℤ} (hg : SortedRootGrid g) (p3 : p ≠ 3)
    {i k j l : Fin 3} (ik : i ≠ k) {n : ℕ} (hn : 0 < n)
    (hv : (p : ℤ)^n ∣ g k j^3-g i j^3) (hh : (p : ℤ)^n ∣ g i l^3-g i j^3)
    (u : (g i j : ZMod p) ≠ 0)
    (top : (g i j : ZMod p) ≠ g i l) (left : (g i j : ZMod p) ≠ g k j)
    (right : (g i l : ZMod p) ≠ g k l) (bottom : (g k j : ZMod p) ≠ g k l) :
    (p : ℤ)^n < g 2 2 := by
  have root_le (r s : Fin 3) : g r s ≤ g 2 2 :=
    ((hg.2.2.1 r).monotone (show s ≤ 2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show r ≤ 2 by omega))
  have bound {r s : Fin 3} (hd : (p : ℤ)^n ∣ g k r-g i s) : (p : ℤ)^n < g 2 2 := by
    have ne : g i s ≠ g k r := fun h => ik (hg.1 h).1
    rcases lt_or_gt_of_ne ne with h | h
    · have power := Int.le_of_dvd (sub_pos.mpr h) hd
      linarith only [power,root_le k r,hg.2.1 i s]
    · have h' : (p : ℤ)^n ∣ g i s-g k r := by
        simpa only [neg_sub] using (dvd_neg.mpr hd : (p : ℤ)^n ∣ -(g k r-g i s))
      have power := Int.le_of_dvd (sub_pos.mpr h) h'
      linarith only [power,root_le i s,hg.2.1 k r]
  rcases common_power_diagonal hg p3 i k j l hn hv hh u top left right bottom with h | h
  · exact bound h
  · exact bound h

/-- Over any finite set of such primes, the product of the common powers
divides the product of the two ordinary differences. The exponents may
vary independently and can be taken as the minima of the two gap depths. -/
theorem common_power_product {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3)
    {S : Finset ℕ} (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) (p3 : ∀ p ∈ S, p ≠ 3)
    (hv : ∀ p ∈ S, (p : ℤ)^e p ∣ g k j^3-g i j^3)
    (hh : ∀ p ∈ S, (p : ℤ)^e p ∣ g i l^3-g i j^3)
    (u : ∀ p ∈ S, (g i j : ZMod p) ≠ 0)
    (top : ∀ p ∈ S, (g i j : ZMod p) ≠ g i l)
    (left : ∀ p ∈ S, (g i j : ZMod p) ≠ g k j)
    (right : ∀ p ∈ S, (g i l : ZMod p) ≠ g k l)
    (bottom : ∀ p ∈ S, (g k j : ZMod p) ≠ g k l) :
    (∏ p ∈ S, (p : ℤ)^e p) ∣ (g k l-g i j)*(g k j-g i l) := by
  apply DeterminantCredit.combine_primes e hp
  intro p h
  by_cases en : 0 < e p
  · let : Fact p.Prime := ⟨hp p h⟩
    rcases common_power_diagonal hg (p3 p h) i k j l en (hv p h) (hh p h)
        (u p h) (top p h) (left p h) (right p h) (bottom p h) with l | r
    · exact dvd_mul_of_dvd_left l _
    · exact dvd_mul_of_dvd_right r _
  · rw [show e p = 0 by omega,pow_zero]
    exact one_dvd _

#print axioms common_power_diagonal
#print axioms common_power_lt_height
#print axioms common_power_product

end OMA.SemiMagicCubes.WholeSquareFarLineDiagonal
