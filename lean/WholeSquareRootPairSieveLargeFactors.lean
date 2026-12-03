import WholeSquareSplitPhase
import WholeSquareRootPairSieveIsolation

/-! A large prime above the largest root has multiplicity one on an axial gap. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareSplitPhase
open MixedGapObstruction (quad)

private theorem top {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

/-- The three increasing norms give a stronger height bound for every
common divisor than using the height of any one norm alone. -/
theorem common_norm_lt_square {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3)
    {m : ℤ} (mp : 0 < m) (dv : ∀ j, m ∣ rowNorm g r j) : m < (g 2 2)^2 := by
  have lt : (indexPair r).1 < (indexPair r).2 := by fin_cases r <;> decide
  have inc := norm_strictMono hg r
  let x := g (indexPair r).1 2
  let y := g (indexPair r).2 2
  let Z := g 2 2
  have xp : 0 < x := hg.2.1 _ _
  have yp : 0 < y := hg.2.1 _ _
  have zp : 0 < Z := hg.2.1 _ _
  have xy : x < y := hg.2.2.2.1 2 lt
  have yz : y ≤ Z := top hg _ _
  have xz : x < Z := xy.trans_le yz
  have cap : rowNorm g r 2 < 3*Z^2 := by
    change x^2+x*y+y^2 < 3*Z^2
    nlinarith only [pow_lt_pow_left₀ xz xp.le (by decide : (2 : ℕ) ≠ 0),
      pow_le_pow_left₀ yp.le yz 2,mul_le_mul xz.le yz yp.le zp.le]
  obtain ⟨a,ha⟩ := dv 0
  obtain ⟨b,hb⟩ := dv 1
  obtain ⟨c,hc⟩ := dv 2
  have v0 : 0 < rowNorm g r 0 := by
    have a := hg.2.1 (indexPair r).1 0
    have b := hg.2.1 (indexPair r).2 0
    unfold rowNorm quad
    positivity
  have ap : 0 < a := pos_of_mul_pos_right (ha ▸ v0) mp.le
  have ab : a < b := (mul_lt_mul_iff_right₀ mp).mp (by
    rw [← ha,← hb]
    exact inc (by decide : (0 : Fin 3)<1))
  have bc : b < c := (mul_lt_mul_iff_right₀ mp).mp (by
    rw [← hb,← hc]
    exact inc (by decide : (1 : Fin 3)<2))
  have three : 3 ≤ c := by omega
  have le : m*3 ≤ rowNorm g r 2 := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left three mp.le
  linarith only [cap,le]

private theorem large_power_dvd_norm {p n : ℕ} (hp : p.Prime) {g : Grid ℤ}
    (hg : SortedRootGrid g) (big : g 2 2 ≤ (p : ℤ)) (r j : Fin 3)
    (d : (p : ℤ)^n ∣ SixGaps.gap g r) : (p : ℤ)^n ∣ rowNorm g r j := by
  let x := g (indexPair r).1 j
  let y := g (indexPair r).2 j
  have xp : 0 < x := hg.2.1 _ _
  have step : 0 < y-x := sub_pos.mpr (hg.2.2.2.1 j (by fin_cases r <;> decide))
  have small : y-x < p := by
    have yb : y ≤ g 2 2 := top hg _ _
    linarith only [yb,big,xp]
  have nd : ¬ (p : ℤ) ∣ y-x := fun d => small.not_ge (Int.le_of_dvd step d)
  have eq : SixGaps.gap g r = (y-x)*rowNorm g r j := by
    unfold SixGaps.gap
    have e : y^3-x^3 = (y-x)*rowNorm g r j := by
      unfold rowNorm quad
      dsimp [x,y]
      ring
    rw [← e]
    dsimp [x,y]
    linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]
  apply (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr nd).pow_left).dvd_of_dvd_mul_right
  rw [mul_comm,← eq]
  exact d

theorem large_prime_gap_squarefree {p : ℕ} (hp : p.Prime) {g : Grid ℤ}
    (hg : SortedRootGrid g) (big : g 2 2 ≤ (p : ℤ)) (r : Fin 3) :
    ¬ (p : ℤ)^2 ∣ SixGaps.gap g r := by
  intro d
  have pp : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have lt := common_norm_lt_square hg r (pow_pos pp 2)
    (fun j => large_power_dvd_norm hp hg big r j d)
  exact lt.not_ge (pow_le_pow_left₀ (hg.2.1 2 2).le big 2)

theorem large_prime_gap_lt_square {p : ℕ} (hp : p.Prime) {g : Grid ℤ}
    (hg : SortedRootGrid g) (big : g 2 2 ≤ (p : ℤ)) (r : Fin 3)
    (d : (p : ℤ) ∣ SixGaps.gap g r) : (p : ℤ) < (g 2 2)^2 := by
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  apply common_norm_lt_square hg r pp
  intro j
  simpa only [pow_one] using large_power_dvd_norm (n := 1) hp hg big r j (by
    simpa only [pow_one] using d)

theorem large_primes_gap_equal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {g : Grid ℤ} (hg : SortedRootGrid g) (bigp : g 2 2 ≤ (p : ℤ)) (bigq : g 2 2 ≤ (q : ℤ))
    (r : Fin 3) (dp : (p : ℤ) ∣ SixGaps.gap g r) (dq : (q : ℤ) ∣ SixGaps.gap g r) :
    p=q := by
  by_contra ne
  have cop : IsCoprime (p : ℤ) (q : ℤ) := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    intro d
    have h : p ∣ q := by exact_mod_cast d
    exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have upp (j : Fin 3) : (p : ℤ) ∣ rowNorm g r j := by
    simpa only [pow_one] using large_power_dvd_norm (n := 1) hp hg bigp r j (by simpa only [pow_one] using dp)
  have upq (j : Fin 3) : (q : ℤ) ∣ rowNorm g r j := by
    simpa only [pow_one] using large_power_dvd_norm (n := 1) hq hg bigq r j (by simpa only [pow_one] using dq)
  have pp : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have qp : (0 : ℤ)<q := by exact_mod_cast hq.pos
  have lt := common_norm_lt_square hg r (mul_pos pp qp)
    (fun j => cop.mul_dvd (upp j) (upq j))
  exact lt.not_ge (by
    rw [pow_two]
    exact mul_le_mul bigp bigq (hg.2.1 2 2).le pp.le)

theorem large_prime_depth_one {p : ℕ} [pr : Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (big : g 2 2 < (p : ℤ)) (hit : (p : ℤ) ∣ SixGaps.gapProduct g) :
    padicValInt p (SixGaps.gapProduct g) = 1 := by
  obtain ⟨a,_,_,val,_⟩ := large_prime_support hg big hit
  have square : ¬ (p : ℤ)^2 ∣ axialGap g a := by
    rcases a with ⟨a,r⟩
    cases a
    · exact large_prime_gap_squarefree pr.out hg big.le r
    · exact large_prime_gap_squarefree pr.out (AxialSearch.transpose_grid hg) big.le r
  have dz := (ResidualGapProduct.gapProduct_pos hg).ne'
  have hit' : (p : ℤ)^1 ∣ SixGaps.gapProduct g := by simpa only [pow_one] using hit
  have lo : 1 ≤ padicValInt p (SixGaps.gapProduct g) :=
    ((padicValInt_dvd_iff _ _).mp hit').resolve_left dz
  have hi : ¬ 2 ≤ padicValInt p (SixGaps.gapProduct g) := by
    rw [val]
    exact fun h => square ((padicValInt_dvd_iff _ _).mpr (Or.inr h))
  omega

theorem large_support_card {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (big : ∀ p ∈ S, g 2 2 < (p : ℤ))
    (hit : ∀ p ∈ S, (p : ℤ) ∣ SixGaps.gapProduct g) : S.card ≤ 6 := by
  classical
  have ex (p : ℕ) (h : p ∈ S) : ∃ a : Bool × Fin 3, (p : ℤ) ∣ axialGap g a := by
    let : Fact p.Prime := ⟨hp p h⟩
    obtain ⟨a,da,_⟩ := large_prime_support hg (big p h) (hit p h)
    exact ⟨a,da⟩
  let mark (p : ℕ) : Bool × Fin 3 := if h : p ∈ S then (ex p h).choose else (false,0)
  have dv (p : ℕ) (h : p ∈ S) : (p : ℤ) ∣ axialGap g (mark p) := by
    simp only [mark,dif_pos h]
    exact (ex p h).choose_spec
  have inj : (S : Set ℕ).InjOn mark := by
    intro p ap q aq eq
    have dp := dv p ap
    have dq := dv q aq
    rw [← eq] at dq
    cases h : mark p with
    | mk a r =>
      rw [h] at dp dq
      cases a
      · exact large_primes_gap_equal (hp p ap) (hp q aq) hg (big p ap).le (big q aq).le r dp dq
      · exact large_primes_gap_equal (hp p ap) (hp q aq) (AxialSearch.transpose_grid hg)
          (big p ap).le (big q aq).le r dp dq
  exact (Finset.card_le_card_of_injOn mark (fun _ _ => Finset.mem_univ _) inj).trans_eq (by decide)

#print axioms common_norm_lt_square
#print axioms large_prime_gap_squarefree
#print axioms large_prime_gap_lt_square
#print axioms large_primes_gap_equal
#print axioms large_prime_depth_one
#print axioms large_support_card

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
