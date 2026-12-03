import WholeSquareRootPairSieveBridge
import WholeSquareRepeatedPhase

/-! Large axial primes are bounded by the square of the transverse root span. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareSplitPhase WholeSquareRepeatedPhase
open MixedGapObstruction (quad)
open scoped BigOperators

def rowWidth (g : Grid ℤ) : ℤ := g 0 2-g 0 0

private theorem top {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem width_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i j l : Fin 3) :
    g i l-g i j ≤ rowWidth g := by
  have a : g i l-g i j ≤ g i 2-g i 0 := sub_le_sub
    ((hg.2.2.1 i).monotone (by omega)) ((hg.2.2.1 i).monotone (by omega))
  apply a.trans
  by_cases z : i=0
  · subst i
    rfl
  have e := mixed_difference_pos (g 0 0) (g 0 2) (g i 0) (g i 2)
    (hg.2.1 _ _) (hg.2.2.1 0 (by decide)) (hg.2.2.2.1 0 (by omega))
    (by linarith only [AxialSearch.rectangle hg 0 i 0 2])
  unfold rowWidth
  linarith only [e]

/-- Every large prime in a vertical cube gap divides the norm of two
ordinary transverse steps. The repeated phase follows from three ratios
lying in the two nonordinary branches. -/
theorem large_prime_transverse_bound {p : ℕ} [pr : Fact p.Prime] {g : Grid ℤ}
    (hg : SortedRootGrid g) (big : g 2 2 < (p : ℤ)) (r : Fin 3)
    (hit : (p : ℤ) ∣ SixGaps.gap g r) : (p : ℤ) ≤ 3*(rowWidth g)^2 := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  have ik : i < k := by dsimp [i,k]; fin_cases r <;> decide
  have units (u v : Fin 3) : ¬ (p : ℤ) ∣ g u v := fun d =>
    ((top hg u v).trans_lt big).not_ge (Int.le_of_dvd (hg.2.1 u v) d)
  have nz (u v : Fin 3) : (g u v : ZMod p) ≠ 0 := fun h =>
    units u v ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have no_step (j : Fin 3) : ¬ (p : ℤ) ∣ verticalStep g r j := by
    intro d
    have pos : 0 < g k j-g i j := sub_pos.mpr (hg.2.2.2.1 j ik)
    have small : g k j-g i j < (p : ℤ) := by
      linarith only [top hg k j,hg.2.1 i j,big]
    exact small.not_ge (Int.le_of_dvd pos d)
  have isolated : SingleRowCollision p g r := by
    refine ⟨hit,?_,?_⟩
    · intro s ne d
      exact ne (congrArg Prod.snd (large_prime_unique pr.out hg big
        (a := (false,s)) (b := (false,r)) d hit))
    · intro s d
      have e := large_prime_unique pr.out hg big (a := (true,s)) (b := (false,r)) d hit
      have bad : true = false := congrArg Prod.fst e
      contradiction
  obtain ⟨s,equal⟩ := no_trivial_has_equal_pair hg units r isolated no_step
  let j := (indexPair s).1
  let l := (indexPair s).2
  have jl : j < l := by dsimp [j,l]; fin_cases s <;> decide
  let t := ratio p g r j
  have mul_ratio (c : Fin 3) : ratio p g r c*(g i c : ZMod p)=(g k c : ZMod p) := by
    exact div_mul_cancel₀ _ (nz i c)
  have t1 : t ≠ 1 := by
    intro h
    have eq := mul_ratio j
    change t*(g i j : ZMod p)=(g k j : ZMod p) at eq
    rw [h,one_mul] at eq
    apply no_step j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change ((g k j-g i j : ℤ) : ZMod p)=0
    rw [Int.cast_sub,← eq,sub_self]
  have tc : t^3=1 := by
    have gap : g k j^3-g i j^3=SixGaps.gap g r := by
      unfold SixGaps.gap
      linarith only [AxialSearch.rectangle hg i k 0 j]
    have d : (p : ℤ) ∣ g k j^3-g i j^3 := gap ▸ hit
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at e
    change (((g k j : ZMod p)/(g i j : ZMod p))^3 = 1)
    rw [div_pow,sub_eq_zero.mp e,div_self (pow_ne_zero _ (nz i j))]
  have tq : t^2+t+1=0 :=
    (mul_eq_zero.mp (show (t-1)*(t^2+t+1)=0 by linear_combination tc)).resolve_left
      (sub_ne_zero.mpr t1)
  let x := g i l-g i j
  let y := g k l-g k j
  have eqj : t*(g i j : ZMod p)=(g k j : ZMod p) := mul_ratio j
  have eql : t*(g i l : ZMod p)=(g k l : ZMod p) := by
    change ratio p g r j*(g i l : ZMod p)=(g k l : ZMod p)
    rw [equal]
    exact mul_ratio l
  have e : (y : ZMod p)=t*(x : ZMod p) := by
    dsimp [x,y]
    push_cast
    linear_combination eqj-eql
  have nd : (p : ℤ) ∣ quad x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold quad
    push_cast
    rw [e]
    linear_combination (x : ZMod p)^2*tq
  have xp : 0 < x := sub_pos.mpr (hg.2.2.1 i jl)
  have yp : 0 < y := sub_pos.mpr (hg.2.2.1 k jl)
  have xh : x≤rowWidth g := width_bound hg i j l
  have yh : y≤rowWidth g := width_bound hg k j l
  have W : 0≤rowWidth g := xp.le.trans xh
  apply (Int.le_of_dvd (by unfold quad; positivity) nd).trans
  unfold quad
  nlinarith only [pow_le_pow_left₀ xp.le xh 2,pow_le_pow_left₀ yp.le yh 2,
    mul_le_mul xh yh yp.le W]

private theorem axis_card {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (big : ∀ p ∈ S, g 2 2 < (p : ℤ))
    (hit : ∀ p ∈ S, ∃ r : Fin 3, (p : ℤ) ∣ SixGaps.gap g r) : S.card ≤ 3 := by
  classical
  let r (p : ℕ) := if h : p ∈ S then (hit p h).choose else 0
  have hd (p : ℕ) (h : p ∈ S) : (p : ℤ) ∣ SixGaps.gap g (r p) := by
    simp only [r,dif_pos h]
    exact (hit p h).choose_spec
  have inj : (S : Set ℕ).InjOn r := by
    intro p ap q aq eq
    exact large_primes_gap_equal (hp p ap) (hp q aq) hg (big p ap).le (big q aq).le
      (r p) (hd p ap) (eq.symm ▸ hd q aq)
  exact (Finset.card_le_card_of_injOn r (fun _ _ => Finset.mem_univ _) inj).trans_eq (by decide)

private theorem axis_product {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (big : ∀ p ∈ S, g 2 2 < (p : ℤ))
    (hit : ∀ p ∈ S, ∃ r : Fin 3, (p : ℤ) ∣ SixGaps.gap g r) :
    (∏ p ∈ S, (p : ℤ)) ≤ (min ((g 2 2)^2) (3*(rowWidth g)^2))^3 := by
  let B := min ((g 2 2)^2) (3*(rowWidth g)^2)
  have height (p : ℕ) (h : p ∈ S) : (p : ℤ) ≤ B := by
    let : Fact p.Prime := ⟨hp p h⟩
    obtain ⟨r,d⟩ := hit p h
    exact le_min (large_prime_gap_lt_square (hp p h) hg (big p h).le r d).le
      (large_prime_transverse_bound hg (big p h) r d)
  have c := axis_card hg S hp big hit
  have W : 1≤rowWidth g := by
    have e := hg.2.2.1 0 (show (0 : Fin 3)<2 by decide)
    unfold rowWidth
    omega
  have Z : 1≤g 2 2 := hg.2.1 _ _
  have b : 1≤B := le_min
    (by simpa using pow_le_pow_left₀ (by decide : (0 : ℤ)≤1) Z 2)
    (by
      have e := pow_le_pow_left₀ (by decide : (0 : ℤ)≤1) W 2
      linarith only [e])
  calc
    _ ≤ ∏ _p ∈ S, B := Finset.prod_le_prod (fun p _ => Int.natCast_nonneg p) height
    _ = B^S.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ b c

/-- The two axes may have different large primes. The shorter transverse
span lowers the product if it is sublinear in the largest root. -/
theorem large_part_span_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    largePart g ≤ (min ((g 2 2)^2) (3*(rowWidth g)^2))^3 *
      (min ((g 2 2)^2) (3*(g 2 0-g 0 0)^2))^3 := by
  classical
  let S := largePrimes g
  let row (p : ℕ) := ∃ r : Fin 3, (p : ℤ) ∣ SixGaps.gap g r
  let A := S.filter row
  let B := S.filter (fun p => ¬ row p)
  have fac : largePart g = (∏ p ∈ A, (p : ℤ))*(∏ p ∈ B, (p : ℤ)) := by
    rw [largePart_prime_product hg]
    exact (Finset.prod_filter_mul_prod_filter_not S row (fun p => (p : ℤ))).symm
  have left (p : ℕ) (h : p ∈ A) := mem_largePrimes (Finset.mem_filter.mp h).1
  have right (p : ℕ) (h : p ∈ B) := mem_largePrimes (Finset.mem_filter.mp h).1
  have ha := axis_product hg A (fun p h => (left p h).1)
    (fun p h => (left p h).2.1) (fun _ h => (Finset.mem_filter.mp h).2)
  have rev (p : ℕ) (h : p ∈ B) : ∃ r : Fin 3, (p : ℤ) ∣ SixGaps.gap (SixGaps.transpose g) r := by
    let : Fact p.Prime := ⟨(right p h).1⟩
    obtain ⟨⟨a,r⟩,d,_⟩ := large_prime_support hg (right p h).2.1 (right p h).2.2
    cases a
    · exact ((Finset.mem_filter.mp h).2 ⟨r,d⟩).elim
    · exact ⟨r,d⟩
  have hb := axis_product (AxialSearch.transpose_grid hg) B
    (fun p h => (right p h).1) (fun p h => (right p h).2.1) rev
  rw [fac]
  exact mul_le_mul ha hb
    (Finset.prod_nonneg (fun p _ => Int.natCast_nonneg p))
    (pow_nonneg (le_min (sq_nonneg _) (by positivity)) 3)

#print axioms large_prime_transverse_bound
#print axioms large_part_span_bound

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
