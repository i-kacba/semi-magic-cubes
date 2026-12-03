import WholeSquareMatchedWidthDigits
import WholeSquareSplitBranchCredit
import WholeSquareMixedVandermonde
import WholeSquareWeightedSpan

/-! Digit credit in the mixed minor on a full primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedWidthCredit

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareMatchedCommonSupport
open WholeSquareMixedMinor (minor minor_pos_int)
open WholeSquareMixedHeight (outer)
open scoped BigOperators

private theorem product_ne {f : Fin 3 → ℤ} (hf : StrictMono f) : axisProduct f≠0 := by
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  exact (mul_pos (mul_pos (sub_pos.mpr (mono (hf (by decide : (0:Fin 3)<1))))
    (sub_pos.mpr (mono (hf (by decide : (1:Fin 3)<2)))))
    (sub_pos.mpr (mono (hf (by decide : (0:Fin 3)<2))))).ne'

private theorem gap_cubic_divisor {f : Fin 3 → ℤ} {D r : ℤ}
    (common : ∀ i, D ∣ f i-r) : D^3 ∣ axisProduct f := by
  have div (i j : Fin 3) : D ∣ f j^3-f i^3 := by
    rw [show f j^3-f i^3=(f j-f i)*(f j^2+f j*f i+f i^2) by ring]
    exact dvd_mul_of_dvd_left
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub (common j) (common i)) _
  simpa only [axisProduct,pow_succ,pow_zero,one_mul] using
    mul_dvd_mul (mul_dvd_mul (div 0 1) (div 1 2)) (div 0 2)

private theorem depth {p : ℕ} [Fact p.Prime] {D x : ℤ} (nz : x≠0) (h : D^3 ∣ x) :
    3*padicValInt p D+(padicValInt p x)%3≤padicValInt p x := by
  have d : (p:ℤ)^(3*padicValInt p D) ∣ x := by
    rw [mul_comm 3,pow_mul]
    exact (pow_dvd_pow_of_dvd (padicValInt_dvd D) 3).trans h
  have low := ((padicValInt_dvd_iff _ _).mp d).resolve_left nz
  omega

/-- At step primes away from three, all phases are aligned by
primitivity. The full six-gap valuation is then credited. -/
private theorem credit_step {g : Grid ℤ} (hg : g∈candidates) {D : ℤ}
    (common : ∀ i j, D ∣ g i j-g 0 0) {p : ℕ} (hp : p.Prime) (p3 : p≠3)
    (pd : (p:ℤ) ∣ D) :
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g := by
  let : Fact p.Prime := ⟨hp⟩
  have congr (i j : Fin 3) : (p:ℤ) ∣ g i j-g 0 0 := pd.trans (common i j)
  have units (i j : Fin 3) : ¬ (p:ℤ) ∣ g i j := by
    intro z
    have rr : (p:ℤ) ∣ g 0 0 := by
      simpa only [sub_sub_cancel] using dvd_sub z (congr i j)
    exact hg.2 p hp fun k l => by simpa only [sub_add_cancel] using dvd_add (congr k l) rr
  have eq (i j k l : Fin 3) : (g i j:ZMod p)=(g k l:ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub (congr k l) (congr i j))
  exact (WholeSquareSplitBranchCredit.global_credit hp p3 hg.1.2.2.2.2 units
    (fun i j k l _ => eq i j k l)).1

def digitWeight (g : Grid ℤ) (p : ℕ) : ℕ :=
  (padicValInt p (horizontal g))%3+(padicValInt p (vertical g))%3

/-- This includes the full charge at primes where the two digits
differ, even if a prime occurs on only one axis. -/
theorem digit_credit {g : Grid ℤ} (hg : g∈candidates) {D Q : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (mq : minor g=D^6*Q) {p : ℕ}
    (hp : p.Prime) (p3 : p≠3)
    (eligible : (p:ℤ) ∣ D ∨ (p%3=2 ∧ ∀ i j, ¬ (p:ℤ) ∣ g i j)) :
    (p:ℤ)^digitWeight g p ∣ Q := by
  let : Fact p.Prime := ⟨hp⟩
  have credit : (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g := by
    rcases eligible with d|⟨hi,un⟩
    · exact credit_step hg common hp p3 d
    · exact WholeSquareMixedVandermonde.inert_unit_credit hp hi hg.1.2.2.2.2 un
  have split : SixGaps.gapProduct g=vertical g*horizontal g := by
    rw [←WholeSquareAffineMinorExact.cube_spacings]
    unfold vertical horizontal axisProduct CompatibleGap.vdm
    ring
  have hn : horizontal g≠0 := product_ne (hg.1.2.2.1 0)
  have vn : vertical g≠0 := product_ne (hg.1.2.2.2.1 0)
  have h : 3*padicValInt p D+padicValInt p (horizontal g)%3≤padicValInt p (horizontal g) :=
    depth hn (gap_cubic_divisor (common 0))
  have v : 3*padicValInt p D+padicValInt p (vertical g)%3≤padicValInt p (vertical g) :=
    depth vn (gap_cubic_divisor (fun i => common i 0))
  have qn : Q≠0 := by
    intro z
    have w := minor_pos_int hg.1
    rw [mq,z,mul_zero] at w
    exact (lt_irrefl _ w)
  have vl := ((padicValInt_dvd_iff _ _).mp credit).resolve_left (minor_pos_int hg.1).ne'
  rw [split,padicValInt.mul vn hn,mq,padicValInt.mul (pow_ne_zero _ dp.ne') qn,
    WholeSquareBlackboard.padicValInt_pow dp.ne'] at vl
  apply (padicValInt_dvd_iff _ _).mpr
  right
  unfold digitWeight
  omega

private theorem width_bound {g : Grid ℤ} (hg : SortedRootGrid g) {D N B : ℤ} (dp : 0<D)
    (width : g 2 2-g 0 0=D*N) (low : D^6*B ≤ minor g) : 4*D^4*B<N^2 := by
  have lt : (0:Fin 3)<2 := by decide
  have sp : 0<outer g := mixed_difference_pos _ _ _ _ (hg.2.1 0 0)
    (hg.2.2.1 0 lt) (hg.2.2.2.1 0 lt)
    (by linarith only [AxialSearch.rectangle hg 0 2 0 2])
  have sw : outer g<g 2 2-g 0 0 := by
    dsimp [outer]
    linarith only [hg.2.2.1 2 lt,hg.2.2.2.1 2 lt]
  have strict := (WholeSquareWeightedSpan.minor_le hg).trans_lt
    (pow_lt_pow_left₀ sw sp.le (by decide : 2≠0))
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 2)).mp
  rw [width] at strict
  calc
    (4*D^4*B)*D^2 = 4*(D^6*B) := by ring
    _ ≤ 4*minor g := by linarith only [low]
    _ < (D*N)^2 := strict
    _ = _ := by ring

/-- The selected part of the cubefree product is bounded in normalized
width, even when its primes are disjoint from the width. -/
theorem weighted_product {g : Grid ℤ} (hg : g∈candidates) {D N : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (width : g 2 2-g 0 0=D*N) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (p3 : 3∉S)
    (eligible : ∀ p∈S, (p:ℤ) ∣ D ∨ (p%3=2 ∧ ∀ i j, ¬ (p:ℤ) ∣ g i j)) :
    let B := ∏ p∈S, (p:ℤ)^digitWeight g p
    D^6*B ∣ minor g ∧ 4*D^4*B<N^2 := by
  dsimp only
  obtain ⟨Q,hQ⟩ := WholeSquareAffineMinorExact.grid_credit hg common
  have d := DeterminantCredit.combine_primes (digitWeight g) hp
    (fun p ps => digit_credit hg dp common hQ (hp p ps) (fun e => p3 (e ▸ ps)) (eligible p ps))
  have z : D^6*(∏ p∈S, (p:ℤ)^digitWeight g p) ∣ minor g := by
    rw [hQ]
    exact mul_dvd_mul_left _ d
  exact ⟨z,width_bound hg.1 dp width (Int.le_of_dvd (minor_pos_int hg.1) z)⟩

/-- If every selected prime occurs on both axes its radical must be
strictly smaller than N/(2D²). -/
theorem double_support_width {g : Grid ℤ} (hg : g∈candidates) {D N : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (width : g 2 2-g 0 0=D*N) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (p3 : 3∉S)
    (eligible : ∀ p∈S, (p:ℤ) ∣ D ∨ (p%3=2 ∧ ∀ i j, ¬ (p:ℤ) ∣ g i j))
    (some : ∀ p∈S, 2≤digitWeight g p) :
    2*D^2*(∏ p∈S, (p:ℤ))<N := by
  let P := ∏ p∈S, (p:ℤ)
  obtain ⟨Q,hQ⟩ := WholeSquareAffineMinorExact.grid_credit hg common
  have d := DeterminantCredit.combine_primes (fun _ => 2) hp
    (fun p ps => (pow_dvd_pow _ (some p ps)).trans
      (digit_credit hg dp common hQ (hp p ps) (fun e => p3 (e ▸ ps)) (eligible p ps)))
  have dz : D^6*P^2 ∣ minor g := by
    rw [hQ,show P^2=(∏ p∈S,(p:ℤ)^2) by rw [←Finset.prod_pow]]
    exact mul_dvd_mul_left _ d
  have h := width_bound hg.1 dp width (Int.le_of_dvd (minor_pos_int hg.1) dz)
  have lt : (0:Fin 3) < 2 := by decide
  have wp : 0 < D*N := by
    rw [←width]
    exact sub_pos.mpr ((hg.1.2.2.1 0 lt).trans (hg.1.2.2.2.1 2 lt))
  have np : 0 < N := pos_of_mul_pos_right wp dp.le
  change 2*D^2*P<N
  by_contra! e
  have k := pow_le_pow_left₀ np.le e 2
  nlinarith only [k,h]

/-- The selected simple-width primes divide both the physical width
and the product of the two cubefree axial representatives. -/
theorem simple_width_product {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dp : 0<D) (nn : N≠0) (width : g 2 2-g 0 0=D*N)
    (s : WholeSquareMatchedWidthDigits.ScaledGaps g D) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (depthOne : ∀ p∈S, padicValInt p N=1)
    (unit : ∀ p∈S, ¬ (p:ℤ) ∣ 3*(g 0 0)^2)
    (ua : ∀ p∈S, ¬ (p:ℤ) ∣ s.a) (uc : ∀ p∈S, ¬ (p:ℤ) ∣ s.c)
    (collide : ∀ p∈S, 0<padicValInt p (WholeSquareMatchedWidthDigits.H s)) :
    let R := ∏ p∈S, (p:ℤ)
    R ∣ N ∧ R ∣ (∏ p∈S, (p:ℤ)^digitWeight g p) := by
  constructor
  · simpa only [pow_one] using DeterminantCredit.combine_primes (fun _ => 1) hp (fun p ps => by
      let : Fact p.Prime := ⟨hp p ps⟩
      rw [←depthOne p ps]
      exact padicValInt_dvd N)
  · apply Finset.prod_dvd_prod_of_dvd
    intro p ps
    let : Fact p.Prime := ⟨hp p ps⟩
    have d := WholeSquareMatchedWidthDigits.simple_width_digit hg dp nn width s
      (depthOne p ps) (unit p ps) (ua p ps) (uc p ps) (collide p ps)
    apply dvd_pow_self
    unfold digitWeight
    rcases d with d|d <;> omega

#print axioms digit_credit
#print axioms weighted_product
#print axioms double_support_width
#print axioms simple_width_product

end OMA.SemiMagicCubes.WholeSquareMatchedWidthCredit
