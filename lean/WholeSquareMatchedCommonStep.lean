import WholeSquareMatchedCommonSupport
import WholeSquareAffineMinorFactors
import WholeSquareMatchedAxisBridge

/-! Common twist digits at primes already dividing the ordinary root step. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedCommonStep

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedMinor (minor minor_pos_int)
open WholeSquareMatchedCommonSupport
open WholeSquareAffineMinorBlocks (gridCredit axisCredit)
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

private theorem depth {p : ℕ} [Fact p.Prime] {D x : ℤ} (nz : x≠0) (h : D^3 ∣ x)
    (digit : padicValInt p x%3≠0) : 3*padicValInt p D+1≤padicValInt p x := by
  have d : (p:ℤ)^(3*padicValInt p D) ∣ x := by
    rw [mul_comm 3,pow_mul]
    exact (pow_dvd_pow_of_dvd (padicValInt_dvd D) 3).trans h
  have low := ((padicValInt_dvd_iff _ _).mp d).resolve_left nz
  omega

/-- At each prime of the root step other than three, common nonzero
axis digits contribute two extra powers beyond the sixth step power. -/
theorem step_prime_square {g : Grid ℤ} (hg : g∈candidates) {D Q : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (mq : minor g=D^6*Q) {p : ℕ}
    (hp : p.Prime) (p3 : p≠3) (pd : (p:ℤ) ∣ D) (dig : commonDigit g p) :
    (p:ℤ)^2 ∣ Q := by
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
  have er (i k : Fin 3) : (fun j => (g i j:ZMod p))=(fun j => (g k j:ZMod p)) :=
    funext fun j => eq i j k j
  have ec (j l : Fin 3) : (fun i => (g i j:ZMod p))=(fun i => (g i l:ZMod p)) :=
    funext fun i => eq i j i l
  have all : gridCredit p g = padicValInt p (SixGaps.gapProduct g) := by
    rw [ResidualGapProduct.val_gapProduct hg.1, ResidualGapProduct.rows_sum, ResidualGapProduct.cols_sum]
    simp only [gridCredit,axisCredit,if_pos (er 1 0),if_pos (er 2 0),if_pos (er 2 1),
      if_pos (ec 1 0),if_pos (ec 2 0),if_pos (ec 2 1),Matrix.of_apply,Matrix.transpose_apply]
  have capt := WholeSquareAffineMinorFactors.local_dvd hp hg.1
  unfold WholeSquareAffineMinorFactors.exponent at capt
  simp only [if_pos units,if_neg p3,all,ite_self] at capt
  have dd : (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ minor g :=
    capt.trans (Int.gcd_dvd_right _ _)
  have split : SixGaps.gapProduct g=vertical g*horizontal g := by
    rw [←WholeSquareAffineMinorExact.cube_spacings]
    unfold vertical horizontal axisProduct CompatibleGap.vdm
    ring
  have hn : horizontal g≠0 := product_ne (hg.1.2.2.1 0)
  have vn : vertical g≠0 := product_ne (hg.1.2.2.2.1 0)
  have h : 3*padicValInt p D+1≤padicValInt p (horizontal g) :=
    depth hn (gap_cubic_divisor (common 0)) dig.1
  have v : 3*padicValInt p D+1≤padicValInt p (vertical g) :=
    depth vn (gap_cubic_divisor (fun i => common i 0)) (dig.2 ▸ dig.1)
  have qn : Q≠0 := by
    intro z
    have w := minor_pos_int hg.1
    rw [mq,z,mul_zero] at w
    exact (lt_irrefl _ w)
  have vl := ((padicValInt_dvd_iff _ _).mp dd).resolve_left (minor_pos_int hg.1).ne'
  rw [split,padicValInt.mul vn hn,mq,padicValInt.mul (pow_ne_zero _ dp.ne') qn,
    WholeSquareBlackboard.padicValInt_pow dp.ne'] at vl
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

theorem step_product_square {g : Grid ℤ} (hg : g∈candidates) {D Q : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (mq : minor g=D^6*Q) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (p3 : 3∉S)
    (pd : ∀ p∈S, (p:ℤ) ∣ D) (dig : ∀ p∈S, commonDigit g p) :
    (∏ p∈S, (p:ℤ)^2) ∣ Q := by
  apply DeterminantCredit.combine_primes _ hp
  intro p ps
  exact step_prime_square hg dp common mq (hp p ps) (fun e => p3 (e ▸ ps)) (pd p ps) (dig p ps)

/-- The two credits coexist in the same integer quotient. -/
theorem joint_product {g : Grid ℤ} (hg : g∈candidates) {D Q : ℤ} (dp : 0<D)
    (common : ∀ i j, D ∣ g i j-g 0 0) (mq : minor g=D^6*Q) {S : Finset ℕ}
    (hp : ∀ p∈S, p.Prime) (p3 : 3∉S)
    (kind : ∀ p∈S, (p:ℤ) ∣ D ∨ p%3=2) (dig : ∀ p∈S, commonDigit g p) :
    (∏ p∈S, (p:ℤ)^(if (p:ℤ) ∣ D then 2 else 1)) ∣ Q := by
  apply DeterminantCredit.combine_primes _ hp
  intro p ps
  split_ifs with pd
  · exact step_prime_square hg dp common mq (hp p ps) (fun e => p3 (e ▸ ps)) pd (dig p ps)
  · rw [pow_one]
    have dh : (p:ℤ) ∣ horizontal g := by
      by_contra q
      exact (dig p ps).1 (by rw [padicValInt.eq_zero_of_not_dvd q])
    have cap := inert_minor hg.1 (hp p ps) ((kind p ps).resolve_left pd) dh
    rw [mq] at cap
    let pr := Nat.prime_iff_prime_int.mp (hp p ps)
    exact (pr.dvd_mul.mp cap).resolve_left (fun h => pd (pr.dvd_of_dvd_pow h))

open WholeSquareMatchedClassFibre (physicalL physicalV)
open WholeSquareTwistCouplingProducts (prodGap)
open WholeSquareProjectiveUniform (normalize tr)

/-- Exact transfer from the matched rational classes to the two integer
digits. It includes both physical ties. -/
theorem marked_common_iff {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    commonDigit g p ↔ padicValRat p (physicalL g)%3=0 ∧
      padicValRat p (physicalV g*(1-physicalV g))%3≠0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (horizontal g:ℚ)≠0 := by exact_mod_cast product_ne (hg.1.2.2.1 0)
  have vn : (vertical g:ℚ)≠0 := by exact_mod_cast product_ne (hg.1.2.2.2.1 0)
  have mn : (g 0 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  obtain ⟨eH,eV⟩ := WholeSquareMatchedAxisBridge.normalized_products hg
  have H : prodGap (normalize g)=(horizontal g:ℚ)/(g 0 0:ℚ)^9 := by
    rw [eH]
    simp only [WholeSquareTransversalThreeClasses.axisProduct,Fin.prod_univ_three,
      WholeSquareMixedCubicBand.horizontalGap,WholeSquareMixedCubicBand.lo,
      WholeSquareMixedCubicBand.hi,horizontal,axisProduct,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have V : prodGap (tr (normalize g))=(vertical g:ℚ)/(g 0 0:ℚ)^9 := by
    rw [eV]
    simp only [WholeSquareTransversalThreeClasses.axisProduct,Fin.prod_univ_three,
      WholeSquareMixedCubicBand.verticalGap,WholeSquareMixedCubicBand.lo,
      WholeSquareMixedCubicBand.hi,vertical,axisProduct,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  obtain ⟨k,w,kn,wn,lev,dir⟩ := WholeSquareMatchedAxisBridge.two_classes hg
  rw [V,H] at lev
  rw [H] at dir
  have z9 := pow_ne_zero 9 mn
  have lval : padicValRat p (physicalL g)=
      (padicValInt p (vertical g):ℤ)-(padicValInt p (horizontal g):ℤ)+3*padicValRat p k := by
    rw [lev,padicValRat.mul (div_ne_zero (div_ne_zero vn z9) (div_ne_zero hn z9)) (pow_ne_zero 3 kn),
      padicValRat.div (div_ne_zero vn z9) (div_ne_zero hn z9),padicValRat.div vn z9,padicValRat.div hn z9]
    simp only [padicValRat.of_int,padicValRat.pow,Nat.cast_ofNat]
    ring
  have vval : padicValRat p (physicalV g*(1-physicalV g))=
      (padicValInt p (horizontal g):ℤ)-9*padicValRat p (g 0 0:ℚ)+3*padicValRat p w := by
    rw [dir,padicValRat.mul (div_ne_zero hn z9) (pow_ne_zero 3 wn),padicValRat.div hn z9]
    simp only [padicValRat.of_int,padicValRat.pow,Nat.cast_ofNat]
  rw [lval,vval]
  unfold commonDigit
  omega

#print axioms step_prime_square
#print axioms step_product_square
#print axioms joint_product
#print axioms marked_common_iff

end OMA.SemiMagicCubes.WholeSquareMatchedCommonStep
