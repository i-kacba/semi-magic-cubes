import WholeSquareOmittedGapAxis
import WholeSquareRootPairSieveProduct
import WholeSquareUncreditedGapNorm

/-! Simultaneous pair weights and the common part of the three omissions. -/
namespace OMA.SemiMagicCubes.WholeSquareOmissionSieve

open ResearchClaims WholeSquareOmittedGapAxis WholeSquareOmittedGapNumerator
open WholeSquareQuarticNumerator (numerator weight numerator_floor)
open WholeSquareGapRemainder (remainder)
open WholeSquareUncreditedGapNorm (step normEntry step_norm)
open WholeSquareLineContentHeight (allRootSteps rootStepProduct)
open WholeSquarePairContentHeight (rootSteps)
open WholeSquareRootPairSieve (pairs)
open scoped BigOperators

/-- The four directions of the affine plane on the nine labels. -/
def phase (k : Fin 4) (x : Fin 9) : Fin 3 :=
  let i : Fin 3 := ⟨x.val / 3, by omega⟩
  let j : Fin 3 := ⟨x.val % 3, by omega⟩
  ![i, j, i+j, i-j] k

theorem affine_pair_once (a b : Fin 9) (ab : a < b) :
    (∑ k : Fin 4, if phase k a = phase k b then (1 : ℕ) else 0) = 1 := by
  revert a b
  decide +kernel

/-- Arbitrary fixed weights, including weights chosen from the real shape,
have some three-class pattern that collects at most one fourth. -/
theorem weighted_pair_ceiling (w : Fin 9 × Fin 9 → ℕ) :
    ∃ k : Fin 4,
      4*(∑ a ∈ pairs 9, if phase k a.1 = phase k a.2 then w a else 0) ≤ ∑ a ∈ pairs 9, w a := by
  let B (k : Fin 4) := ∑ a ∈ pairs 9, if phase k a.1 = phase k a.2 then w a else 0
  let T := ∑ a ∈ pairs 9, w a
  change ∃ k, 4*B k ≤ T
  have total : ∑ k, B k = T := by
    unfold B T
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have e := affine_pair_once a.1 a.2 (Finset.mem_filter.mp ha).2
    have f (k : Fin 4) :
        (if phase k a.1 = phase k a.2 then w a else 0) =
          w a * (if phase k a.1 = phase k a.2 then 1 else 0) := by
      split_ifs <;> simp
    simp_rw [f,← Finset.mul_sum,e,mul_one]
  by_contra! h
  rw [Fin.sum_univ_four] at total
  have q₀ := h 0
  have q₁ := h 1
  have q₂ := h 2
  have q₃ := h 3
  omega

/-- An additive cube difference at any pair uses its two signed axial
readings. This also applies when two nonzero readings cancel at higher depth. -/
theorem pair_cube_difference {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k l : Fin 3) :
    g k l^3-g i j^3=(g k 0^3-g i 0^3)+(g 0 l^3-g 0 j^3) := by
  linarith only [hg.2.2.2.2 k l, hg.2.2.2.2 i j]

/-- At full common depth the nine cube quotients are distinct integers
in a single interval, using the actual ninth cube. -/
theorem common_span {x : Fin 9 → ℤ} (hx : Function.Injective x) {m Z L : ℤ}
    (Lp : 0 < L) (lo : ∀ i, m ≤ x i) (hi : ∀ i, x i ≤ Z)
    (align : ∀ i, L ∣ x i^3-m^3) : 8*L ≤ Z^3-m^3 := by
  let f (i : Fin 9) := (x i^3-m^3)/L
  let B := (Z^3-m^3)/L
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have f0 (i : Fin 9) : 0 ≤ f i :=
    Int.ediv_nonneg (sub_nonneg.mpr (mono.monotone (lo i))) Lp.le
  have fB (i : Fin 9) : f i ≤ B :=
    Int.ediv_le_ediv Lp (sub_le_sub_right (mono.monotone (hi i)) _)
  have eq (i : Fin 9) : f i*L = x i^3-m^3 := Int.ediv_mul_cancel (align i)
  have fi : Function.Injective f := by
    intro i j h
    apply hx
    apply mono.injective
    linarith only [eq i, eq j, congrArg (fun z : ℤ => z*L) h]
  let q (i : Fin 9) : Fin (B.toNat+1) :=
    ⟨(f i).toNat, Nat.lt_succ_of_le (Int.toNat_le_toNat (fB i))⟩
  have qi : Function.Injective q := by
    intro i j h
    apply fi
    have e := congrArg Fin.val h
    change (f i).toNat = (f j).toNat at e
    exact (Int.toNat_of_nonneg (f0 i)).symm.trans
      ((congrArg (fun v : ℕ => (v : ℤ)) e).trans (Int.toNat_of_nonneg (f0 j)))
  have n := Fintype.card_le_of_injective q qi
  simp only [Fintype.card_fin] at n
  have b : 8 ≤ B := by omega
  exact (Int.le_ediv_iff_mul_le Lp).mp b

private theorem gcd_mul_coprime (n a b : ℤ) (h : IsCoprime a b) :
    (Int.gcd n (a*b) : ℤ) = (Int.gcd n a : ℤ)*(Int.gcd n b : ℤ) := by
  rw [← Nat.cast_mul]
  apply Int.ofNat_inj.mpr
  rw [Int.gcd_def, Int.gcd_def, Int.gcd_def, Int.natAbs_mul]
  have cp : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
  apply Nat.dvd_antisymm
  · let G := n.natAbs.gcd (a.natAbs*b.natAbs)
    have hG : G ∣ G.gcd a.natAbs * G.gcd b.natAbs :=
      Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right _ _)
    have left (v : ℕ) : G.gcd v ∣ n.natAbs.gcd v :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    exact hG.trans (Nat.mul_dvd_mul (left _) (left _))
  · apply Nat.dvd_gcd
    · exact (cp.gcd_both _ _).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

/-- The three deletions leave two copies of the axis content and the
whole opposite-axis product before the common denominator is applied. -/
theorem common_exact {g : Grid ℤ} (hg : SortedRootGrid g) :
    common g = remainder ( (axisContent g)^4 *
      (∏ r, SixGaps.gap (SixGaps.transpose g) r)^2) (weight g) := by
  let H (i : Fin 3) := axisPart g i
  let M := axisRemainder g
  let T : ℤ := ∏ i, H i^2
  let A := axisContent g
  let B : ℤ := ∏ r, SixGaps.gap (SixGaps.transpose g) r
  let W := weight g
  let Δ := SixGaps.gapProduct g
  let N := numerator g 1
  have np : 0<N := (sq_nonneg _).trans_lt
    (by simpa only [one_mul] using numerator_floor hg (by decide : (0:ℤ)<1))
  have gT : (Int.gcd M T:ℤ) = ∏ i, overlap g i := by
    have c {i j : Fin 3} (ij : i≠j) : IsCoprime (H i^2) (H j^2) :=
      (parts_coprime hg ij).pow_left.pow_right
    dsimp only [T]
    rw [Fin.prod_univ_three,Fin.prod_univ_three,
      gcd_mul_coprime _ _ _ ((c (by decide : (0:Fin 3)≠2)).mul_left (c (by decide : (1:Fin 3)≠2))),
      gcd_mul_coprime _ _ _ (c (by decide : (0:Fin 3)≠1))]
    rfl
  have factor : A^3*(∏ i, H i)*B = Δ := by
    unfold Δ SixGaps.gapProduct B
    congr 1
    have eq (i : Fin 3) : A*H i=SixGaps.gap g i := axis_factor g i
    calc
      A^3*(∏ i, H i) = (∏ _ : Fin 3, A)*(∏ i, H i) := by simp
      _ = _ := by rw [← Finset.prod_mul_distrib]; simp only [eq]
  have de : Δ^2 = (A^4*B^2)*(A^2*T) := by
    simp only [T,← Finset.prod_pow,← factor,mul_pow]
    ring
  have dp : 0<Δ^2 := pow_pos (ResidualGapProduct.gapProduct_pos hg) _
  have ap : 0<A^4*B^2 := by
    have f : 0 ≤ A^2*T := mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    exact pos_of_mul_pos_left (de ▸ dp) f
  change M / (∏ i, overlap g i) = _
  rw [←gT]
  change remainder (remainder N (A^2)) T = remainder (A^4*B^2) W
  rw [remainder_twice np]
  have test (u : ℤ) : remainder N (A^2*T) ∣ u ↔ remainder (A^4*B^2) W ∣ u := by
    rw [remainder_dvd np,remainder_dvd ap]
    change remainder (Δ^2) (1*W) ∣ A^2*T*u ↔ _
    rw [one_mul,remainder_dvd dp,de,show W*(A^2*T*u)=(A^2*T)*(W*u) by ring,mul_comm (A^4*B^2)]
    apply mul_dvd_mul_iff_left
    exact right_ne_zero_of_mul (de ▸ dp.ne')
  exact le_antisymm (Int.le_of_dvd (remainder_pos ap) ((test _).mpr dvd_rfl))
    (Int.le_of_dvd (remainder_pos np) ((test _).mp dvd_rfl))

def twoNorms (g : Grid ℤ) (i : Fin 3) : ℤ := normEntry g i 0 * normEntry g i 1

/-- Ten ordinary quadratic norms form one simultaneous divisor cap.
The two least parallel positions are used on each gap. -/
def normCap (g : Grid ℤ) : ℤ :=
  twoNorms g 0 * twoNorms g 2 * ∏ i, twoNorms (SixGaps.transpose g) i

private theorem two_step_norms {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (step g i 0*step g i 1)*twoNorms g i = (SixGaps.gap g i)^2 := by
  unfold twoNorms
  linear_combination step g i 1 * normEntry g i 1 * step_norm hg i 0 +
    SixGaps.gap g i * step_norm hg i 1

theorem common_dvd_normCap {g : Grid ℤ} (hg : SortedRootGrid g) : common g ∣ normCap g := by
  let t := SixGaps.transpose g
  let A := axisContent g
  let B : ℤ := ∏ r, SixGaps.gap t r
  let F (f : Grid ℤ) (i : Fin 3) := step f i 0*step f i 1
  let P := F g 0*F g 2*(∏ i, F t i)
  have p : P ∣ rootSteps g := by
    have d (f : Grid ℤ) (i : Fin 3) :
        F f i ∣ rootStepProduct f (indexPair i).1 (indexPair i).2 := by
      simp only [rootStepProduct,Fin.prod_univ_three]
      exact dvd_mul_right _ _
    have a : F g 0*F g 2 ∣ allRootSteps g := by
      unfold allRootSteps
      have a : F g 0*F g 2 ∣ rootStepProduct g 0 1*rootStepProduct g 1 2 :=
        mul_dvd_mul (d g 0) (d g 2)
      exact a.trans ⟨rootStepProduct g 0 2, by ring⟩
    have b : (∏ i, F t i) ∣ allRootSteps t := by
      rw [Fin.prod_univ_three]
      exact mul_dvd_mul (mul_dvd_mul (d t 0) (d t 1)) (d t 2)
    exact mul_dvd_mul a b
  have f : P*normCap g = (SixGaps.gap g 0)^2*(SixGaps.gap g 2)^2*B^2 := by
    calc
      _ = (F g 0*twoNorms g 0)*(F g 2*twoNorms g 2)*
          ((∏ i, F t i)*(∏ i, twoNorms t i)) := by dsimp [P,normCap,t]; ring
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        have eq (i : Fin 3) : F t i*twoNorms t i=(SixGaps.gap t i)^2 :=
          two_step_norms (AxialSearch.transpose_grid hg) i
        simp_rw [eq,Finset.prod_pow]
        rw [show F g 0*twoNorms g 0=(SixGaps.gap g 0)^2 from two_step_norms hg 0,
          show F g 2*twoNorms g 2=(SixGaps.gap g 2)^2 from two_step_norms hg 2]
  have ad (i : Fin 3) : A ∣ SixGaps.gap g i := ⟨axisPart g i,(axis_factor g i).symm⟩
  have d : A^4*B^2 ∣ P*normCap g := by
    rw [f,show A^4=A^2*A^2 by ring]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (ad 0) 2)
      (pow_dvd_pow_of_dvd (ad 2) 2)) (dvd_refl _)
  have ap : 0<A^4*B^2 := by
    have h : 0<A := Int.natCast_pos.mpr
      (Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg 0).1.ne')
    have q : 0<B := Finset.prod_pos fun i _ =>
      (ResidualGapProduct.gap_pos (AxialSearch.transpose_grid hg) i).1
    positivity
  rw [common_exact hg]
  apply (remainder_dvd ap).mpr
  exact d.trans (mul_dvd_mul (p.trans (dvd_mul_left _ _)) (dvd_refl _))

theorem common_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    common g ≤ normCap g ∧ normCap g ≤ 3^10*(g 2 2)^20 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have top (i j : Fin 3) : g i j ≤ Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have n (f : Grid ℤ) (fp : ∀ i j, 0<f i j) (ft : ∀ i j, f i j≤Z) (i j : Fin 3) :
      0<normEntry f i j ∧ normEntry f i j≤3*Z^2 := by
    let x := f (indexPair i).1 j
    let y := f (indexPair i).2 j
    have xp : 0<x := fp _ _
    have yp : 0<y := fp _ _
    have xz : x≤Z := ft _ _
    have yz : y≤Z := ft _ _
    change 0<x^2+x*y+y^2 ∧ x^2+x*y+y^2≤3*Z^2
    refine ⟨by positivity,?_⟩
    nlinarith only [pow_le_pow_left₀ xp.le xz 2,
      pow_le_pow_left₀ yp.le yz 2,mul_le_mul xz yz yp.le zp.le]
  have t (f : Grid ℤ) (fp : ∀ i j, 0<f i j) (ft : ∀ i j, f i j≤Z) (i : Fin 3) :
      0<twoNorms f i ∧ twoNorms f i≤(3*Z^2)^2 := by
    obtain ⟨p,h⟩ := n f fp ft i 0
    obtain ⟨q,k⟩ := n f fp ft i 1
    exact ⟨mul_pos p q,by rw [pow_two]; exact mul_le_mul h k q.le (by positivity)⟩
  let u := SixGaps.transpose g
  have T (i : Fin 3) := t u (fun i j => hg.2.1 j i) (fun i j => top j i) i
  have G (i : Fin 3) := t g hg.2.1 top i
  have p : 0<normCap g := mul_pos (mul_pos (G 0).1 (G 2).1)
    (Finset.prod_pos fun i _ => (T i).1)
  refine ⟨Int.le_of_dvd p (common_dvd_normCap hg),?_⟩
  calc
    _ ≤ ((3*Z^2)^2)^2 * ∏ _i : Fin 3, (3*Z^2)^2 :=
      mul_le_mul (by rw [pow_two ((3*Z^2)^2)]; exact mul_le_mul (G 0).2 (G 2).2 (G 2).1.le (sq_nonneg _))
        (Finset.prod_le_prod (fun i _ => (T i).1.le) (fun i _ => (T i).2))
        (Finset.prod_nonneg fun i _ => (T i).1.le) (sq_nonneg _)
    _ = _ := by rw [Fin.prod_univ_three]; ring

/-- A retained fourth power would need a square-root height cap on its
base even to reach the quadratic scale. -/
theorem full_depth_threshold {L R Z c : ℤ} (Rp : 0<R) (cp : 0≤c)
    (cover : L^4 ∣ R) (cap : R≤(c*Z)^2) (zp : 0≤Z) : L^2≤c*Z := by
  apply (pow_le_pow_iff_left₀ (sq_nonneg L) (mul_nonneg cp zp) (by decide : (2:ℕ)≠0)).mp
  have h := (Int.le_of_dvd Rp cover).trans cap
  rwa [←pow_mul]

#print axioms affine_pair_once
#print axioms weighted_pair_ceiling
#print axioms pair_cube_difference
#print axioms common_span
#print axioms common_exact
#print axioms common_dvd_normCap
#print axioms common_height
#print axioms full_depth_threshold

end OMA.SemiMagicCubes.WholeSquareOmissionSieve
