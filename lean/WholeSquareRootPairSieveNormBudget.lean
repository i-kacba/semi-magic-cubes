import WholeSquareRootPairSieveNormHeight
import WholeSquarePhaseSizePartition

/-! A power saving for the product of common norm contents, including all
large primes and allowing composite contributions at small primes. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims PrimitiveRoots WholeSquareSplitPhase
open MixedGapObstruction (quad)
open scoped BigOperators

def axisNormPart (g : Grid ℤ) : ℤ := ∏ r, normContent g r

def axisStepLCM (g : Grid ℤ) : ℤ := ∏ r, (WholeSquarePhasePartition.l g r : ℤ)

private theorem normContent_dvd (g : Grid ℤ) (r j : Fin 3) :
    normContent g r ∣ rowNorm g r j := by
  fin_cases j
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

private theorem top {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem norm_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < rowNorm g r j ∧ rowNorm g r j ≤ 3*(g 2 2)^2 := by
  let x := g (indexPair r).1 j
  let y := g (indexPair r).2 j
  let Z := g 2 2
  have xp : 0<x := hg.2.1 _ _
  have yp : 0<y := hg.2.1 _ _
  have zp : 0<Z := hg.2.1 _ _
  have xz : x≤Z := top hg _ _
  have yz : y≤Z := top hg _ _
  change 0<x^2+x*y+y^2 ∧ x^2+x*y+y^2≤3*Z^2
  refine ⟨by positivity, ?_⟩
  nlinarith only [pow_le_pow_left₀ xp.le xz 2, pow_le_pow_left₀ yp.le yz 2,
    mul_le_mul xz yz yp.le zp.le]

private theorem normContent_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    0 < normContent g r := by
  unfold normContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (norm_bounds hg r 0).1.ne'

private theorem axisNormPart_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < axisNormPart g :=
  Finset.prod_pos fun r _ => normContent_pos hg r

theorem axis_norm_step_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    axisNormPart g * axisStepLCM g = ∏ r, SixGaps.gap g r := by
  have hn := WholeSquarePhaseSize.norm_certificate_eq g
  change (WholeSquarePhasePartition.N0 g : ℤ)=axisNormPart g at hn
  rw [← hn]
  unfold WholeSquarePhasePartition.N0 axisStepLCM
  rw [Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  have h := congrArg (fun n : ℕ => (n : ℤ)) (WholeSquarePhasePartition.gap_eq_nl hg r)
  simp only [Int.natAbs_of_nonneg (ResidualGapProduct.gap_pos hg r).1.le,Nat.cast_mul] at h
  exact h.symm

/-- The saving applies to any three positive common divisors on an axis. -/
theorem axis_norm_divisor_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {B : Fin 3 → ℤ} (Bp : ∀ r, 0<B r) (Bd : ∀ r j, B r ∣ rowNorm g r j) :
    (16*g 2 2)*(B 0*B 1*B 2)^10 < (27*(g 2 2)^6)^10 := by
  let Z := g 2 2
  let K := 3*Z^2
  have kp : 0<K := by have := hg.2.1 2 2; dsimp [K,Z]; positivity
  choose n hn using Bd
  have np (r j : Fin 3) : 0<n r j := pos_of_mul_pos_right ((hn r j) ▸ (norm_bounds hg r j).1) (Bp r).le
  let M (r : Fin 3) := n r 2
  have mp (r : Fin 3) : 0<M r := np r 2
  have nb (r j : Fin 3) : n r j≤M r := by
    apply (mul_le_mul_iff_right₀ (Bp r)).mp
    change B r * n r j ≤ B r * n r 2
    rw [← hn r j, ← hn r 2]
    exact (norm_strictMono hg r).monotone (Fin.le_last j)
  have h := norm_quotient_height hg prim Bp (fun r j => ⟨n r j,np r j,nb r j,hn r j⟩)
  let E := (M 0)^2*(M 2)^2*M 1
  let P := B 0*B 1*B 2
  have pp : 0<P := mul_pos (mul_pos (Bp 0) (Bp 1)) (Bp 2)
  have b (r : Fin 3) : B r*M r≤K := (hn r 2) ▸ (norm_bounds hg r 2).2
  have b1 : B 1≤K := calc
    B 1 = B 1*1 := by ring
    _ ≤ B 1*M 1 := mul_le_mul_of_nonneg_left (by have := mp 1; omega) (Bp 1).le
    _ ≤ K := b 1
  have bp (r : Fin 3) : 0≤B r*M r := mul_nonneg (Bp r).le (mp r).le
  have cap : E*P^2 ≤ K^6 := calc
    _ = (B 0*M 0)^2*(B 2*M 2)^2*(B 1*M 1)*B 1 := by dsimp [E,P]; ring
    _ ≤ K^2*K^2*K*K := by
      have u := mul_le_mul (pow_le_pow_left₀ (bp 0) (b 0) 2) (pow_le_pow_left₀ (bp 2) (b 2) 2)
        (pow_nonneg (bp 2) 2) (sq_nonneg K)
      have v := mul_le_mul u (b 1) (bp 1) (by positivity)
      exact mul_le_mul v b1 (Bp 1).le (by positivity)
    _ = _ := by ring
  have E0 : 0≤E := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mp 1).le
  calc
    16*Z*P^10 < E^5*P^10 := mul_lt_mul_of_pos_right h (pow_pos pp 10)
    _ = (E*P^2)^5 := by ring
    _ ≤ (K^6)^5 := pow_le_pow_left₀ (mul_nonneg E0 (sq_nonneg P)) cap 5
    _ = (27*Z^6)^10 := by dsimp [K]; ring

theorem axis_norm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (16*g 2 2)*(axisNormPart g)^10 < (27*(g 2 2)^6)^10 := by
  have h := axis_norm_divisor_height hg prim (normContent_pos hg) (normContent_dvd g)
  simpa only [axisNormPart,Fin.prod_univ_three] using h

theorem joint_norm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    16*g 2 2*(axisNormPart g*axisNormPart (SixGaps.transpose g))^5 < 27^10*(g 2 2)^60 := by
  let Z := g 2 2
  let H := 16*Z
  let A := axisNormPart g
  let B := axisNormPart (SixGaps.transpose g)
  let K := (27*Z^6)^10
  have zp : 0<Z := hg.2.1 _ _
  have hp : 0<H := by dsimp [H]; positivity
  have ap : 0<A := axisNormPart_pos hg
  have hgT := AxialSearch.transpose_grid hg
  have bp : 0<B := axisNormPart_pos hgT
  have primT : Primitive (SixGaps.transpose g) := fun p hp h => prim p hp (fun i j => h j i)
  have ha : H*A^10 < K := axis_norm_height hg prim
  have hb : H*B^10 < K := axis_norm_height hgT primT
  have kp : 0<K := by dsimp [K]; positivity
  have h : (H*(A*B)^5)^2<K^2 := by
    calc
      _ = (H*A^10)*(H*B^10) := by ring
      _ < K*(H*B^10) := mul_lt_mul_of_pos_right ha (by positivity)
      _ < _ := by rw [pow_two]; exact mul_lt_mul_of_pos_left hb kp
  have h' := (pow_lt_pow_iff_left₀ (show 0≤H*(A*B)^5 by positivity) kp.le
    (show (2 : ℕ)≠0 by decide)).mp h
  have K_eq : K = 27^10*Z^60 := by dsimp [K]; ring
  rw [K_eq] at h'
  exact h'

private theorem large_prime_normContent {p : ℕ} [pr : Fact p.Prime] {g : Grid ℤ}
    (hg : SortedRootGrid g) (big : g 2 2 < (p : ℤ)) (r : Fin 3)
    (hit : (p : ℤ) ∣ SixGaps.gap g r) : (p : ℤ) ∣ normContent g r := by
  have nd (j : Fin 3) : ¬ (p : ℤ) ∣ verticalStep g r j := by
    have pos : 0 < verticalStep g r j := sub_pos.mpr (hg.2.2.2.1 j (by fin_cases r <;> decide))
    have less : verticalStep g r j < (p : ℤ) := by
      unfold verticalStep
      linarith only [top hg (indexPair r).2 j,hg.2.1 (indexPair r).1 j,big]
    exact fun d => less.not_ge (Int.le_of_dvd pos d)
  have dz : SixGaps.gap g r ≠ 0 := (ResidualGapProduct.gap_pos hg r).1.ne'
  have power : 1 ≤ padicValInt p (SixGaps.gap g r) :=
    ((padicValInt_dvd_iff _ _).mp (by simpa only [pow_one] using hit)).resolve_left dz
  have d (j : Fin 3) : (p : ℤ) ∣ rowNorm g r j := by
    have h := gap_power_dvd_norm hg r j (nd j)
    have f : (p : ℤ)^1 ∣ (p : ℤ)^padicValInt p (SixGaps.gap g r) := pow_dvd_pow _ power
    simpa only [pow_one] using f.trans h
  exact Int.dvd_coe_gcd (d 0) (Int.dvd_coe_gcd (d 1) (d 2))

theorem large_part_dvd_joint_norm {g : Grid ℤ} (hg : SortedRootGrid g) :
    largePart g ∣ axisNormPart g * axisNormPart (SixGaps.transpose g) := by
  rw [largePart_prime_product hg]
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact ((Nat.coprime_primes (mem_largePrimes pm).1 (mem_largePrimes qm).1).mpr ne).isCoprime
  · intro p pm
    obtain ⟨hp,big,d⟩ := mem_largePrimes pm
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨a,r⟩,hit,_⟩ := large_prime_support hg big d
    cases a
    · exact dvd_mul_of_dvd_left ((large_prime_normContent hg big r hit).trans
        (Finset.dvd_prod_of_mem (normContent g) (Finset.mem_univ r))) _
    · exact dvd_mul_of_dvd_right ((large_prime_normContent (AxialSearch.transpose_grid hg) big r hit).trans
        (Finset.dvd_prod_of_mem (normContent (SixGaps.transpose g)) (Finset.mem_univ r))) _

theorem large_part_norm_saving {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    16*g 2 2*(largePart g)^5 < 27^10*(g 2 2)^60 := by
  have pp : 0≤largePart g := by
    rw [largePart_prime_product hg]
    exact Finset.prod_nonneg (fun p _ => Int.natCast_nonneg p)
  have b := Int.le_of_dvd (mul_pos (axisNormPart_pos hg) (axisNormPart_pos (AxialSearch.transpose_grid hg)))
    (large_part_dvd_joint_norm hg)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp b 5) (by have := hg.2.1 2 2; positivity)).trans_lt
    (joint_norm_height hg prim)

#print axioms axis_norm_step_factor
#print axioms axis_norm_divisor_height
#print axioms axis_norm_height
#print axioms joint_norm_height
#print axioms large_part_dvd_joint_norm
#print axioms large_part_norm_saving

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
