import WholeSquareQuarticNumeratorWidth

/-! Width-dependent restrictions on the full cofactor and on every integer
cover of the split-prime exponents. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight WholeSquareQuarticNumerator
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)

/-- Coverage of every required split-prime exponent is exactly an integer divisibility. -/
theorem cover_iff {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {V : ℤ} (vp : 0<V) : ¬ Misses g V ↔ numerator g (3^18) ∣ V^2 := by
  let n := numerator g (3^18)
  have f : (4*g 2 2^4)^2 < 3^18*n := numerator_floor hg (by decide)
  have const : (0:ℤ)<3^18 := by decide
  have np : 0<n := pos_of_mul_pos_right ((sq_nonneg _).trans_lt f) const.le
  have fct := Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr np.ne')
    (Int.natAbs_ne_zero.mpr (pow_pos vp 2).ne')
  constructor
  · intro absent
    apply Int.natAbs_dvd_natAbs.mp
    apply fct.mp
    intro p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      rw [factorization_natAbs,factorization_natAbs,padicValInt_pow vp.ne']
      by_cases d : (p:ℤ) ∣ n
      · have sp := split_primes hg hp pp d
        have h : ¬ (2*(padicValInt p (minor g)+padicValInt p (Matrix.of g).det)+
          padicValInt p (rootSteps g)+2*padicValInt p V < 2*padicValInt p (SixGaps.gapProduct g)) :=
          fun lt => absent ⟨p,pp,sp,lt⟩
        dsimp only [n]
        rw [numerator_depth hg p const]
        omega
      · rw [padicValInt.eq_zero_of_not_dvd d]
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  · intro dvd ⟨p,pp,sp,lt⟩
    let : Fact p.Prime := ⟨pp⟩
    have le := fct.mpr (Int.natAbs_dvd_natAbs.mpr dvd) p
    have unit : ¬(p:ℤ)∣3 := by
      intro pd
      have e := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (by exact_mod_cast pd)
      omega
    rw [factorization_natAbs,factorization_natAbs,padicValInt_pow vp.ne'] at le
    dsimp only [n] at le
    rw [numerator_depth hg p const,padicValInt_pow (by decide : (3:ℤ)≠0),
      padicValInt.eq_zero_of_not_dvd unit] at le
    omega

/-- A cubic budget forces a lower bound on the ordinary width even before any comparison
between the least and greatest roots. -/
theorem width_of_cubic_cover {g : Grid ℤ} (hg : SortedRootGrid g)
    {V C : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) (covered : numerator g (3^18) ∣ V^2) :
    110592*g 0 0^16 < 3^9*C*(g 2 2-g 0 0)^15 := by
  let W := g 2 2-g 0 0
  let Z := g 2 2
  have wp : 0<W := sub_pos.mpr ((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)))
  have zp : 0<Z := hg.2.1 2 2
  have cp : 0<C := pos_of_mul_pos_left (vp.trans_le size) (pow_nonneg zp.le 3)
  have nle := (Int.le_of_dvd (pow_pos vp 2) covered).trans (pow_le_pow_left₀ vp.le size 2)
  have le : 3^18*numerator g (3^18)*W^30 ≤ 3^18*(C*Z^3)^2*W^30 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nle (by decide)) (pow_nonneg wp.le 30)
  have h := (numerator_width hg (by decide : (0:ℤ)<3^18)).trans_le le
  have r : 3^18*(C*Z^3)^2*W^30=(3^9*C*W^15*Z^3)^2 := by ring
  rw [r] at h
  have q := lt_of_pow_lt_pow_left₀ 2 (show 0≤3^9*C*W^15*Z^3 by positivity) h
  exact lt_of_mul_lt_mul_right q (pow_nonneg zp.le 3)

theorem comparable_height {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (close : g 2 2≤2*g 0 0) {V C : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) (covered : ¬Misses g V) :
    55296*g 2 2 < 3^9*C := by
  have h := width_of_cubic_cover hg vp size ((cover_iff hg hp vp).mp covered)
  have wp : 0≤g 2 2-g 0 0 := sub_nonneg.mpr (((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)))).le
  have cp : 0<C := pos_of_mul_pos_left (vp.trans_le size) (pow_nonneg (hg.2.1 2 2).le 3)
  have up : g 2 2-g 0 0≤g 0 0 := by omega
  have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp up 15)
    (show (0:ℤ)≤3^9*C by positivity)
  have ineq : (110592*g 0 0)*g 0 0^15 < (3^9*C)*g 0 0^15 := by
    calc
      _ = 110592*g 0 0^16 := by ring
      _ < _ := h.trans_le le
  have cut := lt_of_mul_lt_mul_right ineq (pow_nonneg (hg.2.1 0 0).le 15)
  linarith only [cut,close]

theorem comparable_misses {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (close : g 2 2≤2*g 0 0) {V : ℤ} (vp : 0<V) (size : V≤960*g 2 2^3) : Misses g V := by
  by_contra absent
  have h := comparable_height hg hp close vp size absent
  have bound := WholeSquareQuarticCarrier.height_at_least hg
  norm_num at h
  omega

theorem comparable_three_centers {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (close : g 2 2≤2*g 0 0) (c d e : Cell) :
    Misses g (centerValue g c*centerValue g d*centerValue g e) := by
  obtain ⟨cp,cl⟩ := center_value_bounds hg c
  obtain ⟨dp,dl⟩ := center_value_bounds hg d
  obtain ⟨ep,el⟩ := center_value_bounds hg e
  have sm := mul_lt_mul'' (mul_lt_mul'' cl dl cp.le dp.le) el (mul_pos cp dp).le ep.le
  apply comparable_misses hg hp close (mul_pos (mul_pos cp dp) ep)
  calc
    _ ≤ _ := sm.le
    _ = 27*g 2 2^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by decide : (27:ℤ)≤960) (pow_nonneg (hg.2.1 2 2).le 3)

/-- The full cofactor itself satisfies the width estimate without a factor at three. -/
theorem cofactor_width {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : WholeSquareTwoAgreementResidual.Eligible g S) :
    110592*g 0 0^16*g 2 2^3 < WholeSquareDoubleLineCofactorAspect.afterInert g S*(g 2 2-g 0 0)^15 := by
  let E := WholeSquareDoubleLineCofactorAspect.afterInert g S
  let W := g 2 2-g 0 0
  have ep : 0<E := WholeSquareUncreditedGap.Q_pos hg S
  have wp : 0<W := sub_pos.mpr ((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)))
  have b := numerator_width hg (by decide : (0:ℤ)<1)
  rw [one_mul] at b
  have le : numerator g 1≤E^2 := Int.le_of_dvd (pow_pos ep 2) (numerator_dvd hg hp hs)
  have h := b.trans_le (mul_le_mul_of_nonneg_right le (pow_nonneg wp.le 30))
  change _ < E^2*W^30 at h
  rw [show E^2*W^30=(E*W^15)^2 by ring] at h
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ep.le (pow_nonneg wp.le 15)) h

theorem comparable_cofactor {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : WholeSquareTwoAgreementResidual.Eligible g S) (close : g 2 2≤2*g 0 0) :
    55296*g 2 2^4 < WholeSquareDoubleLineCofactorAspect.afterInert g S := by
  let E := WholeSquareDoubleLineCofactorAspect.afterInert g S
  let m := g 0 0
  let Z := g 2 2
  have ep : 0<E := WholeSquareUncreditedGap.Q_pos hg S
  have mp : 0 < m := hg.2.1 0 0
  have zp : 0<Z := hg.2.1 2 2
  have w : 0≤Z-m := sub_nonneg.mpr (((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)))).le
  have zle : Z≤2*m := close
  have wle : Z - m ≤ m := by omega
  have b := (cofactor_width hg hp hs).trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w wle 15) ep.le)
  have left : 55296*Z^4*m^15≤110592*m^16*Z^3 := calc
    _ = (55296*(Z^3*m^15))*Z := by ring
    _ ≤ (55296*(Z^3*m^15))*(2*m) := mul_le_mul_of_nonneg_left zle (by positivity)
    _ = _ := by ring
  exact lt_of_mul_lt_mul_right (left.trans_lt b) (pow_nonneg mp.le 15)

theorem comparable_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : WholeSquareTwoAgreementResidual.Eligible g S) (close : g 2 2≤2*g 0 0)
    {C : ℤ} (cap : WholeSquareDoubleLineCofactorAspect.afterInert g S≤C*g 2 2^3) :
    55296*g 2 2<C := by
  have h := (comparable_cofactor hg hp hs close).trans_le cap
  apply lt_of_mul_lt_mul_right (a:=g 2 2^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  linarith only [h]

#print axioms comparable_cutoff
#print axioms cofactor_width
#print axioms comparable_cofactor
#print axioms cover_iff
#print axioms width_of_cubic_cover
#print axioms comparable_height
#print axioms comparable_misses
#print axioms comparable_three_centers

end OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth
