import WholeSquareCubicCofactor

/-! No single axial gap can carry the cofactor. The excess divides the
product of the five other gaps, including when their prime supports overlap. -/
namespace OMA.SemiMagicCubes.WholeSquareGapRemainder

open ResearchClaims WholeSquareMixedVandermonde WholeSquareTwoAgreementResidual

def remainder (E G : ℤ) := E / (Int.gcd E G : ℤ)

/-- Removing the overlap with any positive integer of size at most Z³
leaves a factor with a height-dependent lower bound. -/
theorem after_cubic {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {G : ℤ} (gp : 0 < G) (small : G ≤ (g 2 2)^3) :
    (g 2 2)^7 < (remainder (cofactor g S) G)^27 := by
  let E := cofactor g S
  let A : ℤ := Int.gcd E G
  let Q := remainder E G
  have ep : 0 < E := WholeSquareCubicCofactor.pos hg S
  have ap : 0 < A := by dsimp [A]; exact_mod_cast Int.gcd_pos_of_ne_zero_left G ep.ne'
  have eq : Q*A=E := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have qp : 0 < Q := pos_of_mul_pos_left (ep.trans_eq eq.symm) ap.le
  have ag : A ≤ G := Int.le_of_dvd gp (Int.gcd_dvd_right _ _)
  apply WholeSquareCubicCofactor.height_cutoff hg hs qp.le
  exact eq.symm.le.trans (mul_le_mul_of_nonneg_left (ag.trans small) qp.le)

/-- Bezout cancellation preserves the actual complement even when G and F
share primes. -/
theorem complementary_dvd {E G F : ℤ} (ep : 0 < E) (d : E ∣ G*F) :
    remainder E G ∣ F := by
  let A : ℤ := Int.gcd E G
  let Q := remainder E G
  have ap : 0 < A := by dsimp [A]; exact_mod_cast Int.gcd_pos_of_ne_zero_left G ep.ne'
  have eq : Q*A = E := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  obtain ⟨k,hk⟩ := d
  have bez := Int.gcd_eq_gcd_ab E G
  change A = _ at bez
  refine ⟨F * Int.gcdA E G + k * Int.gcdB E G, ?_⟩
  apply mul_right_cancel₀ ap.ne'
  calc
    F*A = F*(E*Int.gcdA E G + G*Int.gcdB E G) := by rw [← bez]
    _ = E*(F*Int.gcdA E G) + G*F*Int.gcdB E G := by ring
    _ = E*(F*Int.gcdA E G) + E*k*Int.gcdB E G := by rw [hk]
    _ = (Q*(F*Int.gcdA E G + k*Int.gcdB E G))*A := by rw [← eq]; ring

/-- On every grid, for every one of its six gaps G, after removing gcd(E,G)
the remainder divides Δ/G and its 27th power still exceeds Z⁷. -/
theorem every_gap {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {G : ℤ} (ax : WholeSquarePrimitiveFiniteness.Axial g G) :
    remainder (cofactor g S) G ∣ SixGaps.gapProduct g / G ∧
      (g 2 2)^7 < (remainder (cofactor g S) G)^27 := by
  have basic {f : Grid ℤ} (hf : SortedRootGrid f) {j k : Fin 3} (jk : j<k) :
      0 < f k 0^3 - f j 0^3 ∧ f k 0^3 - f j 0^3 ≤ (f 2 2)^3 ∧
        f k 0^3 - f j 0^3 ∣ SixGaps.gapProduct f := by
    have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have top := ((hf.2.2.1 k).monotone (show (0:Fin 3)≤2 by decide)).trans
      ((hf.2.2.2.1 2).monotone (show k≤2 by omega))
    have cap := mono.monotone top
    have p := pow_pos (hf.2.1 j 0) 3
    refine ⟨sub_pos.mpr (mono (hf.2.2.2.1 0 jk)),by omega,?_⟩
    have pair : ∃ r : Fin 3, indexPair r = (j,k) := by
      exact (by decide : ∀ i l : Fin 3, i < l → ∃ r : Fin 3, indexPair r = (i,l)) j k jk
    obtain ⟨r, hr⟩ := pair
    have eq : SixGaps.gap f r = f k 0^3 - f j 0^3 := by simp [SixGaps.gap,hr]
    rw [← eq]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _
  have data : 0 < G ∧ G ≤ (g 2 2)^3 ∧ G ∣ SixGaps.gapProduct g := by
    obtain ⟨j,k,jk,h|h⟩ := ax
    · obtain ⟨p,u,d⟩ := basic (AxialSearch.transpose_grid hg) jk
      rw [h]
      change g 0 k^3 - g 0 j^3 ∣ SixGaps.gapProduct (SixGaps.transpose g) at d
      have tr : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
      exact ⟨p,u,tr ▸ d⟩
    · rw [h]
      exact basic hg jk
  have ec : cofactor g S ∣ residual g := by
    exact ⟨_,(Int.ediv_mul_cancel (Int.gcd_dvd_left (residual g) (multiplier g S))).symm⟩
  have rd : residual g ∣ SixGaps.gapProduct g := by
    rw [residual_factor]
    exact dvd_mul_left _ _
  have e := ec.trans rd
  have prod : G*(SixGaps.gapProduct g / G) = SixGaps.gapProduct g :=
    Int.mul_ediv_cancel' data.2.2
  exact ⟨complementary_dvd (WholeSquareCubicCofactor.pos hg S) (by rw [prod]; exact e),
    after_cubic hg hs data.1 data.2.1⟩

#print axioms after_cubic
#print axioms complementary_dvd
#print axioms every_gap

end OMA.SemiMagicCubes.WholeSquareGapRemainder
