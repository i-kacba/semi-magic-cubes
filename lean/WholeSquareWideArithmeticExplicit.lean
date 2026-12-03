import WholeSquareWideArithmetic
import WholeSquareParallelExplicit

/-! A computable height box for the critical gap branch. -/
namespace OMA.SemiMagicCubes.WholeSquareWideArithmetic

open ResearchClaims WholeSquareFarArmSteps WholeSquarePrimitiveFiniteness WholeSquareParallelExplicit

theorem parallel_cap_of_beg (beg : BEGCubic) : ParallelCap := by
  intro K kp
  refine ⟨(parallelBound K.toNat : ℤ),?_⟩
  intro g hg j l jl steps
  apply height_of_parallel_steps beg hg jl
  simpa only [Int.toNat_of_nonneg kp.le] using steps

def incidentScale (C : ℕ) : ℕ := 540*C
def incidentStretch (C : ℕ) : ℕ := 100*(incidentScale C)^6

def incidentBound (C : ℕ) : ℕ :=
  max (max ((incidentStretch C)^2) ((incidentScale C)^21))
    (parallelBound (3*C*incidentStretch C))

def criticalBound (C : ℕ) : ℕ := max C (incidentBound C)

private theorem first_gap_bound (beg : BEGCubic) {C : ℕ}
    (g : Grid ℤ) (hg : SortedRootGrid g)
    (cap : (gapH g 0 1)^3 ≤ (C : ℤ)*(height g)^4) :
    height g ≤ (incidentBound C : ℤ) := by
  let gt : Grid ℤ := fun i j => g j i
  have ht : SortedRootGrid gt := AxialSearch.transpose_grid hg
  let a := stepH g 0 1
  let b := stepV g 1 2
  let k := stepV g 0 2
  let Z := height g
  let m := 12*a*(45*a*b)
  let l' := 100*m^6
  have a1 : 1 ≤ a := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have b1 : 1 ≤ b := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have bk : b ≤ k := by
    have h := hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide)
    change g 0 2 < g 1 2 at h
    dsimp [b,k,stepV,farV]
    omega
  have k1 := b1.trans bk
  have ak1 : 1 ≤ a*k := one_le_mul_of_one_le_of_one_le a1 k1
  have aw : a ≤ a^3*k^2 := calc
    _ ≤ a^3 := by simpa using pow_le_pow_right₀ a1 (show 1 ≤ 3 by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ k1)
  have bw : a^2*b ≤ a^3*k^2 := calc
    _ ≤ a^2*k := mul_le_mul_of_nonneg_left bk (by positivity)
    _ ≤ (a^2*k)*(a*k) := le_mul_of_one_le_right (by positivity) ak1
    _ = _ := by ring
  have joint := (critical_span_product ht).trans_le cap
  change a^3*k^2*Z^4 < (C : ℤ)*Z^4 at joint
  have w := lt_of_mul_lt_mul_right joint (pow_nonneg (show 0 ≤ Z from (hg.2.1 2 2).le) 4)
  have ac : a ≤ (C : ℤ) := aw.trans w.le
  have mm : m ≤ (incidentScale C : ℤ) := calc
    _ = 540*(a^2*b) := by dsimp [m]; ring
    _ ≤ 540*(C : ℤ) := mul_le_mul_of_nonneg_left (bw.trans w.le) (by decide)
    _ = _ := by simp [incidentScale]
  have ll : l' ≤ (incidentStretch C : ℤ) := calc
    _ ≤ 100*(incidentScale C : ℤ)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [m]; positivity) mm 6) (by decide)
    _ = _ := by simp [incidentStretch]
  have h := one_incident_three_steps hg (show (1 : Fin 3) < 2 by decide)
    (show (0 : Fin 3) < 1 by decide)
  change Z ≤ max (l'^2) (m^21) ∨ ∀ t : Fin 3, g t 1-g t 0 ≤ 3*a*l' at h
  have defcap : (incidentBound C : ℤ) =
      max (max ((incidentStretch C : ℤ)^2) ((incidentScale C : ℤ)^21))
        (parallelBound (3*C*incidentStretch C) : ℤ) := by simp only [incidentBound, Nat.cast_max, Nat.cast_pow]
  rw [defcap]
  rcases h with low | steps
  · exact low.trans ((max_le_max
      (pow_le_pow_left₀ (by dsimp [l',m]; positivity) ll 2)
      (pow_le_pow_left₀ (by dsimp [m]; positivity) mm 21)).trans (le_max_left _ _))
  · apply (height_of_parallel_steps beg hg (show (0 : Fin 3) < 1 by decide)
      (T := 3*C*incidentStretch C) ?_).trans (le_max_right _ _)
    intro t
    apply (steps t).trans
    calc
      _ ≤ 3*(C : ℤ)*(incidentStretch C : ℤ) := by gcongr
      _ = _ := by push_cast; ring

/-- For any axial gap at the critical scale the integer bound is a
function of C alone. The sole external input is the explicit cubic bound. -/
theorem height_of_critical_gap_explicit (beg : BEGCubic) {C : ℕ}
    {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H)
    (cap : H^3 ≤ (C : ℤ)*(height g)^4) :
    height g ≤ (criticalBound C : ℤ) := by
  have h := height_of_critical_gap_of_first (first_gap_bound beg) hg axis cap
  simpa only [criticalBound, Nat.cast_max] using h

#print axioms parallel_cap_of_beg
#print axioms height_of_critical_gap_explicit

end OMA.SemiMagicCubes.WholeSquareWideArithmetic
