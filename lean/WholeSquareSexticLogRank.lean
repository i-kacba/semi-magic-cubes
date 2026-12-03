import WholeSquareSexticLogBranch
import WholeSquareSexticDenominatorAudit

/-! The rank consequence with the elliptic formal-log identification explicit. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticLogRank

open WholeSquareSexticLogSeries
variable {p : ℕ} [hp : Fact p.Prime]

theorem integral_determinant (c : ℕ → ℤ_[p]) (hc : c 0=1) {s t : ℚ_[p]}
    (hs : ‖s‖ ≤ radius p) (ht : ‖t‖ ≤ radius p)
    (sn : s ≠ 0) (tn : t ≠ 0) (st : s ≠ t) :
    integral c 1 s * integral c 2 t - integral c 1 t * integral c 2 s ≠ 0 := by
  have one_nonzero (z : ℚ_[p]) (hz : ‖z‖ ≤ radius p) (zn : z ≠ 0) :
      integral c 1 z ≠ 0 := by
    have unit : ‖normalized c 1 z‖=1 := (normalized_unit c hc (by decide) (by decide) hz).2
    rw [integral, (primitive_hasSum c (by decide) (by decide) hz).tsum_eq, pow_one, Nat.cast_one, div_one]
    exact mul_ne_zero zn (fun e => by simp [e] at unit)
  rw [mul_comm (integral c 1 t) (integral c 2 s)]
  apply WholeSquareShiftDisk.determinant (one_nonzero s hs sn) (one_nonzero t ht tn)
  intro eq
  have same : direction c s=direction c t := by
    rw [direction_eq_ratio c hc hs sn, direction_eq_ratio c hc ht tn,
      mul_div_assoc, mul_div_assoc, eq]
  have z := direction_isometry c hc hs ht
  rw [same,sub_self,norm_zero] at z
  exact st (sub_eq_zero.mp (norm_eq_zero.mp z.symm))

/-- The two conjugate formal logarithms on an additive subgroup containing
the two marks. The arithmetic proof only needs their values at those marks.
For a sextic Jacobian the subgroup is the intersection of the inverse
images of the two elliptic identity formal groups. -/
structure FormalLogIdentification {K J : Type*} [Field K] [AddCommGroup J]
    (ι : ℚ_[p] →+* K) (P Q : J) (c : ℕ → ℤ_[p]) (s t : ℚ_[p]) where
  domain : AddSubgroup J
  P_mem : P ∈ domain
  Q_mem : Q ∈ domain
  tau : K
  sigma : K
  distinct : tau ≠ sigma
  logTau : domain →+ K
  logSigma : domain →+ K
  tau_P : logTau ⟨P,P_mem⟩ = ι (integral c 1 s)-tau*ι (integral c 2 s)
  tau_Q : logTau ⟨Q,Q_mem⟩ = ι (integral c 1 t)-tau*ι (integral c 2 t)
  sigma_P : logSigma ⟨P,P_mem⟩ = ι (integral c 1 s)-sigma*ι (integral c 2 s)
  sigma_Q : logSigma ⟨Q,Q_mem⟩ = ι (integral c 1 t)-sigma*ι (integral c 2 t)

theorem independent_mod_torsion {K J : Type*} [Field K] [CharZero K] [AddCommGroup J]
    {ι : ℚ_[p] →+* K} {P Q : J} {c : ℕ → ℤ_[p]} {s t : ℚ_[p]}
    (log : FormalLogIdentification ι P Q c s t) (hc : c 0=1)
    (hs : ‖s‖ ≤ radius p) (ht : ‖t‖ ≤ radius p)
    (sn : s ≠ 0) (tn : t ≠ 0) (st : s ≠ t)
    {n : ℕ} (np : 0<n) {a b : ℤ} (e : n • (a • P+b • Q)=0) : a=0 ∧ b=0 := by
  let P' : log.domain := ⟨P,log.P_mem⟩
  let Q' : log.domain := ⟨Q,log.Q_mem⟩
  have lift : n • (a • P'+b • Q')=0 := Subtype.ext e
  have eτ := congrArg log.logTau lift
  have eσ := congrArg log.logSigma lift
  dsimp only [P',Q'] at eτ eσ
  simp only [map_nsmul,map_add,map_zsmul,map_zero,nsmul_eq_mul,zsmul_eq_mul,
    log.tau_P,log.tau_Q] at eτ
  simp only [map_nsmul,map_add,map_zsmul,map_zero,nsmul_eq_mul,zsmul_eq_mul,
    log.sigma_P,log.sigma_Q] at eσ
  have nn : (n : K) ≠ 0 := by exact_mod_cast np.ne'
  have det : ι (integral c 1 s) * ι (integral c 2 t) -
      ι (integral c 1 t) * ι (integral c 2 s) ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub,← map_zero ι]
    exact fun h => integral_determinant c hc hs ht sn tn st (ι.injective h)
  exact_mod_cast WholeSquareSexticDenominatorAudit.two_conjugates log.distinct det
    ((mul_eq_zero.mp eτ).resolve_left nn) ((mul_eq_zero.mp eσ).resolve_left nn)

theorem rank_at_least_two {K J : Type*} [Field K] [CharZero K] [AddCommGroup J]
    {ι : ℚ_[p] →+* K} {P Q : J} {c : ℕ → ℤ_[p]} {s t : ℚ_[p]}
    (log : FormalLogIdentification ι P Q c s t) (hc : c 0=1)
    (hs : ‖s‖ ≤ radius p) (ht : ‖t‖ ≤ radius p)
    (sn : s ≠ 0) (tn : t ≠ 0) (st : s ≠ t) :
    2 ≤ Module.rank ℤ J := by
  have li : LinearIndependent ℤ ![P,Q] := LinearIndependent.pair_iff.mpr fun a b e =>
    independent_mod_torsion log hc hs ht sn tn st (n:=1) (by decide) (by simpa using e)
  simpa using li.cardinal_lift_le_rank

#print axioms integral_determinant
#print axioms independent_mod_torsion
#print axioms rank_at_least_two

end OMA.SemiMagicCubes.WholeSquareSexticLogRank
