import Scale133GenusTwoGlobalDyadicOrdinary
import Scale133GenusTwoGlobalRealSign

/-! The rational cubic factor and an integral multiplication table. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open Polynomial Scale133Local UnitBound NumberField NumberField.InfinitePlace
noncomputable section

def poly : ℚ[X] := X^3+C 9*X^2-C (6*k ℚ)*X+C ((k ℚ)^2)

theorem deg : poly.natDegree=3 := by unfold poly; compute_degree!

theorem irr : Irreducible poly := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x hx
  have eq : x^3+9*x^2-6*k ℚ*x+(k ℚ)^2=0 := by simpa [Polynomial.IsRoot,poly] using hx
  apply noRoot (algebraMap ℚ F x)
  simpa only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_ofNat,map_natCast,map_zero] using congrArg (algebraMap ℚ F) eq

instance factIrr : Fact (Irreducible poly) := ⟨irr⟩
abbrev K := AdjoinRoot poly
abbrev tK := AdjoinRoot.root poly

theorem degree : Module.finrank ℚ K=3 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {poly})=3
  rw [finrank_quotient_span_eq_natDegree,deg]

instance numField : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [degree]; decide)

theorem tK_eq : tK^3+9*tK^2-6*(k K)*tK+(k K)^2=0 := by
  have e := AdjoinRoot.mk_self (f:=poly)
  change AdjoinRoot.mk poly (X^3+C 9*X^2-C (6*k ℚ)*X+C ((k ℚ)^2))=0 at e
  simpa only [map_add,map_sub,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,tK,k,map_div₀,map_ofNat,map_natCast] using e

def inc : K →+* L := AdjoinRoot.lift (algebraMap ℚ L) θ (by
  change aeval θ poly=0
  simp only [poly,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,k,map_div₀,map_natCast,map_ofNat]
  simpa only [κ,k,map_div₀,map_natCast] using theta_equation)

theorem inc_root : inc tK=θ := AdjoinRoot.lift_root _

theorem real_unique (f g : K →+* ℝ) : f=g := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  have eq (h : K →+* ℝ) : rhs (k ℝ) (h tK)=0 := by
    simpa only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_natCast,map_ofNat,map_zero] using congrArg h tK_eq
  exact real_root_unique (eq g) (eq f)

theorem card_square_classes : Nat.card (ModSq (U K))=4 := by
  have odd : Odd (Module.finrank ℚ K) := by rw [degree]; decide
  have r := one_real (K:=K) odd real_unique
  have c := card_add_two_mul_card_eq_rank K
  rw [degree,r] at c
  have cp : nrComplexPlaces K=1 := by omega
  rw [ordinary_square_card odd]
  simp [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,r,cp]

abbrev m : ℕ := 1147
def s : K := 3-k K/tK
def beta : K := (m:K)*(s-1)
def gamma : K := (beta^2+m*beta-2*(m:K)^2)/(4*m)

theorem s_rel : s^2= -tK ∧ s^3=3*s^2+k K := by
  have tn : tK≠0 := by intro h; have e := tK_eq; rw [h] at e; norm_num [k,N,D] at e
  have h : s^2= -tK := by unfold s; field_simp [tn]; linear_combination tK_eq
  refine ⟨h,?_⟩
  rw [pow_succ s 2,h]
  unfold s
  field_simp [tn]
  ring

theorem beta_cube : beta^3=3*(m:K)^2*beta+342324093018 := by
  unfold beta
  have e := s_rel.2
  norm_num [k,N,D] at e
  linear_combination (1147:K)^3*e

theorem table : beta^2=2*(m:K)^2-m*beta+4*m*gamma ∧
    beta*gamma=(65624*m:ℕ)+m*gamma ∧ gamma^2=(32812*m:ℕ)+16406*beta := by
  unfold gamma
  norm_num [m]
  constructor
  · ring
  constructor
  · linear_combination beta_cube/4588
  · linear_combination (beta+2294)*beta_cube/(4588^2)

theorem integral_beta : IsIntegral ℤ beta := by
  refine ⟨X^3-C 3946827*X-C 342324093018,?_,?_⟩
  · monicity!
  · simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,map_ofNat]
    linear_combination beta_cube

theorem integral_gamma : IsIntegral ℤ gamma :=
  IsIntegral.of_pow (n:=2) (by decide) (by
    rw [table.2.2]
    exact (isIntegral_natCast _).add ((isIntegral_natCast 16406).mul integral_beta))

#print axioms poly
#print axioms deg
#print axioms irr
#print axioms factIrr
#print axioms K
#print axioms tK
#print axioms degree
#print axioms numField
#print axioms tK_eq
#print axioms inc
#print axioms inc_root
#print axioms real_unique
#print axioms card_square_classes
#print axioms m
#print axioms s
#print axioms beta
#print axioms gamma
#print axioms s_rel
#print axioms beta_cube
#print axioms table
#print axioms integral_beta
#print axioms integral_gamma

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
