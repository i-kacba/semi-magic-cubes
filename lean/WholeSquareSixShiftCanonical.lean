import WholeSquareSixShiftSymmetricHeight

/-! The quadratic height on the Mordell group from the normalized doubling sequence. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftCanonical

open WholeSquareSixShiftArithmetic
open Filter Topology

noncomputable def sample (P : E.Point) (k : ℕ) : ℝ :=
  (1/4:ℝ)^k * naive (((2:ℤ)^k) • P)

theorem sample_step (P : E.Point) (k : ℕ) :
    dist (sample P k) (sample P (k+1))≤(7/8:ℝ)*(1/4)^k := by
  let Q := ((2:ℤ)^k) • P
  have step : ((2:ℤ)^(k+1)) • P=(2:ℤ) • Q := by
    rw [pow_succ',mul_zsmul]
  rw [Real.dist_eq,sample,sample,step,pow_succ]
  change |(1/4:ℝ)^k*naive Q-((1/4:ℝ)^k*(1/4))*naive ((2:ℤ) • Q)|≤_
  have eq : (1/4:ℝ)^k*naive Q-((1/4:ℝ)^k*(1/4))*naive ((2:ℤ) • Q)=
      ((1/4:ℝ)^k/4)*(4*naive Q-naive ((2:ℤ) • Q)) := by ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤(1/4:ℝ)^k/4),abs_sub_comm]
  linarith only [mul_le_mul_of_nonneg_left (double_defect Q) (by positivity : 0≤(1/4:ℝ)^k/4)]

theorem sample_limit (P : E.Point) : ∃ t : ℝ, Tendsto (sample P) atTop (𝓝 t) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/4) (7/8) (by norm_num) (sample_step P))

noncomputable def canonical (P : E.Point) : ℝ := (sample_limit P).choose

theorem limit_value (P : E.Point) : Tendsto (sample P) atTop (𝓝 (canonical P)) :=
  (sample_limit P).choose_spec

theorem canonical_error (P : E.Point) : |naive P-canonical P|≤7/6 := by
  have e := dist_le_of_le_geometric_of_tendsto₀ (1/4) (7/8) (by norm_num) (sample_step P) (limit_value P)
  norm_num [sample,Real.dist_eq] at e ⊢
  exact e

theorem canonical_double (P : E.Point) : canonical ((2:ℤ) • P)=4*canonical P := by
  have sh : Tendsto (fun k : ℕ => sample P (k+1)) atTop (𝓝 (canonical P)) :=
    (limit_value P).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (limit_value ((2:ℤ) • P))
  apply (sh.const_mul 4).congr'
  filter_upwards with k
  unfold sample; rw [pow_succ,pow_succ,←mul_zsmul]; ring

theorem parallelogram_upper (P Q : E.Point) :
    canonical (P+Q)+canonical (P-Q)≤2*(canonical P+canonical Q) := by
  have powLim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)<1)
  have limR := (((limit_value P).add (limit_value Q)).const_mul 2).add (powLim.const_mul 4)
  simp only [mul_zero,add_zero] at limR
  apply le_of_tendsto_of_tendsto' ((limit_value (P+Q)).add (limit_value (P-Q))) limR
  intro k
  have bound := WholeSquareSixShiftSymmetricHeight.naive_parallelogram
    (((2:ℤ)^k) • P) (((2:ℤ)^k) • Q)
  change sample (P+Q) k+sample (P-Q) k≤2*(sample P k+sample Q k)+4*(1/4:ℝ)^k
  unfold sample
  rw [zsmul_add,zsmul_sub]
  linarith only [mul_le_mul_of_nonneg_left bound (by positivity : 0≤(1/4:ℝ)^k)]

theorem parallelogram (P Q : E.Point) :
    canonical (P+Q)+canonical (P-Q)=2*(canonical P+canonical Q) := by
  refine le_antisymm (parallelogram_upper P Q) ?_
  have rev := parallelogram_upper (P+Q) (P-Q)
  rw [show P+Q+(P-Q)=(2:ℤ) • P by rw [two_zsmul]; abel,
      show P+Q-(P-Q)=(2:ℤ) • Q by rw [two_zsmul]; abel,
      canonical_double,canonical_double] at rev
  linarith

theorem canonical_zero : canonical 0=0 := by
  have e := canonical_double 0
  rw [zsmul_zero] at e; linarith

theorem canonical_neg (P : E.Point) : canonical (-P)=canonical P := by
  have eq := parallelogram 0 P
  rw [zero_add,zero_sub,canonical_zero] at eq; linarith

theorem canonical_natural (n : ℕ) (P : E.Point) : canonical ((n:ℤ) • P)=(n:ℝ)^2*canonical P := by
  have pair (k : ℕ) : canonical ((k:ℤ) • P)=(k:ℝ)^2*canonical P ∧
      canonical (((k:ℤ)+1) • P)=((k:ℝ)+1)^2*canonical P := by
    induction k with
    | zero => norm_num [canonical_zero]
    | succ k ih =>
      push_cast
      refine ⟨ih.2,?_⟩
      have stepLaw := parallelogram (((k:ℤ)+1) • P) P
      have plus : ((k:ℤ)+1) • P+P=(((k:ℤ)+1)+1) • P := by simp only [add_zsmul,one_zsmul]
      have minus : ((k:ℤ)+1) • P-P=(k:ℤ) • P := by rw [add_zsmul,one_zsmul,add_sub_cancel_right]
      rw [plus,minus,ih.1,ih.2] at stepLaw
      linear_combination stepLaw
  exact (pair n).1

theorem canonical_scale (n : ℤ) (P : E.Point) : canonical (n • P)=(n:ℝ)^2*canonical P := by
  have e := canonical_natural n.natAbs P
  rw [Int.natCast_natAbs, Nat.cast_natAbs,Int.cast_abs,sq_abs] at e
  rcases le_or_gt 0 n with pos|neg
  · rwa [abs_of_nonneg pos] at e
  · rwa [abs_of_neg neg,neg_zsmul,canonical_neg] at e

noncomputable def heightLaw : HeightLaw where
  value := canonical
  scale := canonical_scale
  bounded := ⟨7/6,by rintro _ ⟨P,rfl⟩; exact canonical_error P⟩

theorem base_height : 1/3<canonical B ∧ canonical B<2/3 := heightLaw.base


#print axioms sample_step
#print axioms sample_limit
#print axioms limit_value
#print axioms canonical_error
#print axioms canonical_double
#print axioms parallelogram_upper
#print axioms parallelogram
#print axioms canonical_zero
#print axioms canonical_neg
#print axioms canonical_natural
#print axioms canonical_scale
#print axioms base_height

end OMA.SemiMagicCubes.WholeSquareSixShiftCanonical
