import Scale133GenusTwoGlobalNormForm
import Scale133GenusTwoGlobalUnitNorm

/-! The real simple component of every norm-square class is positive. -/

namespace OMA.SemiMagicCubes.Scale133Global.RealPlace

open UnitImage UnitBound Scale133Local

noncomputable section

theorem positive_factor (j : L →+* ℝ) (a b c : ℝ) :
    0≤quadFactor (k ℝ) (j θ) a b c := by
  let t := j θ
  let d := 3*t^2+18*t-6*k ℝ
  have ck : j κ=k ℝ := by simp only [κ,k,map_div₀,map_natCast]
  have e := congrArg j derivative_identity
  simp only [deriv,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,ck] at e
  have neg : d^2*(sigma t^2-4*piCoeff (k ℝ) t)<0 := by
    calc _ = -27*(k ℝ)^3*(k ℝ+4) := by dsimp only [d,t,sigma,piCoeff]; linear_combination e
         _ < 0 := by norm_num [k,N,D]
  have pos : 0<4*piCoeff (k ℝ) t-sigma t^2 := by
    by_contra! h
    exact (not_le_of_gt neg) (mul_nonneg (sq_nonneg d) (by linarith))
  let m := a-c*piCoeff (k ℝ) t
  let n := b+c*sigma t
  change 0 ≤ m^2+m*n*sigma t+n^2*piCoeff (k ℝ) t
  nlinarith only [sq_nonneg (2*m+n*sigma t),mul_nonneg pos.le (sq_nonneg n)]

theorem norm_square_positive (j : L →+* ℝ) (u : Lˣ)
    (hu : ∃ z : F, Algebra.norm F (u:L)=z^2) : 0<j (u:L) := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨a,b,c,he⟩ := exists_coordinates (u:L)
  let f := j.comp ι
  have nk : f (k F)=k ℝ := by simp only [k,map_div₀,map_natCast]
  have x : j (u:L)=f a+f b*j θ+f c*(j θ)^2 := by rw [he]; simp only [elem,map_add,map_mul,map_pow,f,RingHom.comp_apply]
  have eq := congrArg f ((he ▸ hz : Algebra.norm F (elem a b c)=z^2))
  rw [norm_elem] at eq
  simp only [normForm,map_add,map_sub,map_pow,map_mul,map_ofNat,nk] at eq
  change normForm (k ℝ) (f a) (f b) (f c)=(f z)^2 at eq
  have rt : (j θ)^3+9*(j θ)^2-6*(k ℝ)*(j θ)+(k ℝ)^2=0 := by
    have e := congrArg j theta_equation
    have ck : j κ=k ℝ := nk
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero,ck] using e
  rw [norm_factor _ _ _ _ _ rt,←x] at eq
  have zn : z≠0 := by intro h; apply (Units.map (Algebra.norm F) u).ne_zero; change Algebra.norm F (u:L)=0; rw [hz,h]; norm_num
  have hp := sq_pos_of_ne_zero ((map_ne_zero f).mpr zn)
  by_contra! h
  exact hp.not_ge (eq ▸ mul_nonpos_of_nonpos_of_nonneg h (positive_factor j ..))

theorem ordinary_pass (q : ordinary) (j : L →+* ℝ) :
    ∃ (u : Lˣ) (z : ℝ), (u:Classes L)=q.val ∧ j (u:L)=z^2 := by
  obtain ⟨u,eu,hs⟩ := q.2
  exact ⟨fieldUnit L u,Real.sqrt (j (fieldUnit L u:L)),eu,(Real.sq_sqrt (norm_square_positive j _ hs).le).symm⟩

#print axioms positive_factor
#print axioms norm_square_positive
#print axioms ordinary_pass

end
end OMA.SemiMagicCubes.Scale133Global.RealPlace
