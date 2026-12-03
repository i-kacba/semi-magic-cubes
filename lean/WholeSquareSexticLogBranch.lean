import WholeSquareSexticLogSeries
import Mathlib.RingTheory.PowerSeries.Catalan

/-! Construction and evaluation of the integral plus-branch series. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticLogBranch

open PowerSeries Filter IsUltrametricDist

section Formal

variable {R : Type*} [CommRing R]

/-- Over any commutative ring the root with constant term one needs no
division by two. A Catalan substitution solves the quadratic. -/
theorem plus_series_exists (h k : R) :
    ∃ T : PowerSeries R, constantCoeff T=1 ∧
      T^2+(C h*X-1)*T-C k*X=0 := by
  let U : PowerSeries R := 1+C h*X
  let W : PowerSeries R := C (k-h)*X
  let V := invOfUnit U 1
  have UV : U*V=1 := mul_invOfUnit U 1 (by simp [U])
  let a := -(W*V^2)
  have a0 : constantCoeff a=0 := by simp [a,W]
  let sub : PowerSeries R →ₐ[R] PowerSeries R :=
    substAlgHom (HasSubst.of_constantCoeff_zero' a0)
  let G := PowerSeries.map (Nat.castRingHom R) catalanSeries
  have ge : G^2*X+1=G := by
    simpa only [G,map_add,map_mul,map_pow,map_one,map_X] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  let F := sub G
  have he : F^2*a+1=F := by
    simpa only [F,map_add,map_mul,map_pow,map_one,sub,substAlgHom_X] using congrArg sub ge
  let b := W*V*F
  have eq : U*b+b^2=W := by
    change F^2 * (-(W*V^2))+1=F at he
    dsimp only [b]
    linear_combination -W*he + W*F*UV
  refine ⟨1+b,by simp [b,W],?_⟩
  have sum : C (k-h)=C k-C h := map_sub C k h
  dsimp only [U,W] at eq
  rw [sum] at eq
  linear_combination eq

end Formal

variable {p : ℕ} [hp : Fact p.Prime]

private theorem raw_summable {w : ℚ_[p]} (hw : ‖w‖ < 1) (F : PowerSeries ℤ_[p]) :
    Summable fun n : ℕ => ‖(coeff (R:=ℤ_[p]) n F : ℚ_[p])*w^n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg _) hw)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)

private noncomputable def value (w : ℚ_[p]) (F : PowerSeries ℤ_[p]) : ℚ_[p] :=
  ∑' n : ℕ, (coeff (R:=ℤ_[p]) n F : ℚ_[p])*w^n

private theorem value_C (w : ℚ_[p]) (b : ℤ_[p]) : value w (C b)=b := by
  rw [value,tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_C,hn]

private theorem value_X (w : ℚ_[p]) : value w X=w := by
  rw [value,tsum_eq_single 1]
  · simp
  · intro n hn
    simp [coeff_X,hn]

private noncomputable def diskEval {w : ℚ_[p]} (hw : ‖w‖ < 1) :
    PowerSeries ℤ_[p] →+* ℚ_[p] where
  toFun := value w
  map_zero' := by simp [value]
  map_one' := by simpa using value_C w 1
  map_add' F G := by
    simpa only [value,map_add,PadicInt.coe_add,add_mul] using
      ((raw_summable hw F).of_norm.tsum_add (raw_summable hw G).of_norm)
  map_mul' F G := by
    change value w (F*G)=(∑' n, (coeff (R:=ℤ_[p]) n F : ℚ_[p])*w^n)*
      ∑' n, (coeff (R:=ℤ_[p]) n G : ℚ_[p])*w^n
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (raw_summable hw F) (raw_summable hw G)]
    unfold value
    congr 1
    funext n
    rw [coeff_mul,PadicInt.coe_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have e : i.1+i.2=n := by simpa using hi
    rw [← e,pow_add,PadicInt.coe_mul]
    ring

private theorem value_le_one {w : ℚ_[p]} (hw : ‖w‖ < 1) (F : PowerSeries ℤ_[p]) :
    ‖value w F‖ ≤ 1 := by
  apply le_of_tendsto' (raw_summable hw F).of_norm.hasSum.norm
  intro s
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro n _
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ (PadicInt.norm_le_one _) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hw.le)

private theorem value_close {w : ℚ_[p]} (hw : ‖w‖ < 1)
    {F : PowerSeries ℤ_[p]} (one : constantCoeff F=1) :
    ‖value w F-1‖ ≤ ‖w‖ := by
  let ev := diskEval hw
  change ‖ev F-1‖ ≤ _
  have hC : C (constantCoeff F) = (1:PowerSeries ℤ_[p]) := by simp [one]
  rw [← map_one ev, ← map_sub ev, ← hC, sub_const_eq_X_mul_shift, map_mul]
  change ‖value w X * value w (PowerSeries.mk fun n => coeff (n+1) F)‖ ≤ _
  rw [value_X,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (value_le_one hw _)

theorem plus_root_unique {w T U : ℚ_[p]} (h k : ℤ_[p]) (hw : ‖w‖<1)
    (ht : ‖T-1‖<1) (hu : ‖U-1‖<1)
    (et : T^2+((h:ℚ_[p])*w-1)*T-(k:ℚ_[p])*w=0)
    (eu : U^2+((h:ℚ_[p])*w-1)*U-(k:ℚ_[p])*w=0) : T=U := by
  by_contra nf
  have sum := WholeSquareShiftDisk.other_root et eu nf
  have cancel : (T-1)+(U-1)+(h:ℚ_[p])*w=-1 := by linear_combination sum
  have a1 : ‖(T-1)+(U-1)‖<1 := (Padic.nonarchimedean _ _).trans_lt (max_lt_iff.mpr ⟨ht,hu⟩)
  have a2 : ‖(h:ℚ_[p])*w‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one h)).trans_lt hw
  have z := (Padic.nonarchimedean ((T-1)+(U-1)) ((h:ℚ_[p])*w)).trans_lt
    (max_lt_iff.mpr ⟨a1,a2⟩)
  rw [cancel,norm_neg,norm_one] at z
  exact (lt_irrefl _ z)

/-- The single integral reciprocal series evaluates to the inverse of the
actual normalized ordinate at every point on the plus branch. -/
theorem reciprocal_hasSum (h k : ℤ_[p]) :
    ∃ c : ℕ → ℤ_[p], c 0=1 ∧
      ∀ (s T : ℚ_[p]), ‖s‖<1 → ‖T-1‖<1 →
        T^2+((h:ℚ_[p])*s^3-1)*T-(k:ℚ_[p])*s^3=0 →
        ‖2*T+(h:ℚ_[p])*s^3-1‖=1 ∧
        HasSum (fun n => (c n : ℚ_[p])*s^(3*n)) (2*T+(h:ℚ_[p])*s^3-1)⁻¹ := by
  obtain ⟨F,F0,Fe⟩ := plus_series_exists h k
  let B := 2*F+C h*X-1
  have B0 : constantCoeff B=1 := by norm_num [B,F0,map_ofNat]
  let G := invOfUnit B 1
  have BG : B*G=1 := mul_invOfUnit B 1 B0
  refine ⟨fun n => coeff n G,?_ ,?_⟩
  · change coeff 0 G=1
    rw [coeff_zero_eq_constantCoeff_apply]
    simp [G]
  intro s T hs ht eq
  have wsmall : ‖s^3‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
  let ev := diskEval wsmall
  have close : ‖(ev F)-1‖<1 := (value_close wsmall F0).trans_lt wsmall
  have ef := congrArg ev Fe
  simp only [map_sub,map_add,map_mul,map_pow,map_one,map_zero,show ev (C h)=(h:ℚ_[p]) from
    value_C _ _,show ev (C k)=(k:ℚ_[p]) from value_C _ _,
    show ev X=s^3 from value_X _] at ef
  have same : ev F=T := plus_root_unique h k wsmall close ht ef eq
  have eB : ev B=2*T+(h:ℚ_[p])*s^3-1 := by
    simp only [B,map_sub,map_add,map_mul,map_ofNat,map_one,same,
      show ev (C h)=(h:ℚ_[p]) from value_C _ _,show ev X=s^3 from value_X _]
  have eG : ev G=(2*T+(h:ℚ_[p])*s^3-1)⁻¹ := by
    have m : (2*T+(h:ℚ_[p])*s^3-1)*ev G=1 := by
      simpa only [map_mul,map_one,eB] using congrArg ev BG
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact m)
  have unit : ‖2*T+(h:ℚ_[p])*s^3-1‖=1 := by
    rw [← eB]
    apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=1) ?_).trans norm_one
    rw [norm_one]
    exact (value_close wsmall B0).trans_lt wsmall
  have hsum : HasSum (fun n : ℕ => (coeff (R:=ℤ_[p]) n G : ℚ_[p])*(s^3)^n) (ev G) :=
    (raw_summable wsmall G).of_norm.hasSum
  rw [eG] at hsum
  exact ⟨unit, by simpa only [← pow_mul] using hsum⟩

noncomputable def reciprocalCoeff (h k : ℤ_[p]) : ℕ → ℤ_[p] :=
  (reciprocal_hasSum h k).choose

theorem reciprocalCoeff_zero (h k : ℤ_[p]) : reciprocalCoeff h k 0=1 :=
  (reciprocal_hasSum h k).choose_spec.1

theorem reciprocalCoeff_spec (h k : ℤ_[p]) (s T : ℚ_[p]) (hs : ‖s‖<1) (ht : ‖T-1‖<1)
    (eq : T^2+((h:ℚ_[p])*s^3-1)*T-(k:ℚ_[p])*s^3=0) :
    ‖2*T+(h:ℚ_[p])*s^3-1‖=1 ∧
    HasSum (fun n => (reciprocalCoeff h k n : ℚ_[p])*s^(3*n)) (2*T+(h:ℚ_[p])*s^3-1)⁻¹ :=
  (reciprocal_hasSum h k).choose_spec.2 s T hs ht eq

#print axioms plus_series_exists
#print axioms plus_root_unique
#print axioms reciprocal_hasSum
#print axioms reciprocalCoeff_zero
#print axioms reciprocalCoeff_spec

end OMA.SemiMagicCubes.WholeSquareSexticLogBranch
