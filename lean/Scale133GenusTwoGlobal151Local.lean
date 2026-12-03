import Scale133GenusTwoGlobalField

/-! The simple branch of the cubic at the bad prime 151. -/

namespace OMA.SemiMagicCubes.Scale133Global.At151

open Polynomial Scale133Local

noncomputable section

instance : Fact (Nat.Prime 151) := ⟨by decide⟩
abbrev Q := ℚ_[151]
abbrev O := ℤ_[151]

theorem k_value : k Q = (151:Q)*1708/1147 := by norm_num [k,N,D]

theorem k_norm : ‖k Q‖=(151:ℝ)⁻¹ := by
  have p : ‖(151:Q)‖=(151:ℝ)⁻¹ := Padic.norm_p
  have a : ‖(1708:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have b : ‖(1147:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  rw [k_value,norm_div,norm_mul,p,a,b,mul_one,div_one]

theorem k_small : ‖k Q‖<1 := by rw [k_norm]; norm_num

theorem k_valuation : (k Q).valuation=1 := by
  have v := Padic.norm_eq_zpow_neg_valuation (x:=k Q) (by rw [k_value]; norm_num)
  rw [k_norm,show (151:ℝ)⁻¹=151^(-1:ℤ) by norm_num] at v
  have eq := (zpow_right_inj₀ (by norm_num : (0:ℝ)<151) (by norm_num : (151:ℝ)≠1)).mp v
  omega

theorem hensel_simple (f : O[X]) (a : O) (h : ‖aeval a f‖<1)
    (unit : ‖aeval a f.derivative‖=1) :
    ∃ t : O, aeval t f=0 ∧ ‖t-a‖<1 ∧ ∀ z : O, aeval z f=0 → ‖z-a‖<1 → z=t := by
  have cond : ‖aeval a f‖<‖aeval a f.derivative‖^2 := by rw [unit,one_pow]; exact h
  obtain ⟨t,ht,near,_,uniq⟩ := hensels_lemma cond
  exact ⟨t,ht,by rwa [unit] at near,by simpa only [unit] using uniq⟩

theorem small_add {a b : Q} (ha : ‖a‖<1) (hb : ‖b‖<1) : ‖a+b‖<1 :=
  (Padic.nonarchimedean _ _).trans_lt (max_lt ha hb)

theorem small_sub {a b : Q} (ha : ‖a‖<1) (hb : ‖b‖<1) : ‖a-b‖<1 := by
  rw [sub_eq_add_neg]; apply small_add ha; rwa [norm_neg]

theorem square_near {a : Q} (h : ‖a-1‖<1) : ∃ z : Q, a=z^2 := by
  have ha := Padic.norm_eq_of_norm_sub_lt_right (z2:=(1:Q)) (by simpa using h)
  let t : O := ⟨a,by simpa using ha.le⟩
  let f : O[X] := X^2-C t
  have near : ‖aeval (1:O) f‖<1 := by
    simp only [f,map_sub,map_pow,aeval_X,aeval_C,one_pow]
    change ‖1-a‖<1
    rwa [norm_sub_rev]
  have unit : ‖aeval (1:O) f.derivative‖=1 := by
    rw [show aeval (1:O) f.derivative=2 by simp [f]; norm_num]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 151 2)
  obtain ⟨z,hz,_,_⟩ := hensel_simple f 1 near unit
  have e : z^2=t := sub_eq_zero.mp (by simpa [f] using hz)
  exact ⟨z,congrArg (fun u : O => (u:Q)) e.symm⟩

theorem simple_root : ∃ t : Q, rhs (k Q) t=0 ∧ ‖t+9‖<1 := by
  let c : O := ⟨k Q,k_small.le⟩
  let f : O[X] := X^3+C 9*X^2-C (6*c)*X+C (c^2)
  have he : aeval (-9:O) f=54*c+c^2 := by simp [f]; ring
  have hd : aeval (-9:O) f.derivative=81-6*c := by
    simp only [f,derivative_add,derivative_sub,derivative_C,derivative_X,derivative_mul,derivative_X_pow]; simp; ring
  have c6 : ‖(6:O)*c‖<1 := PadicInt.norm_lt_one_mul k_small
  have c54 : ‖(54:O)*c‖<1 := PadicInt.norm_lt_one_mul k_small
  have c2 : ‖c^2‖<1 := by rw [pow_two]; exact PadicInt.norm_lt_one_mul k_small
  have unit81 : ‖(81:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have unit : ‖aeval (-9:O) f.derivative‖=1 := by
    rw [hd]; change ‖(81:Q)-6*k Q‖=1
    apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=(81:Q)) _).trans unit81
    rw [sub_sub_cancel_left, norm_neg,unit81]; exact c6
  obtain ⟨z,hz,near,_⟩ := hensel_simple f (-9) (by rw [he]; exact PadicInt.norm_lt_one_add c54 c2) unit
  have eq : z^3+9*z^2-6*c*z+c^2=0 := by
    simpa [f] using hz
  exact ⟨z,congrArg (fun u : O => (u:Q)) eq,by change ‖z+9‖<1; rwa [sub_neg_eq_add] at near⟩

/-- At the simple branch every local point has a square representative.
The two norm cases include points with nonintegral abscissa. -/
theorem local_square {t x y : Q} (root : rhs (k Q) t=0) (near : ‖t+9‖<1)
    (point : y^2=rhs (k Q) x) : ∃ z : Q, x-t=z^2 := by
  have u9 : ‖(9:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have tn : ‖t‖=1 := by
    apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=(-9:Q)) _).trans (by simpa using u9)
    simpa [u9] using near
  by_cases hx : ‖x‖<1
  · have near1 : ‖(x-t)/9-1‖<1 := by
      rw [show (x-t)/9-1=(x-(t+9))/9 by ring,norm_div,u9,div_one]
      exact small_sub hx near
    obtain ⟨z,h⟩ := square_near near1
    exact ⟨3*z,by linear_combination 9*h⟩
  · have x1 := le_of_not_gt hx
    have x0 : x≠0 := by rintro rfl; simp at hx
    let a := t+9
    let b := t*a-6*k Q
    have bsmall : ‖b‖<1 := by
      apply small_sub
      · rw [norm_mul,tn,one_mul]; exact near
      · rw [norm_mul,show ‖(6:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),one_mul]
        exact k_small
    have asmall : ‖a/x‖<1 := by rw [norm_div]; exact (div_lt_one (by positivity)).mpr (near.trans_le x1)
    have bs : ‖b/x^2‖<1 := by
      rw [norm_div,norm_pow]; exact (div_lt_one (by positivity)).mpr (bsmall.trans_le (one_le_pow₀ x1))
    have aux := square_near (a:=1+(a/x+b/x^2)) (by simpa only [add_sub_cancel_left] using small_add asmall bs)
    obtain ⟨z,hz⟩ := aux
    have q : x^2+a*x+b=(x*z)^2 := by field_simp [x0] at hz; linear_combination hz
    have zn : z≠0 := by
      rintro rfl; have sm := small_add asmall bs
      have e : a/x+b/x^2= -1 := by linear_combination hz
      simp [e] at sm
    have prod : y^2=(x-t)*(x^2+a*x+b) := by
      dsimp only [a,b,rhs] at *
      linear_combination point+root
    refine ⟨y/(x*z),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero x0 zn)),←q,←prod]

#print axioms k_value
#print axioms k_norm
#print axioms k_small
#print axioms k_valuation
#print axioms hensel_simple
#print axioms small_add
#print axioms small_sub
#print axioms square_near
#print axioms simple_root
#print axioms local_square

end
end OMA.SemiMagicCubes.Scale133Global.At151
