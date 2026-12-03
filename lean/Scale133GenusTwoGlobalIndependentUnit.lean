import Scale133GenusTwoGlobalOrdinary151
import Scale133GenusTwoGlobalDyadicPlace

/-! A square-norm S-unit passing all tests at 151 and failing the dyadic
simple-branch valuation test. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitImage

open Scale133Local At151

noncomputable section

def nDer : F := 27*(k F)^3*(k F+4)

theorem nDer_ne : nDer≠0 := by norm_num [nDer,k,N,D]

theorem norm_deriv : Algebra.norm F deriv=nDer := by
  have e : deriv=elem (-6*k F) 18 3 := by simp only [elem,map_neg,map_mul,map_ofNat,deriv]; ring
  rw [e,norm_elem]
  unfold normForm nDer
  ring

theorem deriv_ne : deriv≠0 := by intro h; apply nDer_ne; rw [←norm_deriv,h,Algebra.norm_zero]

def twist : Lˣ := Units.mk0 (ι nDer*deriv) (mul_ne_zero ((map_ne_zero ι).mpr nDer_ne) deriv_ne)

def extra : Lˣ := twist*excluded

theorem twist_norm : Algebra.norm F (twist:L)=(nDer^2)^2 := by
  change Algebra.norm F (ι nDer*deriv)=_
  rw [map_mul,Algebra.norm_algebraMap,norm_deriv,cubic_relative_degree]
  ring

theorem extra_norm : Algebra.norm F (extra:L)=(nDer^2*cF^3)^2 := by
  change Algebra.norm F ((twist:L)*(excluded:L))=_
  rw [map_mul,twist_norm,excluded_norm,mul_pow]

theorem twist_unit {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (away : v (bad:L)=1) : v (twist:L)=1 := by
  obtain ⟨v3,vk,vs⟩ := good_units v away
  have v27 : v (27:L)=1 := by rw [show (27:L)=3^3 by norm_num,map_pow,v3,one_pow]
  change v (ι nDer*deriv)=1
  simp only [nDer,map_mul,map_pow,map_add,map_ofNat,good_derivative v away,v27,vk,vs,one_pow,one_mul]

theorem extra_unit {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (away : v (bad:L)=1) : v (extra:L)=1 := by
  change v ((twist:L)*(excluded:L))=1
  rw [map_mul,twist_unit v away,excluded_unit v away,one_mul]

theorem extra_before : (extra : Classes L)∈candidates noTests :=
  ⟨extra,rfl,⟨_,extra_norm⟩,fun v h => ⟨1,by rw [extra_unit v h,one_pow]⟩,fun i => i.elim⟩

theorem deriv_at151 (j : L →+* Q) : ‖j deriv‖=1 := by
  have ksmall := k_small
  have jt : ‖j θ‖=1 := by
    have nine : ‖(-9:Q)‖=1 := by rw [norm_neg]; exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
    apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=(-9:Q)) _).trans nine
    simpa only [sub_neg_eq_add,nine] using all_near j
  let t : O := ⟨j θ,jt.le⟩
  let r : O := 3*(t-3)
  have c : j κ=k Q := maps_k (j.comp ι)
  have n81 : ‖(81:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=(81:Q)) _).trans n81
  rw [n81,show j deriv-81=(r:Q)*(j θ+9)-6*k Q by
    simp only [deriv,map_add,map_sub,map_mul,map_pow,map_ofNat,c]; change _=3*(j θ-3)*(j θ+9)-6*k Q; ring]
  apply At151.small_sub
  · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right r.2 (norm_nonneg _) (all_near j)
  · rw [norm_mul,show ‖(6:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),one_mul]
    exact ksmall

theorem extra_at151 (j : L →+* Q) : (j (extra:L)).valuation=4 := by
  have c : j κ=k Q := maps_k (j.comp ι)
  have nd : j (ι nDer)= -disc := by
    simp only [nDer,map_add,map_mul,map_pow,map_ofNat,c,disc]; ring
  have ndv : (-disc).valuation=3 := (valuation_of_norm_eq (neg_ne_zero.mpr disc_ne) disc_ne (norm_neg _)).trans disc_valuation
  change (j ((ι nDer*deriv)*(excluded:L))).valuation=4
  rw [map_mul,map_mul,nd,Padic.valuation_mul (mul_ne_zero (neg_ne_zero.mpr disc_ne) ((map_ne_zero j).mpr deriv_ne))
    ((map_ne_zero j).mpr excluded.ne_zero),Padic.valuation_mul (neg_ne_zero.mpr disc_ne) ((map_ne_zero j).mpr deriv_ne),
    ndv,unit_valuation (deriv_at151 j),excluded_at]
  decide

theorem extra_passes151 : passes (extra : Classes L) := by
  intro j
  apply (test_iff_even j extra ⟨_,extra_norm⟩).mpr
  rw [extra_at151]; decide

theorem excluded_dyadic_norm : ‖Dyadic.place (excluded:L)‖=(2:ℝ)⁻¹^2 := by
  let j := Dyadic.place
  have jk : j (ι (k F))=k Dyadic.Q := Dyadic.mapped_k
  have kc : j cL=k Dyadic.Q/3 := by simp only [cL,cF,map_div₀,map_ofNat,jk]
  have cn : ‖j cL‖=(2:ℝ)⁻¹^2 := by
    rw [kc,norm_div,Dyadic.k_norm,show ‖(3:Dyadic.Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),div_one]
  have dd : ‖j (cL-θ)‖=1 := by
    rw [map_sub,sub_eq_add_neg,Padic.add_eq_max_of_ne (by rw [norm_neg,Dyadic.theta_norm,cn]; norm_num),
      norm_neg,Dyadic.theta_norm,cn]; norm_num
  change ‖j (cL*(cL-θ))‖=_
  rw [map_mul,norm_mul,cn,dd,mul_one]

theorem extra_dyadic_norm : ‖Dyadic.place (extra:L)‖=(2:ℝ)⁻¹^13 := by
  let j := Dyadic.place
  have jk : j (ι (k F))=k Dyadic.Q := Dyadic.mapped_k
  have nk : j (ι nDer)=27*(k Dyadic.Q)^3*(k Dyadic.Q+4) := by
    simp only [nDer,map_mul,map_pow,map_add,map_ofNat,jk]
  change ‖j ((ι nDer*deriv)*(excluded:L))‖=_
  rw [map_mul,map_mul,nk,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,
    show ‖(27:Dyadic.Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    Dyadic.k_norm,Dyadic.shift_norm,Dyadic.derivative_norm,excluded_dyadic_norm]
  norm_num

theorem extra_at2 : (Dyadic.place (extra:L)).valuation=13 := by
  have h := Padic.norm_eq_zpow_neg_valuation ((map_ne_zero Dyadic.place).mpr extra.ne_zero)
  rw [extra_dyadic_norm,show (2:ℝ)⁻¹^13=2^(-13:ℤ) by norm_num] at h
  have e := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp h
  omega

#print axioms nDer
#print axioms nDer_ne
#print axioms norm_deriv
#print axioms deriv_ne
#print axioms twist
#print axioms extra
#print axioms twist_norm
#print axioms extra_norm
#print axioms twist_unit
#print axioms extra_unit
#print axioms extra_before
#print axioms deriv_at151
#print axioms extra_at151
#print axioms extra_passes151
#print axioms excluded_dyadic_norm
#print axioms extra_dyadic_norm
#print axioms extra_at2

end
end OMA.SemiMagicCubes.Scale133Global.UnitImage
