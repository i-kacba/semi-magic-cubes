import Scale133GenusTwoGlobalDyadicSquare
import Scale133GenusTwoGlobalNormForm
import Scale133GenusTwoGlobalUnitNorm

/-! Integral coordinates for the ramified quadratic norm form at 2. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Scale133Local UnitImage UnitBound

noncomputable section

abbrev disc : Q := -27*(k Q)^3*(k Q+4)

theorem disc_ne : disc≠0 := by norm_num [disc,k,N,D]

theorem quadratic_identity (j : L →+* Q) (a b c : Q) :
    ∃ r s : Q, quadFactor (k Q) (j θ) a b c=r^2-disc*s^2 := by
  let t := j θ
  let d := 3*t^2+18*t-6*k Q
  have h : d^2*(sigma t^2-4*piCoeff (k Q) t)=disc := by
    have e := congrArg j derivative_identity
    have ck := (by simp only [κ,k,map_div₀,map_natCast] : j κ=k Q)
    change j κ=k Q at ck
    simp only [deriv,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,ck] at e
    dsimp only [d,t,sigma,piCoeff,disc]
    linear_combination e
  have dn : d≠0 := by intro e; apply disc_ne; rw [←h,e]; ring
  let m := a-c*piCoeff (k Q) t
  let n := b+c*sigma t
  refine ⟨m+n*sigma t/2,n/(2*d),?_⟩
  change m^2+m*n*sigma t+n^2*piCoeff (k Q) t=_
  rw [←h]
  field_simp [dn]
  ring

theorem simple_norm_form (j : L →+* Q) (u : Lˣ) (hu : ∃ s : F, Algebra.norm F (u:L)=s^2) :
    ∃ a b : Q, j (u:L)=a^2-disc*b^2 := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨a,b,c,he⟩ := exists_coordinates (u:L)
  let f := j.comp ι
  have x : j (u:L)=f a+f b*j θ+f c*(j θ)^2 := by rw [he]; simp only [elem,map_add,map_mul,map_pow,f,RingHom.comp_apply]
  have nk : f (k F)=k Q := by simp only [k,map_div₀,map_natCast]
  have eq := congrArg f ((he ▸ hz : Algebra.norm F (elem a b c)=z^2))
  rw [norm_elem] at eq
  simp only [normForm,map_add,map_sub,map_pow,map_mul,map_ofNat,nk] at eq
  change normForm (k Q) (f a) (f b) (f c)=(f z)^2 at eq
  have rt : (j θ)^3+9*(j θ)^2-6*k Q*(j θ)+(k Q)^2=0 := by
    have ck : j κ=k Q := nk
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,ck] using congrArg j theta_equation
  rw [norm_factor _ _ _ _ _ rt,←x] at eq
  obtain ⟨m,n,hh⟩ := quadratic_identity j (f a) (f b) (f c)
  rw [hh] at eq
  let g := m^2-disc*n^2
  have zn : z≠0 := by intro h; have hn := (Units.map (Algebra.norm F) u).ne_zero; apply hn; change Algebra.norm F (u:L)=0; rw [hz,h]; norm_num
  have gn : g≠0 := by
    intro h; exact (pow_ne_zero 2 ((map_ne_zero f).mpr zn)) (eq.symm.trans (by change j (u:L)*g=0; rw [h,mul_zero]))
  refine ⟨f z*m/g,f z*n/g,?_⟩
  field_simp [gn]
  linear_combination g*eq


def coeff : Q := -27*64477^3*8203/1147^4

theorem coeff_norm : ‖coeff‖=1 := by
  simp only [coeff,norm_div,norm_mul,norm_neg,norm_pow]
  rw [show ‖(27:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    show ‖(64477:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    show ‖(8203:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    show ‖(1147:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide)]
  norm_num

def ci : O := ⟨coeff,coeff_norm.le⟩

theorem ci8 : r8 ci=3 := by
  have e : ci*1147^4= -27*64477^3*8203 := Subtype.ext (by change coeff*1147^4= -27*64477^3*8203; norm_num [coeff])
  have r := congrArg r8 e
  simp only [map_mul,map_neg,map_pow,map_ofNat] at r
  exact (by decide +kernel : ∀ a : ZMod 8, a*1147^4= -27*64477^3*8203 → a=3) _ r

theorem normalized_form (j : L →+* Q) (u : Lˣ) (hu : ∃ s : F, Algebra.norm F (u:L)=s^2) :
    ∃ a b : Q, j (u:L)=a^2-2*coeff*b^2 := by
  obtain ⟨a,b,e⟩ := simple_norm_form j u hu
  refine ⟨a,32*b,?_⟩
  rw [e,show disc=2*coeff*32^2 by norm_num [disc,coeff,k,N,D]]
  ring

theorem integral_coordinates (x : O) {a b : Q} (rep : (x:Q)=a^2-2*coeff*b^2) :
    ‖a‖≤1 ∧ ‖b‖≤1 := by
  let c := -(2*coeff*b^2)
  have byInt : ‖b‖≤1 := by
    by_contra! h
    have bn : b≠0 := by intro z; norm_num [z] at h
    have cn : coeff≠0 := norm_ne_zero_iff.mp (coeff_norm.trans_ne one_ne_zero)
    have bc : 2*coeff*b^2≠0 := mul_ne_zero (mul_ne_zero (by norm_num) cn) (pow_ne_zero _ bn)
    have vcoeff : coeff.valuation=0 := by
      have n := Padic.norm_eq_zpow_neg_valuation cn
      rw [coeff_norm,show (1:ℝ)=2^(0:ℤ) by norm_num] at n
      have o := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp n
      omega
    have vc : (2*coeff*b^2).valuation=1+2*b.valuation := by
      rw [Padic.valuation_mul (mul_ne_zero (by norm_num) cn) (pow_ne_zero _ bn),
        Padic.valuation_mul (by norm_num) cn,show (2:Q).valuation=1 from Padic.valuation_p,vcoeff,Padic.valuation_pow]
      ring
    have bv : b.valuation<0 := lt_of_not_ge (fun z => h.not_ge ((Padic.norm_le_one_iff_val_nonneg b).mpr z))
    have big : 1<‖c‖ := by
      rw [show ‖c‖=‖2*coeff*b^2‖ from norm_neg _]
      exact lt_of_not_ge (fun z => by have m := (Padic.norm_le_one_iff_val_nonneg _).mp z; omega)
    have diff : ‖a^2‖≠‖c‖ := by
      intro e
      by_cases an : a=0
      · simp [an] at e; linarith
      rw [show ‖c‖=‖2*coeff*b^2‖ from norm_neg _,Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ an),
        Padic.norm_eq_zpow_neg_valuation bc] at e
      have v := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp e
      rw [vc,Padic.valuation_pow] at v
      omega
    have e : (x:Q)=a^2+c := by simpa only [c,sub_eq_add_neg] using rep
    have le : ‖(x:Q)‖≤1 := x.2
    rw [e,Padic.add_eq_max_of_ne diff] at le
    exact big.not_ge ((le_max_right ..).trans le)
  let B : O := ⟨b,byInt⟩
  have e : a^2=((x+2*ci*B^2:O):Q) := by change a^2=(x:Q)+2*coeff*b^2; linear_combination -rep
  exact ⟨integral_of_square _ e,byInt⟩

theorem unit_residues (j : L →+* Q) (u : Lˣ) (hu : ∃ s : F, Algebra.norm F (u:L)=s^2)
    (x : O) (hx : (x:Q)=j (u:L)) (ux : ‖(x:Q)‖=1) : r8 x=1 ∨ r8 x=3 := by
  obtain ⟨a,b,eq⟩ := normalized_form j u hu
  have rep := hx.trans eq
  obtain ⟨ha,hb⟩ := integral_coordinates x rep
  let A : O := ⟨a,ha⟩
  let B : O := ⟨b,hb⟩
  have e := congrArg r8 (show x=A^2-2*ci*B^2 from Subtype.ext rep)
  simp only [map_sub,map_pow,map_mul,map_ofNat,ci8] at e
  have odd : down2 (r8 x)≠0 := by
    rw [down2_spec]
    intro h
    have lt := (small_iff x).mpr h
    change ‖(x:Q)‖<1 at lt
    linarith
  exact (by decide +kernel : ∀ r s t : ZMod 8, down2 r≠0 → r=s^2-2*3*t^2 → r=1 ∨ r=3) _ _ _ odd e

#print axioms disc
#print axioms disc_ne
#print axioms quadratic_identity
#print axioms simple_norm_form
#print axioms coeff
#print axioms coeff_norm
#print axioms ci
#print axioms ci8
#print axioms normalized_form
#print axioms integral_coordinates
#print axioms unit_residues

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
