import Scale133GenusTwoGlobalSPrimes

/-! Half-exponents of principal fractional ideals and the parity support. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField IsDedekindDomain FractionalIdeal IsLocalization
open scoped nonZeroDivisors BigOperators WithZero

noncomputable section

abbrev FI := FractionalIdeal R⁰ L
abbrev J := FIˣ
abbrev principal : Lˣ →* J := toPrincipalIdeal R L
abbrev exponent (I : J) (v : V) := FractionalIdeal.count L v (I:FI)
abbrev Cl := J ⧸ principal.range
abbrev cl : J →* Cl := QuotientGroup.mk' principal.range

theorem exponent_ext {I H : J} (h : ∀ v, exponent I v=exponent H v) : I=H := by
  apply Units.ext
  rw [←finprod_heightOneSpectrum_factorization' L I.ne_zero,←finprod_heightOneSpectrum_factorization' L H.ne_zero]
  exact finprod_congr (fun v => congrArg (fun z : ℤ => (v.asIdeal:FI)^z) (h v))

theorem exponent_div (I H : J) (v : V) : exponent (I/H) v=exponent I v-exponent H v := by
  unfold exponent
  rw [div_eq_mul_inv,Units.val_mul,count_mul L v I.ne_zero (H⁻¹).ne_zero,
    Units.val_inv_eq_inv_val,count_inv,sub_eq_add_neg]

theorem exponent_sq (I : J) (v : V) : exponent (I^2) v=2*exponent I v := by
  change count L v ((I:FI)^2)=_
  rw [count_pow]; rfl

theorem principal_valuation (x : Lˣ) (v : V) :
    v.valuation L (x:L)=WithZero.exp (-(exponent (principal x) v)) := by
  obtain ⟨n,d,eq⟩ := IsLocalization.exists_mk'_eq R⁰ (x:L)
  have dn : (d:R)≠0 := nonZeroDivisors.ne_zero d.2
  have nn : n≠0 := by
    intro hn; apply x.ne_zero; rw [←eq,IsFractionRing.mk'_eq_div,hn,map_zero,zero_div]
  have repr : ((principal x:J):FI)=spanSingleton R⁰ ((algebraMap R L) d.val)⁻¹ * ↑(Ideal.span {n}) := by
    rw [coe_toPrincipalIdeal,coeIdeal_span_singleton,spanSingleton_mul_spanSingleton,←eq,IsFractionRing.mk'_eq_div,
      div_eq_mul_inv,mul_comm]
  rw [show exponent (principal x) v=_ from count_well_defined L v (principal x).ne_zero repr,
    ←eq,HeightOneSpectrum.valuation_of_mk',v.intValuation_if_neg nn,v.intValuation_if_neg dn,←WithZero.exp_sub]
  congr 1; omega

def halfExps (I : J) : V →₀ ℤ :=
  let h := FractionalIdeal.finite_factors (I:FI)
  (Finsupp.mk h.toFinset (exponent I) (fun _ => h.mem_toFinset)).mapRange (· / 2) (by decide)

def half (I : J) : J := Units.mk0 ((halfExps I).prod fun v n => (v.asIdeal:FI)^n) (by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  exact fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

theorem exponent_half (I : J) (v : V) : exponent (half I) v=exponent I v/2 := by
  change count L v ((halfExps I).prod fun v n => (v.asIdeal:FI)^n)=_
  rw [count_finsuppProd]
  rfl

abbrev rawCandidates := candidates (fun i : Empty => i.elim)
def rep (q : rawCandidates) : Lˣ := q.2.choose

theorem rep_spec (q : rawCandidates) : (rep q : Classes L)=q.val ∧
    (∃ s : F, Algebra.norm F (rep q:L)=s^2) ∧
    ∀ v : Valuation L (WithZero (Multiplicative ℤ)), v (bad:L)=1 → ∃ t, v (rep q:L)=t^2 :=
  ⟨q.2.choose_spec.1,q.2.choose_spec.2.1,q.2.choose_spec.2.2.1⟩

theorem even_off (q : rawCandidates) (v : V) (out : (bad:R)∉v.asIdeal) :
    exponent (principal (rep q)) v % 2=0 := by
  have away : v.valuation L (bad:L)=1 := (v.valuation_eq_one_iff_notMem).mpr out
  obtain ⟨t,ht⟩ := (rep_spec q).2.2 (v.valuation L) away
  rw [principal_valuation] at ht
  have h := congrArg WithZero.log ht
  rw [WithZero.log_exp,WithZero.log_pow] at h
  change -exponent (principal (rep q)) v=2 • WithZero.log t at h
  rw [two_nsmul] at h
  omega

def parity (q : rawCandidates) (v : support) : Fin 2 :=
  let n := exponent (principal (rep q)) v.val
  ⟨(n%2).toNat,by omega⟩

theorem half_ratio {q t : rawCandidates} (h : parity q=parity t) :
    principal (rep q/rep t)=(half (principal (rep q))/half (principal (rep t)))^2 := by
  apply exponent_ext
  intro v
  have same : exponent (principal (rep q)) v%2=exponent (principal (rep t)) v%2 := by
    by_cases hmem : (bad:R)∈v.asIdeal
    · have eq := congrArg Fin.val (congrFun h ⟨v,hmem⟩)
      change (exponent (principal (rep q)) v%2).toNat=(exponent (principal (rep t)) v%2).toNat at eq
      omega
    · rw [even_off q v hmem,even_off t v hmem]
  rw [map_div,exponent_div,exponent_sq,exponent_div,exponent_half,exponent_half]
  omega

#print axioms exponent_ext
#print axioms exponent_div
#print axioms exponent_sq
#print axioms principal_valuation
#print axioms exponent_half
#print axioms rep_spec
#print axioms even_off
#print axioms half_ratio

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
