import Scale133GenusTwoGlobalNormForm
import Scale133GenusTwoGlobal151Three
import Scale133GenusTwoGlobalUnitNorm

/-! All eight ordinary norm-square unit classes pass each test at 151.
For any norm-square class the simple component is a square exactly when
its valuation is even. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitImage

open Scale133Local At151 UnitBound

noncomputable section

abbrev disc : Q := -27*(k Q)^3*(k Q+4)

theorem disc_ne : disc≠0 := by
  intro e
  have h : disc.valuation=3 := disc_valuation
  rw [e,Padic.valuation_zero] at h
  contradiction

theorem quadratic_identity (j : L →+* Q) (a b c : Q) :
    ∃ r s : Q, quadFactor (k Q) (j θ) a b c=r^2-disc*s^2 := by
  let t := j θ
  let d := 3*t^2+18*t-6*k Q
  have h : d^2*(sigma t^2-4*piCoeff (k Q) t)=disc := by
    have e := congrArg j derivative_identity
    have ck := maps_k (j.comp ι)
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
  have nk : f (k F)=k Q := maps_k f
  have eq := congrArg f ((he ▸ hz : Algebra.norm F (elem a b c)=z^2))
  rw [norm_elem] at eq
  simp only [normForm,map_add,map_sub,map_pow,map_mul,map_ofNat,nk] at eq
  change normForm (k Q) (f a) (f b) (f c)=(f z)^2 at eq
  rw [norm_factor _ _ _ _ _ (mapped_root j),←x] at eq
  obtain ⟨m,n,hh⟩ := quadratic_identity j (f a) (f b) (f c)
  rw [hh] at eq
  let g := m^2-disc*n^2
  have zn : z≠0 := by intro h; have hn := (Units.map (Algebra.norm F) u).ne_zero; apply hn; change Algebra.norm F (u:L)=0; rw [hz,h]; norm_num
  have gn : g≠0 := by
    intro h; exact (pow_ne_zero 2 ((map_ne_zero f).mpr zn)) (eq.symm.trans (by change j (u:L)*g=0; rw [h,mul_zero]))
  refine ⟨f z*m/g,f z*n/g,?_⟩
  field_simp [gn]
  linear_combination g*eq

theorem valuation_of_norm_eq {x y : Q} (hx : x≠0) (hy : y≠0) (h : ‖x‖=‖y‖) : x.valuation=y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy] at h
  have e := (zpow_right_inj₀ (by norm_num : (0:ℝ)<151) (by norm_num : (151:ℝ)≠1)).mp h
  omega

theorem even_norm_square {x a b : Q} (rep : x=a^2-disc*b^2) (xn : x≠0) (even : Even x.valuation) :
    ∃ z : Q, x=z^2 := by
  by_cases bz : b=0
  · exact ⟨a,by simpa only [bz,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using rep⟩
  let y := -(disc*b^2)
  have yn : y≠0 := neg_ne_zero.mpr (mul_ne_zero disc_ne (pow_ne_zero _ bz))
  have vy : y.valuation=3+2*b.valuation := by
    rw [valuation_of_norm_eq yn (mul_ne_zero disc_ne (pow_ne_zero _ bz)) (norm_neg _),Padic.valuation_mul disc_ne (pow_ne_zero _ bz),Padic.valuation_pow,disc_valuation]
    ring
  have an : a≠0 := by
    intro e
    have xy : x=y := by simpa [e,y] using rep
    obtain ⟨z,h⟩ := even
    rw [xy,vy] at h
    omega
  have va := Padic.valuation_pow a 2
  have diff : ‖a^2‖≠‖y‖ := by
    intro e
    have h := valuation_of_norm_eq (pow_ne_zero _ an) yn e
    omega
  have sum : x=a^2+y := by simpa only [y,sub_eq_add_neg] using rep
  have lt : ‖y‖<‖a^2‖ := by
    by_contra! h
    have eq : ‖x‖=‖y‖ := by rw [sum,Padic.add_eq_max_of_ne diff,max_eq_right h]
    have v := valuation_of_norm_eq xn yn eq
    obtain ⟨z,hz⟩ := even
    omega
  have near : ‖x/a^2-1‖<1 := by
    rw [show x/a^2-1=y/a^2 by rw [sum,add_div,div_self (pow_ne_zero _ an)]; ring,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (pow_ne_zero _ an))).mpr lt
  obtain ⟨z,hz⟩ := square_near near
  exact ⟨z*a,by rw [mul_pow,←hz,div_mul_cancel₀ _ (pow_ne_zero _ an)]⟩

theorem test_iff_even (j : L →+* Q) (u : Lˣ) (hu : ∃ s : F, Algebra.norm F (u:L)=s^2) :
    restriction j (u : Classes L)=1 ↔ Even (j (u:L)).valuation := by
  rw [restriction_one_iff]
  constructor
  · rintro ⟨z,h⟩; rw [h,Padic.valuation_pow]; exact ⟨z.valuation,by ring⟩
  · intro h; obtain ⟨a,b,eq⟩ := simple_norm_form j u hu
    exact even_norm_square eq ((map_ne_zero j).mpr u.ne_zero) h

theorem ordinary_all_pass (q : ordinary) : passes q.val := by
  obtain ⟨u,eu,hs⟩ := q.2
  intro j
  rw [←eu]
  apply (test_iff_even j (fieldUnit L u) hs).mpr
  have val := ordinary_valuation ((Padic.mulValuation (p:=151)).comap j) u
  change Padic.mulValuation (j (fieldUnit L u:L))=1 at val
  have n := Padic.norm_eq_zpow_log_mulValuation ((map_ne_zero j).mpr (fieldUnit L u).ne_zero)
  rw [val,WithZero.log_one,zpow_zero] at n
  exact ⟨0,unit_valuation n⟩

theorem ordinary_three (q : ordinary) (i : Fin 3) : restriction (place i) q.val=1 :=
  ordinary_all_pass q (place i)

theorem ordinary_survivors_card : Nat.card {q : ordinary // passes q.val}=8 := by
  let e : {q : ordinary // passes q.val} ≃ ordinary :=
    ⟨Subtype.val,fun q => ⟨q,ordinary_all_pass q⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans ordinary_card

#print axioms disc_ne
#print axioms quadratic_identity
#print axioms simple_norm_form
#print axioms valuation_of_norm_eq
#print axioms even_norm_square
#print axioms test_iff_even
#print axioms ordinary_all_pass
#print axioms ordinary_three
#print axioms ordinary_survivors_card

end
end OMA.SemiMagicCubes.Scale133Global.UnitImage
