import Scale133GenusTwoGlobal151Local
import Scale133GenusTwoGlobalCubic

/-! Degree-one embeddings at 151 and uniqueness of the local division root. -/

namespace OMA.SemiMagicCubes.Scale133Global.At151

open Polynomial Scale133Local

noncomputable section

theorem unit_valuation {x : Q} (h : ‖x‖=1) : x.valuation=0 := by
  have nz : x≠0 := by rintro rfl; simp at h
  have e := Padic.norm_eq_zpow_neg_valuation nz
  rw [h,show (1:ℝ)=151^(0:ℤ) by simp] at e
  have z := (zpow_right_inj₀ (by norm_num : (0:ℝ)<151) (by norm_num : (151:ℝ)≠1)).mp e
  omega

theorem disc_valuation : (-27*(k Q)^3*(k Q+4)).valuation=3 := by
  have k0 : k Q≠0 := by rw [k_value]; norm_num
  have u4 : ‖(4:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have un : ‖k Q+4‖=1 := (Padic.norm_eq_of_norm_sub_lt_right (z2:=(4:Q)) (by simp [u4,k_small])).trans u4
  have sn : k Q+4≠0 := fun h => by simp [h] at un
  have n27 : ‖(-27:Q)‖=1 := by rw [norm_neg]; exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  rw [Padic.valuation_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ k0)) sn,
    Padic.valuation_mul (by norm_num) (pow_ne_zero _ k0),Padic.valuation_pow,unit_valuation n27,
    unit_valuation un,k_valuation]
  decide

theorem division_root_unique {t x : Q} (ht : rhs (k Q) t=0) (hx : rhs (k Q) x=0) : x=t := by
  by_contra ne
  let c := k Q
  have e : (x-t)*(x^2+(t+9)*x+t*(t+9)-6*c)=0 := by
    dsimp only [c,rhs] at *
    linear_combination hx-ht
  have h := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  have q : (2*x+t+9)^2=81+24*c-18*t-3*t^2 := by linear_combination 4*h
  have d : (3*t^2+18*t-6*c)^2*(81+24*c-18*t-3*t^2)= -27*c^3*(c+4) := by
    change t^3+9*t^2-6*c*t+c^2=0 at ht
    linear_combination (-27*t^3-243*t^2+162*c*t+27*c^2+972*c+2916)*ht
  rw [←q,←mul_pow] at d
  have impossible := congrArg Padic.valuation d
  rw [Padic.valuation_pow,disc_valuation] at impossible
  omega

/-- All base residue roots and the sole simple root of the local division cubic. -/
theorem residue_roots : (∀ a : ZMod 151, a^3=152551 ↔ a=7 ∨ a=71 ∨ a=73) ∧
    (∀ a : ZMod 151, a^3+9*a^2=0 ↔ a=0 ∨ a= -9) := by decide +kernel

theorem cube_lift (a : ℕ) (ha : a=7 ∨ a=71 ∨ a=73) :
    ∃ t : Q, t^3=152551 ∧ ‖t-a‖<1 := by
  let f : O[X] := X^3-C 152551
  have ev : aeval (a:O) f=(a:O)^3-152551 := by simp [f]
  have deriv : aeval (a:O) f.derivative=3*(a:O)^2 := by simp [f]; norm_num
  have good : Nat.Coprime 151 (3*a^2) := by rcases ha with rfl|rfl|rfl <;> decide
  have div : (151:ℤ)∣(a:ℤ)^3-152551 := by rcases ha with rfl|rfl|rfl <;> decide
  have h : ‖aeval (a:O) f‖<1 := by
    rw [ev]; change ‖(a:Q)^3-152551‖<1
    exact_mod_cast Padic.norm_intCast_lt_one_iff.mpr div
  have du : ‖aeval (a:O) f.derivative‖=1 := by
    rw [deriv]; exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr good
  obtain ⟨t,rt,near,_⟩ := hensel_simple f a h du
  have eq : t^3=(152551:O) := sub_eq_zero.mp (by simpa [f] using rt)
  exact ⟨t,congrArg (fun u : O => (u:Q)) eq,near⟩

theorem maps_k (f : F →+* Q) : f (k F)=k Q := by simp only [k,map_div₀,map_natCast]

theorem embeddings (a : ℕ) (ha : a=7 ∨ a=71 ∨ a=73) :
    ∃ j : L →+* Q, ‖j (ι (AdjoinRoot.root defining))-a‖<1 ∧ ‖j θ+9‖<1 := by
  obtain ⟨s,hs,ns⟩ := cube_lift a ha
  obtain ⟨t,ht,nt⟩ := simple_root
  let f : F →+* Q := AdjoinRoot.lift (algebraMap ℚ Q) s (by
    change aeval s (X^3-C (152551:ℚ))=0
    rw [map_sub,map_pow,aeval_X,aeval_C,hs,map_ofNat,sub_self])
  let j : L →+* Q := AdjoinRoot.lift f t (by
    simpa only [divisionPoly,eval₂_add,eval₂_sub,eval₂_pow,eval₂_C,eval₂_X,eval₂_mul,
      map_mul,map_pow,map_ofNat,eval₂_ofNat,maps_k,rhs] using ht)
  refine ⟨j,?_,?_⟩
  · simpa only [j,ι,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of,f,AdjoinRoot.lift_root] using ns
  · simpa only [j,θ,AdjoinRoot.lift_root] using nt

theorem mapped_root (j : L →+* Q) : rhs (k Q) (j θ)=0 := by
  have c := maps_k (j.comp ι)
  change j (ι (k F))=k Q at c
  simpa only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,c] using congrArg j theta_equation

theorem all_near (j : L →+* Q) : ‖j θ+9‖<1 := by
  obtain ⟨t,ht,h⟩ := simple_root
  rwa [division_root_unique ht (mapped_root j)]

#print axioms unit_valuation
#print axioms disc_valuation
#print axioms division_root_unique
#print axioms residue_roots
#print axioms cube_lift
#print axioms maps_k
#print axioms embeddings
#print axioms mapped_root
#print axioms all_near

end
end OMA.SemiMagicCubes.Scale133Global.At151
