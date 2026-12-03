import Scale133GenusTwoGlobalOrdinaryCubic
import Scale133GenusTwoGlobalOrdinaryCubicData

/-! The reconstructed element is a unit of the integral cubic order. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open CubicUnitData UnitBound NumberField
noncomputable section

def value (v : Triple) : K := (v.x:K)+(v.y:K)*beta+(v.z:K)*gamma

theorem integral_value (v : Triple) : IsIntegral ℤ (value v) :=
  ((isIntegral_intCast v.x).add ((isIntegral_intCast v.y).mul integral_beta)).add
    ((isIntegral_intCast v.z).mul integral_gamma)

theorem value_mul (a b : Triple) : value (mul a b)=value a*value b := by
  dsimp only [value,mul]
  push_cast
  linear_combination -(a.y:K)*(b.y:K)*table.1-
    ((a.y:K)*(b.z:K)+(a.z:K)*(b.y:K))*table.2.1-(a.z:K)*(b.z:K)*table.2.2

theorem value_adj (v : Triple) : value v*value (adj v)=(CubicUnitData.norm v:K) := by
  rw [←value_mul]
  have ey : (mul v (adj v)).y=0 := by dsimp only [mul,adj]; ring
  have ez : (mul v (adj v)).z=0 := by dsimp only [mul,adj]; ring
  simp only [value,ey,ez,Int.cast_zero,zero_mul,add_zero,CubicUnitData.norm]

def unit : U K :=
  let v : 𝓞 K := ⟨value u,integral_value u⟩
  let w : 𝓞 K := ⟨value (adj u),integral_value _⟩
  let inv : v*w=1 := Subtype.ext (by
    change value u*value (adj u)=1
    rw [value_adj,norm_one,Int.cast_one])
  ⟨v,w,inv,(mul_comm w v).trans inv⟩

def intoL : U K →* U L := Units.map (NumberField.RingOfIntegers.mapRingHom inc).toMonoidHom

theorem lift_integral {p : ℕ} [Fact (Nat.Prime p)] (j : K →+* ℚ_[p]) (v : K)
    (hv : IsIntegral ℤ v) : ∃ V : ℤ_[p], (V:ℚ_[p])=j v := by
  have hi : IsIntegral ℤ_[p] (j v) := (map_isIntegral_int j hv).tower_top
  exact (isIntegrallyClosed_iff ℚ_[p]).mp (inferInstance : IsIntegrallyClosed ℤ_[p]) hi

theorem beta_identity : beta*tK=(m:K)*(2*tK-k K) := by
  have tn : tK≠0 := by intro h; have e := tK_eq; rw [h] at e; norm_num [k,N,D] at e
  unfold beta s
  field_simp [tn]
  ring

theorem gamma_identity : (beta-m)*gamma=(75270728:K) := by linear_combination table.2.1

theorem dyadic_coords : ∃ b g : Dyadic.O,
    (b:Dyadic.Q)=Dyadic.place (inc beta) ∧ (g:Dyadic.Q)=Dyadic.place (inc gamma) ∧
    Dyadic.r8 b=2 ∧ Dyadic.r8 g=0 := by
  let j := Dyadic.place.comp inc
  obtain ⟨b,hb⟩ := lift_integral j beta integral_beta
  obtain ⟨g,hg⟩ := lift_integral j gamma integral_gamma
  have ht : j tK=(Dyadic.tint:Dyadic.Q) := by change Dyadic.place (inc tK)=_; rw [inc_root,Dyadic.place_spec.1]
  have hk : j (k K)=k Dyadic.Q := by simp only [k,map_div₀,map_natCast]
  have be : b*Dyadic.tint=1147*(2*Dyadic.tint-Dyadic.ki) := by
    apply Subtype.ext
    have e := congrArg j beta_identity
    simp only [map_mul,map_sub,map_ofNat,map_natCast,ht,hk,←hb,m] at e
    exact e
  have ge : (b-1147)*g=(75270728:Dyadic.O) := by
    apply Subtype.ext
    have e := congrArg j gamma_identity
    simp only [map_mul,map_sub,map_ofNat,map_natCast,←hb,←hg,m] at e
    exact e
  have br := congrArg Dyadic.r8 be
  have gr := congrArg Dyadic.r8 ge
  simp only [map_sub,map_mul,map_ofNat,Dyadic.tint8,Dyadic.ki8] at br gr
  exact ⟨b,g,hb,hg,(by decide +kernel : ∀ b : ZMod 8, b*7=1147*(2*7-4) → b=2) _ br,
    (by decide +kernel : ∀ b g : ZMod 8, b*7=1147*(2*7-4) → (b-1147)*g=75270728 → g=0) _ _ br gr⟩

def intEval {R : Type*} [Ring R] (b g : R) (v : Triple) := (v.x:R)+(v.y:R)*b+(v.z:R)*g

theorem dyadic_one : ∃ v : Dyadic.O, (v:Dyadic.Q)=Dyadic.place (inc (unit.val:K)) ∧ Dyadic.r8 v=1 := by
  obtain ⟨b,g,hb,hg,rb,rg⟩ := dyadic_coords
  refine ⟨intEval b g u,?_,?_⟩
  · change (u.x:Dyadic.Q)+(u.y:Dyadic.Q)*(b:Dyadic.Q)+(u.z:Dyadic.Q)*(g:Dyadic.Q)=Dyadic.place (inc (value u))
    simp only [value,map_add,map_mul,map_intCast,hb,hg]
  · simp only [intEval,map_add,map_mul,map_intCast,rb,rg,mul_zero,add_zero]
    have h : ((u.x+2*u.y:ℤ):ZMod 8)=1 := by
      exact (ZMod.intCast_mod (u.x+2*u.y) 8).symm.trans (congrArg (fun z : ℤ => (z : ZMod 8)) residue_two)
    push_cast at h
    simpa only [mul_comm] using h

#print axioms value
#print axioms integral_value
#print axioms value_mul
#print axioms value_adj
#print axioms unit
#print axioms intoL
#print axioms lift_integral
#print axioms beta_identity
#print axioms gamma_identity
#print axioms dyadic_coords
#print axioms intEval
#print axioms dyadic_one

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
