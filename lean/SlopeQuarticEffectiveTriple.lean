import SlopeQuarticEffectivePair

/-! A function supported on one of the four relative sign choices at infinity. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

def tailCoeff {R : Type*} [CommRing R] (B C E F : R) := -(B-E)^2-12*(C+F)
def approx {R : Type*} [CommRing R] (B C E F K L : R) :=
  72*K^2-12*(B+E)*K*L+tailCoeff B C E F*L^2
def remainder {R : Type*} [CommRing R] (B C E F K L : R) :=
  (-24*(B+E)*tailCoeff B C E F-576*(B*F+E*C))*K+
    ((tailCoeff B C E F)^2-576*C*F)*L

theorem pair_remainder {R : Type*} [CommRing R] {u v B C E F K L : R}
    (hu : u^2=form B C K L) (hv : v^2=form E F K L) :
    (approx B C E F K L-24*u*v)*(approx B C E F K L+24*u*v)=
      L^3*remainder B C E F K L := by
  calc _ = (approx B C E F K L)^2-576*u^2*v^2 := by ring
       _ = _ := by rw [hu,hv]; unfold form approx remainder tailCoeff; ring

theorem paired_vanishing {t u v B C E F K L : ℤ} (tl : t∣L)
    (hu : u^2=form B C K L) (hv : v^2=form E F K L)
    (unit : IsCoprime t (approx B C E F K L-24*u*v)) :
    t^3∣approx B C E F K L+24*u*v := by
  apply unit.pow_left.dvd_of_dvd_mul_left
  rw [pair_remainder hu hv]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd tl 3) _

/-- Two of the three signs disagree whenever a different point at infinity is approached. -/
theorem triangle_disagreement (a b : Bool) (different : (a,b)≠(false,false)) :
    ((!a).toNat + (!b).toNat + (!(a != b)).toNat)=1 := by
  revert different
  cases a <;> cases b <;> decide

theorem two_zero_factors {t x y z : ℤ} (hx : t^3∣x) (hy : t^3∣y) : t^6∣x*y*z := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u*v*z,by ring⟩

theorem exceptional_two_three :
    (∀ a b : ZMod 8, b^2 = -3*a^2 → 4*a=0) ∧
    (∀ a b : ZMod 9, b^2 = -3*a^2 → 3*a=0) := by decide +kernel

/-- |F| and the coefficient bound for the product of its four conjugates. -/
theorem norm_budget {a b T : ℝ} (t : 2≤T) (b0 : 0≤b) (bound : |a|≤b*150^3*T^6) :
    (|a|+b*(150*T^2)^3)^4≤(2*b*150^3*T^6)^4 := by
  apply pow_le_pow_left₀ (by positivity)
  have e : b*(150*T^2)^3=b*150^3*T^6 := by ring
  linarith

theorem all_slopes_exponent {B C T L kDen : ℝ} (bp : 1≤B) (cp : 0<C) (tp : 0≤T)
    (c : C≤B^9) (t : T≤12*C^2*B^4) (kl : kDen≤C*L)
    (l : L≤(2*12^6*150^3)^4*T^24) :
    kDen ≤ (2*12^6*150^3)^4*12^24*B^537 := by
  calc kDen ≤ C*((2*12^6*150^3)^4*T^24) := kl.trans (mul_le_mul_of_nonneg_left l cp.le)
       _ ≤ C*((2*12^6*150^3)^4*(12*C^2*B^4)^24) := by gcongr
       _ = (2*12^6*150^3)^4*12^24*C^49*B^96 := by ring
       _ ≤ (2*12^6*150^3)^4*12^24*(B^9)^49*B^96 := by gcongr
       _ = _ := by ring

#print axioms pair_remainder
#print axioms paired_vanishing
#print axioms triangle_disagreement
#print axioms two_zero_factors
#print axioms exceptional_two_three
#print axioms norm_budget
#print axioms all_slopes_exponent
end OMA.SemiMagicCubes.SlopeQuarticEffective

