import Scale133GenusTwoGlobal151Descent

/-! A dyadic simple branch and its necessary Kummer valuation test. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Polynomial Scale133Local

noncomputable section

abbrev Q := ℚ_[2]
abbrev O := ℤ_[2]

theorem k_eq : k Q=2^2*64477/1147 := by norm_num [k,N,D]
theorem shift_eq : k Q+4=2^5*8203/1147 := by norm_num [k,N,D]

theorem k_norm : ‖k Q‖=(2:ℝ)⁻¹^2 := by
  rw [k_eq,norm_div,norm_mul,norm_pow,show ‖(2:Q)‖=(2:ℝ)⁻¹ from Padic.norm_p,
    show ‖(64477:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    show ‖(1147:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),mul_one,div_one]

theorem shift_norm : ‖k Q+4‖=(2:ℝ)⁻¹^5 := by
  rw [shift_eq,norm_div,norm_mul,norm_pow,show ‖(2:Q)‖=(2:ℝ)⁻¹ from Padic.norm_p,
    show ‖(8203:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),
    show ‖(1147:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),mul_one,div_one]

theorem small_iff (z : O) : ‖z‖<1 ↔ PadicInt.toZMod z=0 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]

theorem unit_of_residue (z : O) (h : PadicInt.toZMod z≠0) : ‖z‖=1 :=
  le_antisymm z.2 (le_of_not_gt (fun e => h ((small_iff z).mp e)))

def ki : O := ⟨k Q,by rw [k_norm]; norm_num⟩

theorem ki_residue : PadicInt.toZMod ki=0 := (small_iff _).mp (by change ‖k Q‖<1; rw [k_norm]; norm_num)

theorem lift_one (f : O[X]) (h : PadicInt.toZMod (aeval (1:O) f)=0)
    (hu : PadicInt.toZMod (aeval (1:O) f.derivative)≠0) :
    ∃ t : O, aeval t f=0 ∧ PadicInt.toZMod t=1 := by
  have sm := (small_iff _).mpr h
  have un := unit_of_residue _ hu
  have cond : ‖aeval (1:O) f‖<‖aeval (1:O) f.derivative‖^2 := by rw [un,one_pow]; exact sm
  obtain ⟨t,rt,near,_,_⟩ := hensels_lemma cond
  rw [un] at near
  have e := (small_iff _).mp near
  rw [map_sub,map_one,sub_eq_zero] at e
  exact ⟨t,rt,e⟩

theorem place_exists : ∃ (j : L →+* Q) (t : O), j θ=(t:Q) ∧ PadicInt.toZMod t=1 := by
  let f : O[X] := X^3-C 152551
  have fe : aeval (1:O) f=1-152551 := by simp [f]
  have fd : aeval (1:O) f.derivative=3 := by simp [f]; norm_num
  obtain ⟨s,hs,_⟩ := lift_one f (by rw [fe,map_sub,map_one,map_ofNat]; decide)
    (by rw [fd,map_ofNat]; decide)
  have sc : s^3=(152551:O) := sub_eq_zero.mp (by simpa [f] using hs)
  let g : O[X] := X^3+C 9*X^2-C (6*ki)*X+C (ki^2)
  have ge : aeval (1:O) g=1+9-6*ki+ki^2 := by simp [g]
  have gd : aeval (1:O) g.derivative=3+18-6*ki := by
    simp only [g,derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_C]
    simp
    ring
  obtain ⟨t,ht,rt⟩ := lift_one g (by rw [ge]; simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,ki_residue]; decide)
    (by rw [gd]; simp only [map_add,map_sub,map_mul,map_ofNat,ki_residue]; decide)
  have tc : (t:Q)^3+9*(t:Q)^2-6*k Q*(t:Q)+(k Q)^2=0 := by
    have := congrArg (fun z : O => (z:Q)) (show t^3+9*t^2-6*ki*t+ki^2=0 from by simpa [g] using ht)
    exact this
  let h : F →+* Q := AdjoinRoot.lift (algebraMap ℚ Q) (s:Q) (by
    change aeval (s:Q) (X^3-C (152551:ℚ))=0
    rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat,sub_eq_zero]
    exact congrArg (fun z : O => (z:Q)) sc)
  have hk : h (k F)=k Q := by simp only [k,map_div₀,map_natCast]
  let j : L →+* Q := AdjoinRoot.lift h t (by
    simpa only [divisionPoly,eval₂_add,eval₂_sub,eval₂_pow,eval₂_C,eval₂_X,eval₂_mul,
      eval₂_ofNat,map_mul,map_pow,map_ofNat,hk] using tc)
  exact ⟨j,t,AdjoinRoot.lift_root _,rt⟩

def place := place_exists.choose

def tint : O := place_exists.choose_spec.choose

theorem place_spec : place θ=(tint:Q) ∧ PadicInt.toZMod tint=1 := place_exists.choose_spec.choose_spec

theorem mapped_k : place κ=k Q := by simp only [κ,k,map_div₀,map_natCast]

theorem theta_norm : ‖place θ‖=1 := by
  rw [place_spec.1]; exact unit_of_residue _ (place_spec.2 ▸ one_ne_zero)

theorem derivative_norm : ‖place deriv‖=1 := by
  let d : O := 3*tint^2+18*tint-6*ki
  have rd : PadicInt.toZMod d≠0 := by
    dsimp only [d]; simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,place_spec.2,ki_residue]; decide
  have eq : place deriv=(d:Q) := by
    simp only [deriv,map_add,map_sub,map_mul,map_pow,map_ofNat,mapped_k,place_spec.1]; rfl
  rw [eq]; exact unit_of_residue d rd

/-- At a simple integral branch, every Kummer value has square valuation. -/
theorem branch_square {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    (ht : v θ≤1) (hd : v deriv=1) (P : G) : ∃ t : Γ, v (delta P)=t^2 := by
  cases P with
  | zero => exact ⟨1,by simp [delta]⟩
  | some x y h =>
    let d := ι x-θ
    let a := 3*θ+9
    let q := d^2+a*d+deriv
    have eq : (ι y)^2=d*q := by
      have on := congrArg ι (ordinate_eq h)
      simp only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat] at on
      dsimp only [d,a,q,deriv]
      linear_combination on+theta_equation
    have val := congrArg v eq
    simp only [map_pow,map_mul] at val
    let t : v.valuationSubring := ⟨θ,ht⟩
    have ha : v a≤1 := (3*t+9).2
    change ∃ t : Γ, v d=t^2
    rcases lt_trichotomy (v d) 1 with small|one|big
    · have ad : v (a*d)<1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ha zero_le small
      have d2 : v (d^2)<1 := by rw [map_pow,pow_two]; exact mul_lt_one_of_nonneg_of_lt_one_right small.le zero_le small
      have top : v q=1 := (v.map_add_eq_of_lt_right <| (v.map_add_lt d2 ad).trans_eq hd.symm).trans hd
      exact ⟨v (ι y),by simpa only [top,mul_one] using val.symm⟩
    · exact ⟨1,by rw [one,one_pow]⟩
    · have grow : v d < v d^2 := lt_self_pow₀ big (by decide)
      have ad : v (a*d)<v d^2 := by rw [map_mul]; exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (by simpa using grow)
      have dq : v (d^2+a*d)=v d^2 := by rw [v.map_add_eq_of_lt_left (by simpa only [map_pow] using ad),map_pow]
      have top : v q=v d^2 := (v.map_add_eq_of_lt_left (by rw [hd,dq]; exact big.trans grow)).trans dq
      refine ⟨v (ι y)/v d,?_⟩
      rw [div_pow,eq_div_iff (pow_ne_zero _ (zero_lt_one.trans big).ne')]
      simpa only [top] using val.symm

theorem even_delta (P : G) : Even (place (delta P)).valuation := by
  classical
  let w := (Padic.mulValuation (p:=2)).comap place
  have val_one (x : L) (n : ‖place x‖=1) : w x=1 := by
    have nz : place x≠0 := by intro e; simp [e] at n
    have h := Padic.norm_eq_zpow_neg_valuation nz
    rw [n,show (1:ℝ)=2^(0:ℤ) by norm_num] at h
    have e := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp h
    have vz : (place x).valuation=0 := by omega
    change Padic.mulValuation (place x)=1
    simp [Padic.mulValuation,nz,vz]
  obtain ⟨a,ha⟩ := branch_square w (val_one θ theta_norm).le (val_one deriv derivative_norm) P
  have nz : place (delta P)≠0 := (map_ne_zero place).mpr (delta_ne P)
  have e := congrArg WithZero.log ha
  change WithZero.log (Padic.mulValuation (place (delta P)))=WithZero.log (a^2) at e
  change WithZero.log (if place (delta P)=0 then 0 else WithZero.exp (-(place (delta P)).valuation))=_ at e
  rw [if_neg nz,WithZero.log_exp,WithZero.log_pow,two_nsmul] at e
  exact ⟨-WithZero.log a,by omega⟩

#print axioms k_eq
#print axioms shift_eq
#print axioms k_norm
#print axioms shift_norm
#print axioms small_iff
#print axioms unit_of_residue
#print axioms ki
#print axioms ki_residue
#print axioms lift_one
#print axioms place_exists
#print axioms place
#print axioms tint
#print axioms place_spec
#print axioms mapped_k
#print axioms theta_norm
#print axioms derivative_norm
#print axioms branch_square
#print axioms even_delta

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
