import Scale133GenusTwoGlobalDyadicResidues

/-! The simple coordinate of every affine dyadic point is a square. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Scale133Local

noncomputable section

def aa : O := 3*tint+9
def dd : O := 3*tint^2+18*tint-6*ki

theorem aa8 : r8 aa=6 := by simp only [aa,map_add,map_mul,map_ofNat,tint8]; decide
theorem dd8 : r8 dd=1 := by simp only [dd,map_add,map_sub,map_mul,map_pow,map_ofNat,tint8,ki8]; decide

theorem factor_at_root (x y : Q) (h : y^2=rhs (k Q) x) :
    y^2=(x-(tint:Q))*((x-(tint:Q))^2+(aa:Q)*(x-(tint:Q))+(dd:Q)) := by
  have t := congrArg (fun z : O => (z:Q)) tint_root
  change (tint:Q)^3+9*(tint:Q)^2-6*k Q*(tint:Q)+(k Q)^2=0 at t
  change y^2=(x-(tint:Q))*((x-(tint:Q))^2+(3*(tint:Q)+9)*(x-(tint:Q))+(3*(tint:Q)^2+18*(tint:Q)-6*k Q))
  unfold rhs at h
  linear_combination h+t

theorem integral_of_square {y : Q} (z : O) (h : y^2=(z:Q)) : ‖y‖≤1 := by
  have he := congrArg norm h
  rw [norm_pow] at he
  have b := z.2
  change ‖(z:Q)‖≤1 at b
  nlinarith [norm_nonneg y]

theorem square_of_factor {d y : Q} (q : O) (e : y^2=d*(q:Q)) (r : r8 q=1) :
    ∃ w : Q, d=w^2 := by
  obtain ⟨z,hz⟩ := residue_square q r
  have nz : z≠0 := by
    intro ez
    have zero : q=0 := Subtype.ext (by rw [hz,ez]; norm_num)
    rw [zero,map_zero] at r
    exact (by decide : (0:ZMod 8)≠1) r
  exact ⟨y/z,by rw [div_pow,e,hz,mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]⟩

theorem simple_square (x y : Q) (on : y^2=rhs (k Q) x) : ∃ z : Q, x-(tint:Q)=z^2 := by
  have eq := factor_at_root x y on
  by_cases hx : ‖x‖≤1
  · let X : O := ⟨x,hx⟩
    let Z : O := X^3+(3*X-ki)^2
    have ep : y^2=(Z:Q) := by change y^2=x^3+(3*x-k Q)^2; unfold rhs at on; linear_combination on
    let Y : O := ⟨y,integral_of_square _ ep⟩
    have e : Y^2=X^3+(3*X-ki)^2 := Subtype.ext ep
    let d := X-tint
    let q := d^2+aa*d+dd
    have rq : r8 q=(r8 X-7)^2+6*(r8 X-7)+1 := by
      simp only [q,d,map_add,map_sub,map_pow,map_mul,tint8,aa8,dd8]
    rcases integral_residues X Y e with h|h|h
    · exact residue_square d (by simp only [d,map_sub,h,tint8]; decide)
    · apply square_of_factor q eq; rw [rq,h]; decide
    · apply square_of_factor q eq; rw [rq,h]; decide
  · let d := x-(tint:Q)
    have hbig : 1<‖d‖ := by
      have xt : ‖(tint:Q)‖<‖x‖ := lt_of_le_of_lt tint.2 (lt_of_not_ge hx)
      rw [show d=x+ -(tint:Q) from sub_eq_add_neg ..,Padic.add_eq_max_of_ne (by rw [norm_neg]; exact xt.ne'),
        norm_neg,max_eq_left xt.le]
      exact lt_of_not_ge hx
    have nz : d≠0 := norm_pos_iff.mp (by linarith)
    have small : ‖d⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hbig
    let v : O := ⟨d⁻¹,small.le⟩
    let q := 1+aa*v+dd*v^2
    have e : (y/d^2)^2=(v:Q)*(q:Q) := by
      change y^2=d*(d^2+(aa:Q)*d+(dd:Q)) at eq
      change (y/d^2)^2=d⁻¹*(1+(aa:Q)*d⁻¹+(dd:Q)*(d⁻¹)^2)
      field_simp [nz]
      linear_combination eq
    let Y : O := ⟨y/d^2,integral_of_square (v*q) e⟩
    have red := congrArg r8 (show Y^2=v*q from Subtype.ext e)
    simp only [q,map_add,map_mul,map_pow,map_one,aa8,dd8] at red
    have vr : down2 (r8 v)=0 := (down2_spec v).trans ((small_iff v).mp small)
    have imp : ∀ a b : ZMod 8, down2 a=0 → b^2=a*(1+6*a+a^2) → 1+6*a+a^2=1 := by decide +kernel
    have qr : r8 q=1 := by
      simp only [q,map_add,map_mul,map_pow,map_one,aa8,dd8,one_mul] at red ⊢
      exact imp _ _ vr red
    obtain ⟨z,hz⟩ := square_of_factor q e qr
    refine ⟨z⁻¹,?_⟩
    change d⁻¹=z^2 at hz
    rw [inv_pow,←hz,inv_inv]

theorem delta_square (P : G) : ∃ z : Q, place (delta P)=z^2 := by
  cases P with
  | zero => exact ⟨1,by change place 1=1^2; simp⟩
  | some x y h =>
    let f := place.comp ι
    have hk : f (k F)=k Q := mapped_k
    have e : (f y)^2=rhs (k Q) (f x) := by
      simpa only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat,hk] using congrArg f (ordinate_eq h)
    change ∃ z : Q, place (ι x-θ)=z^2
    rw [map_sub,place_spec.1]
    exact simple_square _ _ e

def localImage : Set (Classes Q) := {q | ∃ x y : Q, y^2=rhs (k Q) x ∧
  ∃ u : Qˣ, (u:Q)=x-(tint:Q) ∧ (u:Classes Q)=q}

theorem image_eq : localImage={1} := by
  ext q
  constructor
  · rintro ⟨x,y,on,u,hu,rfl⟩
    apply (QuotientGroup.eq_one_iff u).mpr
    obtain ⟨z,hz⟩ := simple_square x y on
    have nz : z≠0 := by intro e; apply u.ne_zero; rw [hu,hz,e]; norm_num
    exact ⟨Units.mk0 z nz,Units.ext (hu.trans hz).symm⟩
  · rintro rfl
    have on : (k Q)^2=rhs (k Q) 0 := by unfold rhs; ring
    let u := Units.mk0 (0-(tint:Q)) (by
      have e : ‖(tint:Q)‖=1 := by rw [←place_spec.1]; exact theta_norm
      intro h; rw [zero_sub,neg_eq_zero] at h; simp [h] at e)
    obtain ⟨z,hz⟩ := simple_square 0 (k Q) on
    have nz : z≠0 := by intro h; apply u.ne_zero; change 0-(tint:Q)=0; rw [hz,h]; norm_num
    exact ⟨0,k Q,on,u,rfl,(QuotientGroup.eq_one_iff u).mpr ⟨Units.mk0 z nz,Units.ext hz.symm⟩⟩

#print axioms aa
#print axioms dd
#print axioms aa8
#print axioms dd8
#print axioms factor_at_root
#print axioms integral_of_square
#print axioms square_of_factor
#print axioms simple_square
#print axioms delta_square
#print axioms localImage
#print axioms image_eq

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
