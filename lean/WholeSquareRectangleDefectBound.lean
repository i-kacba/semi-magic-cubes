import Mathlib

/-! Height of a positive primitive rational root of the difference of two
weighted products with distinct unordered pairs of offsets. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectBound

private theorem pair_of_coefficients {u v w x : ℤ} (s : u+v=w+x) (p : u*v=w*x) :
    (u=w ∧ v=x) ∨ (u=x ∧ v=w) := by
  have zero : (u-w)*(u-x)=0 := by linear_combination u*s-p
  rcases mul_eq_zero.mp zero with h|h
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem positive_divisor_bound {d n T : ℤ} (h : d ∣ n) (n0 : n ≠ 0)
    (lower : -T ≤ n) (upper : n ≤ T) : d ≤ T := by
  rcases lt_or_gt_of_ne n0 with hn|hn
  · exact (Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr h)).trans (by omega)
  · exact (Int.le_of_dvd hn h).trans upper

private theorem unequal_weights {P G M U V u v w x : ℤ}
    (gp : 0 < G) (mp : 0 < M) (pm : G*M < P) (vp : 0 < V) (vu : V < U)
    (cop : IsCoprime P G)
    (hu : 0 ≤ u ∧ u ≤ M) (hv : 0 ≤ v ∧ v ≤ M)
    (hw : 0 ≤ w ∧ w ≤ M) (hx : 0 ≤ x ∧ x ≤ M)
    (eq : U*(P-G*w)*(P-G*x)=V*(P-G*u)*(P-G*v)) :
    G ≤ U-V ∧ P < 2*U*M := by
  have div : G ∣ (U-V)*P^2 := by
    refine ⟨(U*(w+x)-V*(u+v))*P-G*(U*w*x-V*u*v),?_⟩
    linear_combination eq
  have gd : G ∣ U-V := (cop.symm.pow_right : IsCoprime G (P^2)).dvd_of_dvd_mul_right div
  have bound := Int.le_of_dvd (sub_pos.mpr vu) gd
  have pp : 0 < P := (mul_pos gp mp).trans pm
  have up : 0 < U := vp.trans vu
  have cmp (i : ℤ) (iM : i ≤ M) : P-G*M ≤ P-G*i :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left iM gp.le) P
  have upper (i : ℤ) (i0 : 0 ≤ i) : P-G*i ≤ P := sub_le_self _ (mul_nonneg gp.le i0)
  have q : U*((P-G*M)*(P-G*M)) ≤ V*(P*P) := calc
    _ ≤ U*((P-G*w)*(P-G*x)) := by
      apply mul_le_mul_of_nonneg_left _ up.le
      exact mul_le_mul (cmp _ hw.2) (cmp _ hx.2) (sub_nonneg.mpr pm.le)
        ((sub_pos.mpr pm).le.trans (cmp _ hw.2))
    _ = V*((P-G*u)*(P-G*v)) := by simpa only [mul_assoc] using eq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ vp.le
      exact mul_le_mul (upper _ hu.1) (upper _ hv.1)
        ((sub_pos.mpr pm).le.trans (cmp _ hv.2)) pp.le
  have strict : (U-V)*P^2 < 2*U*G*M*P := by
    nlinarith only [q,mul_pos up (sq_pos_of_pos (mul_pos gp mp))]
  have zp : (G*P)*P < (G*(2*U*M))*P := by
    nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg P),strict]
  have z := lt_of_mul_lt_mul_right zp pp.le
  exact ⟨bound,lt_of_mul_lt_mul_left z gp.le⟩

/-- In the equal-weight case the quadratic reduces to a nonzero linear
equation. Both the primitive numerator and denominator divide explicit
nonzero differences of endpoint coefficients. -/
theorem equal_weights {P G M u v w x : ℤ} (gp : 0 < G) (pp : 0 < P) (cop : IsCoprime P G)
    (hu : 0 ≤ u ∧ u ≤ M) (hv : 0 ≤ v ∧ v ≤ M)
    (hw : 0 ≤ w ∧ w ≤ M) (hx : 0 ≤ x ∧ x ≤ M)
    (different : ¬ ((u=w ∧ v=x) ∨ (u=x ∧ v=w)))
    (eq : (P-G*w)*(P-G*x)=(P-G*u)*(P-G*v)) :
    G ∣ w+x-(u+v) ∧ P ∣ w*x-u*v ∧ G ≤ 2*M ∧ P ≤ M^2 := by
  have geom : (w+x-(u+v))*P=G*(w*x-u*v) := by
    apply mul_left_cancel₀ gp.ne'
    linear_combination -eq
  have nz : w+x-(u+v) ≠ 0 := by
    intro same
    rw [same,zero_mul,zero_eq_mul] at geom
    exact different (pair_of_coefficients (by omega) (by rcases geom with h|h <;> omega))
  have prod : w*x-u*v ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at geom
    exact (mul_ne_zero nz pp.ne') geom
  have gd := cop.symm.dvd_of_dvd_mul_right (show G ∣ (w+x-(u+v))*P from ⟨_,geom⟩)
  have pd := cop.dvd_of_dvd_mul_left (show P ∣ G*(w*x-u*v) by rw [←geom]; exact dvd_mul_left _ _)
  have wx : w*x ≤ M^2 := by rw [pow_two]; gcongr <;> omega
  have uv : u*v ≤ M^2 := by rw [pow_two]; gcongr <;> omega
  have wx0 := mul_nonneg hw.1 hx.1
  have uv0 := mul_nonneg hu.1 hv.1
  exact ⟨gd,pd,positive_divisor_bound gd nz (by omega) (by omega),
    positive_divisor_bound pd prod (by omega) (by omega)⟩

theorem height {P G M a b r s u v w x : ℤ}
    (gp : 0 < G) (m2 : 2 ≤ M) (pm : G*M < P) (cop : IsCoprime P G)
    (ap : 0 < a) (bp : 0 < b) (hr : 1 ≤ r ∧ r ≤ M^2) (hs : 1 ≤ s ∧ s ≤ M^2)
    (hu : 0 ≤ u ∧ u ≤ M) (hv : 0 ≤ v ∧ v ≤ M)
    (hw : 0 ≤ w ∧ w ≤ M) (hx : 0 ≤ x ∧ x ≤ M)
    (different : ¬ ((u=w ∧ v=x) ∨ (u=x ∧ v=w)))
    (eq : b*r*(P-G*w)*(P-G*x)=a*s*(P-G*u)*(P-G*v)) :
    G ≤ max a b*M^2 ∧ P ≤ 2*max a b*M^3 := by
  let D := max a b
  have mp : 0 < M := by omega
  have rp : 0 < r := hr.1
  have sp : 0 < s := hs.1
  have pp := (mul_pos gp mp).trans pm
  have br : b*r ≤ D*M^2 := mul_le_mul (le_max_right _ _) hr.2 rp.le (ap.le.trans (le_max_left _ _))
  have as' : a*s ≤ D*M^2 := mul_le_mul (le_max_left _ _) hs.2 sp.le (bp.le.trans (le_max_right _ _))
  have finish {U V : ℤ} (vp : 0 < V) (bound : U ≤ D*M^2) (h : G ≤ U-V ∧ P < 2*U*M) :
      G ≤ D*M^2 ∧ P ≤ 2*D*M^3 := by
    refine ⟨by omega,h.2.le.trans ?_⟩
    calc
      _ ≤ 2*(D*M^2)*M := by gcongr
      _ = _ := by ring
  rcases lt_trichotomy (b*r) (a*s) with lt|same|gt
  · exact finish (mul_pos bp rp) as' (unequal_weights gp mp pm (mul_pos bp rp) lt cop hw hx hu hv eq.symm)
  · rw [same] at eq
    have e : (P-G*w)*(P-G*x)=(P-G*u)*(P-G*v) :=
      mul_left_cancel₀ (mul_pos ap sp).ne' (by simpa only [mul_assoc] using eq)
    obtain ⟨_,_,g,p⟩ := equal_weights gp pp cop hu hv hw hx different e
    have d1 : 1 ≤ D := ap.trans_le (le_max_left _ _)
    have m1 : 1 ≤ M := by omega
    have dm := le_mul_of_one_le_left (sq_nonneg M) d1
    have m3 : M^2 ≤ M^3 := pow_le_pow_right₀ m1 (by decide)
    exact ⟨g.trans ((by nlinarith only [mul_nonneg mp.le (sub_nonneg.mpr m2)] : 2*M ≤ M^2).trans dm),
      (p.trans m3).trans (le_mul_of_one_le_left (pow_nonneg mp.le _) (by omega : 1 ≤ 2*D))⟩
  · exact finish (mul_pos ap sp) br (unequal_weights gp mp pm (mul_pos ap sp) gt cop hu hv hw hx eq)

theorem coefficients_nonzero {U V u v w x : ℤ} (up : U ≠ 0)
    (different : ¬ ((u=w ∧ v=x) ∨ (u=x ∧ v=w))) :
    U-V ≠ 0 ∨ U*(w+x)-V*(u+v) ≠ 0 ∨ U*(w*x)-V*(u*v) ≠ 0 := by
  by_contra! h
  obtain ⟨eq,s,p⟩ := h
  obtain rfl := sub_eq_zero.mp eq
  exact different (pair_of_coefficients (mul_left_cancel₀ up (sub_eq_zero.mp s).symm)
    (mul_left_cancel₀ up (sub_eq_zero.mp p).symm))

theorem square_discriminant {P G U V u v w x : ℤ} (gp : G ≠ 0) (cop : IsCoprime P G)
    (eq : U*(P-G*w)*(P-G*x)=V*(P-G*u)*(P-G*v)) :
    ∃ k : ℤ, k^2=(U*(w+x)-V*(u+v))^2-4*(U-V)*(U*(w*x)-V*(u*v)) := by
  let B := U*(w+x)-V*(u+v)
  let C := U*(w*x)-V*(u*v)
  have poly : (U-V)*P^2=G*(B*P-G*C) := by dsimp [B,C]; linear_combination eq
  obtain ⟨h,hh⟩ := (cop.symm.pow_right : IsCoprime G (P^2)).dvd_of_dvd_mul_right
    (show G ∣ (U-V)*P^2 from ⟨_,poly⟩)
  have rel : h*P^2=B*P-G*C := by
    apply mul_left_cancel₀ gp
    rw [←mul_assoc,←hh,poly]
  refine ⟨2*h*P-B,?_⟩
  change (2*h*P-B)^2=B^2-4*(U-V)*C
  rw [hh]
  linear_combination 4*h*rel

/-- A fixed comparison of defects can occur at at most two translations
of a fixed eligible shape. -/
theorem at_most_two {A B C t₁ t₂ t₃ : ℚ} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (h₁ : A*t₁^2-B*t₁+C=0) (h₂ : A*t₂^2-B*t₂+C=0) (h₃ : A*t₃^2-B*t₃+C=0)
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) : t₂=t₃ := by
  have d₂ : (t₁-t₂)*(A*(t₁+t₂)-B)=0 := by linear_combination h₁-h₂
  have d₃ : (t₁-t₃)*(A*(t₁+t₃)-B)=0 := by linear_combination h₁-h₃
  have s₂ := (mul_eq_zero.mp d₂).resolve_left (sub_ne_zero.mpr h₁₂)
  have s₃ := (mul_eq_zero.mp d₃).resolve_left (sub_ne_zero.mpr h₁₃)
  have az : A ≠ 0 := by
    intro a
    simp only [a,zero_mul,zero_sub,neg_eq_zero] at s₂
    simp only [a,s₂,zero_mul,sub_zero,zero_add] at h₁
    exact nz.elim (fun h => h a) (fun h => h.elim (fun hb => hb s₂) (fun hc => hc h₁))
  have diff : A*(t₂-t₃)=0 := by linear_combination s₂-s₃
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left az)

#print axioms equal_weights
#print axioms height
#print axioms coefficients_nonzero
#print axioms square_discriminant
#print axioms at_most_two
end OMA.SemiMagicCubes.WholeSquareRectangleDefectBound
