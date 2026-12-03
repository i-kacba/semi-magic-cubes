import WholeSquareOuterSlopeCertificate

/-! Archimedean inequalities for signed outer-slope charts. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeSigned

open WholeSquareOuterSlopeCertificate

private theorem abs_one_add (s : ℚ) : |1+s|≤1+|s| := by
  simpa using abs_add_le (1:ℚ) s

private theorem slope_error {A u : ℚ} (ap : 0<A) (up : 0<u) (s : ℚ) :
    A* |s-s*quad A (s*u)/quad A u| ≤ (1+|s|)^3*u := by
  let K := 1+|s|
  let P := quad A u
  have Pp : 0<P := by unfold P quad; positivity
  have Kp : 0<K := by unfold K; positivity
  have K1 : 1≤K := by unfold K; linarith only [abs_nonneg s]
  have sb : |s|≤K := by unfold K; linarith
  have cs : |1-s|≤K := by
    simpa [K,sub_eq_add_neg] using abs_add_le (1:ℚ) (-s)
  have ss : |1+s|≤K := abs_one_add s
  have e : s-s*quad A (s*u)/P = s*(1-s)*u*(3*A+(1+s)*u)/P := by
    apply (eq_div_iff Pp.ne').mpr
    field_simp [Pp.ne']
    unfold P quad
    ring
  have absx : |3*A+(1+s)*u|≤3*A+K*u := by
    calc
      _ ≤ |3*A|+|(1+s)*u| := abs_add_le _ _
      _ = 3*A+|1+s| * u := by rw [abs_of_pos (by positivity : 0<3*A),abs_mul,abs_of_pos up]
      _ ≤ _ := by gcongr
  have xbound : A* |3*A+(1+s)*u|≤K*P := by
    have q : A*(3*A+u)≤P := by unfold P quad; nlinarith only [mul_nonneg ap.le up.le,sq_nonneg u]
    have three : 3*A+K*u≤K*(3*A+u) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr K1) ap.le]
    calc
      _ ≤ A*(3*A+K*u) := by gcongr
      _ ≤ A*(K*(3*A+u)) := by gcongr
      _ = K*(A*(3*A+u)) := by ring
      _ ≤ _ := by gcongr
  change A* |s-s*quad A (s*u)/P|≤K^3*u
  rw [e,abs_div,abs_of_pos Pp,← mul_div_assoc]
  apply (div_le_iff₀ Pp).mpr
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos up]
  calc
    _ = |s| * |1-s| * u*(A* |3*A+(1+s)*u|) := by ring
    _ ≤ K*K*u*(K*P) := by gcongr
    _ = _ := by ring

/-- Both horizontal slope errors are controlled independently of the signs
of the signed projective slopes. -/
theorem signed_horizontal {A C u v s t : ℚ} (ap : 0<A) (ac : A<C) (up : 0<u) (vp : 0<v)
    (o : u*quad A u=v*quad C v)
    (h : s*u*quad A (s*u)=t*v*quad C (t*v)) :
    A* |s-t|≤2*(1+|s|+|t|)^3*u ∧ v≤u := by
  have cp := ap.trans ac
  have qa : 0<quad A u := by unfold quad; positivity
  have qc : 0<quad C v := by unfold quad; positivity
  have vu : v≤u := by
    by_contra! uv
    have m : A*u≤C*v := mul_le_mul ac.le uv.le up.le cp.le
    have cmp : quad A u≤quad C v := by
      unfold quad
      nlinarith only [m,pow_le_pow_left₀ ap.le ac.le 2,pow_le_pow_left₀ up.le uv.le 2]
    exact (ne_of_lt ((mul_lt_mul_of_pos_right uv qa).trans_le
      (mul_le_mul_of_nonneg_left cmp vp.le))) o
  let k := s*quad A (s*u)/quad A u
  have e : k=t*quad C (t*v)/quad C v := by
    calc
      k = (s*u*quad A (s*u))/(u*quad A u) := by
        dsimp [k]; field_simp [up.ne',qa.ne']
      _ = (t*v*quad C (t*v))/(v*quad C v) := by rw [h,o]
      _ = _ := by field_simp [vp.ne',qc.ne']
  have es : A* |s-k|≤(1+|s|)^3*u := slope_error ap up s
  have et : C* |t-k|≤(1+|t|)^3*v := by rw [e]; exact slope_error cp vp t
  let F := 1+|s|+|t|
  have S : (1+|s|)^3*u≤F^3*u := by
    have e : 1+|s|≤F := by dsimp [F]; linarith only [abs_nonneg t]
    gcongr
  have T : (1+|t|)^3*v≤F^3*u := by
    have e : 1+|t|≤F := by dsimp [F]; linarith only [abs_nonneg s]
    gcongr
  have tri := abs_sub_le s k t
  have a : A* |s-t|≤A* |s-k|+A* |t-k| := by
    rw [←mul_add,abs_sub_comm t k]
    exact mul_le_mul_of_nonneg_left tri ap.le
  refine ⟨?_,vu⟩
  change A* |s-t|≤2*F^3*u
  calc
    _ ≤ A* |s-k|+A* |t-k| := a
    _ ≤ F^3*u+F^3*u := add_le_add (es.trans S)
      ((mul_le_mul_of_nonneg_right ac.le (abs_nonneg _)).trans (et.trans T))
    _ = _ := by ring

/-- The omitted line can lie below, between or above the two selected lines.
Only its actual positive midpoint root is used in this estimate. -/
theorem signed_vertical {A C u v α β E F : ℚ} (ap : 0<A) (ac : A<C)
    (up : 0<u) (vp : 0≤v) (vu : v≤u) (ep : 0<E)
    (left : E=A+α*(C-A)) (right : F=A+u+β*(C+v-(A+u)))
    (f : F^3-E^3=(A+u)^3-A^3) :
    |α-β| * (C-A)≤A+(1+|β|)*u := by
  have cube := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
  have b : A<A+u := by linarith
  have ef : E<F := cube.lt_iff_lt.mp (by linarith only [f,cube b])
  let D := F-E
  have dp : 0<D := sub_pos.mpr ef
  have Dle : D≤A+u := by
    by_contra! h
    have d : D^3≤F^3-E^3 := by
      have e : F^3-E^3-D^3=3*E*D*(E+D) := by dsimp [D]; ring
      have p : 0≤3*E*D*(E+D) := by positivity
      linarith only [e,p]
    linarith only [d,f,cube h,pow_pos ap 3]
  have h : (α-β)*(C-A)=u-D-β*(u-v) := by
    dsimp [D]
    linear_combination right-left
  have ut : |u-D|≤A+u := abs_le.mpr ⟨by linarith only [ap,Dle,up],by linarith only [ap,dp]⟩
  have uv : |u-v|≤u := by rw [abs_of_nonneg (sub_nonneg.mpr vu)]; linarith only [vp]
  have cs : 0≤C-A := sub_nonneg.mpr ac.le
  calc
    |α-β| * (C-A) = |(α-β)*(C-A)| := by rw [abs_mul,abs_of_nonneg cs]
    _ = |u-D-β*(u-v)| := by rw [h]
    _ ≤ |u-D|+|β*(u-v)| := abs_sub _ _
    _ ≤ (A+u)+|β| * u := by
      rw [abs_mul]
      exact add_le_add ut (mul_le_mul_of_nonneg_left uv (abs_nonneg _))
    _ = _ := by ring

#print axioms signed_horizontal
#print axioms signed_vertical

end OMA.SemiMagicCubes.WholeSquareOuterSlopeSigned
