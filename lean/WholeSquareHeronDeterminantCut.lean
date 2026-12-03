import WholeSquareHeronFixedTwist

/-! The torus inverse and the exponent arithmetic for the Heron determinant cut. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDeterminantCut

abbrev I := Fin 3

def form {K : Type*} [CommRing K] (a b c : K) : K :=
  (a^3+b^3-c^3)^2-4*a^3*b^3

def marks {K : Type*} [CommRing K] (a b c : K) : I → K × K :=
  ![(4*a*b,4*(a^3+b^3-c^3)), (4*a*c,4*(a^3+c^3-b^3)),
    (4*b*c,4*(b^3+c^3-a^3))]

theorem mark_equations {K : Type*} [CommRing K] (a b c : K) :
    let P := marks a b c
    (∀ i, (P i).2^2=(P i).1^3+16*form a b c) ∧
      (P 0).2*(P 1).2+(P 0).2*(P 2).2+(P 1).2*(P 2).2 = -16*form a b c := by
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> simp [marks,form] <;> ring
  · dsimp [marks,form]; ring

theorem dehomogenize {K : Type*} [Field K] {a b c u d : K} (un : u≠0)
    (he : form a b c=d*u^6) : form (a/u) (b/u) (c/u)=d := by
  unfold form at he ⊢
  field_simp [un]
  linear_combination he

def recover {K : Type*} [Field K] (P : I → K×K) : K×K×K :=
  let (x₀,y₀) := P 0
  let (x₁,y₁) := P 1
  let (x₂,y₂) := P 2
  (x₂*(y₀+y₁)/(2*x₀*x₁), x₁*(y₀+y₂)/(2*x₀*x₂), x₀*(y₁+y₂)/(2*x₁*x₂))

/-- The inverse is regular where the three abscissae are nonzero. -/
theorem recover_marks {K : Type*} [Field K] [CharZero K] {a b c : K}
    (an : a≠0) (bn : b≠0) (cn : c≠0) : recover (marks a b c)=(a,b,c) := by
  unfold recover
  dsimp [marks]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp [an,bn,cn] <;> ring

theorem normalized_marks {K : Type*} [Field K] [CharZero K] {a b c u d : K}
    (an : a≠0) (bn : b≠0) (cn : c≠0) (un : u≠0) (he : form a b c=d*u^6) :
    let P := marks (a/u) (b/u) (c/u)
    (∀ i, (P i).1 ≠ 0 ∧ (P i).2^2=(P i).1^3+16*d) ∧
      (P 0).2*(P 1).2+(P 0).2*(P 2).2+(P 1).2*(P 2).2 = -16*d ∧
      recover P=(a/u,b/u,c/u) := by
  have e := mark_equations (a/u) (b/u) (c/u)
  dsimp only at e
  rw [dehomogenize un he] at e
  have na := div_ne_zero an un
  have nb := div_ne_zero bn un
  have nc := div_ne_zero cn un
  have nn (i : I) : (marks (a/u) (b/u) (c/u) i).1 ≠ 0 := by
    fin_cases i <;> dsimp [marks] <;> exact mul_ne_zero (mul_ne_zero (by norm_num) (by assumption)) (by assumption)
  exact ⟨fun i => ⟨nn i,e.1 i⟩,e.2,recover_marks na nb nc⟩

/-- The sum over positive-degree components. Splitting at one logarithm
proves the same powers as the analytic endpoint estimate. -/
theorem curve_degree_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ) {H D : ℝ}
    (hH : 1≤H) (d4 : ∀ i∈s, 4≤e i) (cap : ∑ i ∈ s, e i ≤ D) :
    (∑ i ∈ s, (e i)^2*H^(2/e i)) ≤
      D*((1+Real.log H)*H^(1/2:ℝ)+Real.exp 2*D) := by
  have L := Real.log_nonneg hH
  have hp : 0 < H := by linarith only [hH]
  have ds : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg fun i hi => by linarith only [d4 i hi]
  have dp := ds.trans cap
  let B := (1+Real.log H)*H^(1/2:ℝ)+Real.exp 2*D
  have bp : 0 ≤ B := by dsimp [B]; positivity
  have weight (i : ι) (hi : i∈s) : e i*H^(2/e i) ≤ B := by
    have ei : 0 < e i := by linarith only [d4 i hi]
    have leD : e i ≤ D := (Finset.single_le_sum (fun j hj => by linarith only [d4 j hj]) hi).trans cap
    by_cases small : e i ≤ Real.log H
    · have power : H^(2/e i) ≤ H^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hH
        ((div_le_iff₀ ei).2 (by linarith only [d4 i hi]))
      have t := mul_le_mul (show e i ≤ 1+Real.log H by linarith only [small]) power
        (Real.rpow_nonneg hp.le _) (by linarith only [L])
      have p : 0 ≤ Real.exp 2*D := by positivity
      dsimp [B]; linarith only [t,p]
    · have d : Real.log H ≤ e i := le_of_lt (lt_of_not_ge small)
      have expr : H^(2/e i) ≤ Real.exp 2 := by
        rw [Real.rpow_def_of_pos hp]
        apply Real.exp_le_exp.mpr
        rw [mul_comm,div_mul_eq_mul_div]
        exact (div_le_iff₀ ei).2 (by linarith only [d])
      have t := mul_le_mul leD expr (Real.rpow_nonneg hp.le _) dp
      have p : 0 ≤ (1+Real.log H)*H^(1/2:ℝ) := by positivity
      dsimp [B]; linarith only [t,p]
  calc
    _ ≤ ∑ i ∈ s, e i*B := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [pow_two,mul_assoc] using
        mul_le_mul_of_nonneg_left (weight i hi) (show 0≤e i by linarith only [d4 i hi])
    _ = (∑ i ∈ s, e i)*B := by rw [Finset.sum_mul]
    _ ≤ D*B := mul_le_mul_of_nonneg_right cap bp

noncomputable def threshold (p g : ℝ) : ℝ := (3-p+p*g)/(2*(1-p/18+p*g/18))
noncomputable def pairExponent (p g : ℝ) : ℝ := (3+p)/2-2*(p/36)*threshold p g

/-- The two density branches have the same exponent, and the remaining
branches are smaller over the full range of the rank moment. -/
theorem balanced_exponents {p g : ℝ} (pl : 61/50 ≤ p) (pu : p ≤ 49/40)
    (gp : 0≤g) (gu : g≤1/4) :
    let b := p/36
    let q := (p+1)/2
    let t := threshold p g
    let k := pairExponent p g
    0<t ∧ t≤9/8 ∧
      p*(1-g/2)+t*(1-4*b*(1-g/2))=k ∧
      b*t < (p-q)*(9/20) ∧
      (3+q)/2-b*t < k ∧ p+(9/20)*(3-p)<k := by
  dsimp only
  have pp : 0<p := by linarith only [pl]
  have pg := mul_nonneg pp.le gp
  have pgu := mul_le_mul_of_nonneg_left gu pp.le
  have den : 0<2*(1-p/18+p*g/18) := by linarith only [pu,pg]
  have tp : 0<threshold p g := div_pos (by linarith only [pu,pg]) den
  have tu : threshold p g≤9/8 := (div_le_iff₀ den).2 (by linarith only [pgu,pl,pg])
  have t_p : p*threshold p g ≤ p*(9/8) := mul_le_mul_of_nonneg_left tu pp.le
  refine ⟨tp,tu,?_,?_,?_,?_⟩
  · have eq : threshold p g * (2*(1-p/18+p*g/18)) = 3-p+p*g :=
      div_mul_cancel₀ _ den.ne'
    unfold pairExponent
    linear_combination eq/2
  · linarith only [t_p,pl,pu]
  · unfold pairExponent
    linarith only [t_p,pl,pu]
  · unfold pairExponent
    linarith only [t_p,pu]

theorem moment_improves {p g : ℝ} (pl : 61/50≤p) (pu : p≤49/40) (gp : 0<g) :
    pairExponent p g<pairExponent p 0 := by
  have pp : 0<p := by linarith only [pl]
  have pg := mul_pos pp gp
  have d0 : 0<2*(1-p/18+p*0/18) := by linarith only [pu]
  have dg : 0<2*(1-p/18+p*g/18) := by linarith only [pu,pg]
  have lt : threshold p 0<threshold p g := (div_lt_div_iff₀ d0 dg).2 (by nlinarith only [pg])
  unfold pairExponent
  have h := mul_lt_mul_of_pos_left lt (show 0<2*(p/36) by linarith only [pp])
  linarith only [h]

/-- Interpolate the two determinant caps with the common rank roster. -/
theorem moment_interpolation {x y a b m g : ℝ} (xp : 0<x) (yp : 0<y)
    (xa : x ≤ a) (yb : y ≤ b) (xm : x ≤ m) (ym : y ≤ m) (g0 : 0 ≤ g) (g2 : g ≤ 2) :
    x*y ≤ (a*b)^(1-g/2)*m^g := by
  have xy := mul_pos xp yp
  have ab := mul_pos (xp.trans_le xa) (yp.trans_le yb)
  have mp := xp.trans_le xm
  have e₁ : (x*y)^(1-g/2) ≤ (a*b)^(1-g/2) := Real.rpow_le_rpow xy.le
    (mul_le_mul xa yb yp.le (xp.trans_le xa).le) (by linarith only [g2])
  have e₂ : (x*y)^(g/2) ≤ m^g := by
    have t := Real.rpow_le_rpow xy.le (mul_le_mul xm ym yp.le mp.le)
      (show 0≤g/2 by linarith only [g0])
    rw [Real.mul_rpow mp.le mp.le,←Real.rpow_add mp,show g/2+g/2=g by ring] at t
    exact t
  have split : (x*y)^(1-g/2)*(x*y)^(g/2)=x*y := by
    rw [←Real.rpow_add xy,show 1-g/2+g/2=1 by ring,Real.rpow_one]
  rw [←split]
  exact mul_le_mul e₁ e₂ (Real.rpow_nonneg xy.le _) (Real.rpow_nonneg ab.le _)

#print axioms moment_interpolation

theorem base_exponent {p : ℝ} (pu : p≤49/40) :
    pairExponent p 0=(3/2+p/3)/(1-p/18) ∧ pairExponent p 0<41/20 := by
  have dp : 0<1-p/18 := by linarith only [pu]
  have dt : 0<2*(1-p/18+p*0/18) := by linarith only [pu]
  have eq : threshold p 0*(2*(1-p/18+p*0/18))=3-p+p*0 := div_mul_cancel₀ _ dt.ne'
  have bal : threshold p 0*(1-p/18)=(3-p)/2 := by linear_combination eq/2
  have val : pairExponent p 0=(3/2+p/3)/(1-p/18) := by
    apply (eq_div_iff dp.ne').2
    unfold pairExponent
    linear_combination -(p/18)*bal
  refine ⟨val,?_⟩
  rw [val]
  exact (div_lt_iff₀ dp).2 (by linarith only [pu])

theorem determinant_parameter_range :
    let p : ℝ := 3/Real.sqrt 6
    61/50 ≤ p ∧ p ≤ 49/40 := by
  let p : ℝ := 3/Real.sqrt 6
  have pp : 0<p := by dsimp [p]; positivity
  have e : p^2=3/2 := by
    change (3/Real.sqrt 6)^2=3/2
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
    norm_num
  change 61/50 ≤ p ∧ p ≤ 49/40
  constructor
  · by_contra! h
    have u := pow_lt_pow_left₀ h pp.le (by decide : (2:ℕ)≠0)
    norm_num at u
    linarith only [e,u]
  · by_contra! h
    have u := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤49/40) (by decide : (2:ℕ)≠0)
    norm_num at u
    linarith only [e,u]

#print axioms base_exponent
#print axioms determinant_parameter_range

#print axioms mark_equations
#print axioms dehomogenize
#print axioms recover_marks
#print axioms normalized_marks
#print axioms curve_degree_sum
#print axioms balanced_exponents
#print axioms moment_improves

end OMA.SemiMagicCubes.WholeSquareHeronDeterminantCut
