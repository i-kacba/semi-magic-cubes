import WholeSquareTieCosetContact

/-! The projection degree, the surviving parity divisor, and the finite
fibre transfer on fixed low-genus tie graphs. -/
namespace OMA.SemiMagicCubes.WholeSquareTieIndependentParity

section Projection

theorem projection_degree_options {G g d : ℕ} (hg : 3≤g) (hd : 0<d)
    (genus : G=4 ∨ G=7 ∨ G=10) (rh : G=1+d*(g-1)) :
    d=1 ∨ d=2 ∨ d=3 := by
  have cap : d≤4 := by
    by_contra hn
    have := Nat.mul_le_mul (by omega : 5≤d) (by omega : 2≤g-1)
    omega
  interval_cases d <;> omega

theorem cm_fixed_order_three {G : Type*} [AddCommGroup G]
    (ζ : G → G) {P : G} (fixed : ζ P=P) (cm : ζ (ζ P)+ζ P+P=0) :
    (3:ℕ) • P=0 := by
  simpa only [fixed,three_nsmul,add_assoc] using cm

variable {F : Type*} [Field F] [CharZero F]

/-- On each axis the flex translation is represented in the complement
coordinate by the same Möbius matrix. -/
theorem first_flex_mobius {T x : F} (hT : T ≠ 0) (_h₁ : T-1 ≠ 0)
    (hx : T*x-1 ≠ 0) :
    (1+(T-1)*(2-4/(2*(T*x-1)/(T-1)))/2)/T =
      (T^2*x-(T^2-T+1))/(T^2*x-T) := by
  rw [show T^2*x-T=T*(T*x-1) by ring]
  field_simp [hT,_h₁,hx]
  ring

omit [CharZero F] in
/-- Proportionality of the conjugate by $x\mapsto L/x$ and the
original matrix forces $T^2=1$. -/
theorem flex_conjugate_same {T L k : F} (hT : T≠0) (hL : L≠0)
    (e₁ : -L*T=k*T^2) (e₂ : T^2*L=k*(-T)) : T^2=1 := by
  have h : -L=k*T := by
    apply mul_right_cancel₀ hT
    linear_combination e₁
  apply mul_right_cancel₀ hL
  linear_combination e₂+h

omit [CharZero F] in
/-- Proportionality to the inverse matrix forces the excluded product. -/
theorem flex_conjugate_inverse {T L k : F} (hT : T≠0)
    (e₁ : -L*T=k*(-T)) (e₂ : -(T^2-T+1)=k*(-T^2)) :
    T^2*L=T^2-T+1 := by
  have h : L=k := by
    apply mul_right_cancel₀ hT
    linear_combination -e₁
  subst k
  linear_combination e₂

theorem no_real_flex_fixed {p : ℝ} (hp : p≠0) (h : 2-4/p=p) : False := by
  have e := (div_eq_iff hp).mp (show 4/p=2-p by linear_combination -h)
  nlinarith [sq_nonneg (p-1)]

theorem inverse_flex_excludes_chamber {T L : ℝ} (hT : 1<T) (hp : 0<1-T^2*L)
    (e : T^2*L=T^2-T+1) : False := by
  have hn := mul_pos (by linarith : 0<T) (by linarith : 0<T-1)
  nlinarith

end Projection

section Parity

variable {F : Type*} [Field F] [CharZero F]

/-- The surviving parity radical has the three shifted profile ordinates
as its non-cube factors after pulling back to the split profile. -/
theorem parity_radical_product {u v w f : F} (hw : w≠0) (hv : v+2≠0)
    (prod : u*v*w= -8) (repeated : f=(4-u*v)/(2*(v+2))) :
    4*f*(f-1)*(v+2)^3=(-4*v/w)*(u+2)*(v+2)*(w+2) := by
  have sub : f-1 = -v*(u+2)/(2*(v+2)) := by
    rw [repeated]
    field_simp [hv]
    ring
  have repl : 4-u*v=4*(w+2)/w := by
    apply (eq_div_iff hw).mpr
    linear_combination -prod
  rw [sub,repeated,repl]
  field_simp [hw,hv]
  ring

/-- The three opponent cubed scores are cyclic sums of profiles. -/
theorem shifted_score_chart {T z u v w : F} (hT : T≠0) (hz : z≠0)
    (hu : u=2*T) (hv : v= -2/z) (hw : w=2*z/T) :
    (1+z)/T=2/u+w/2 ∧ T-z=u/2+2/v ∧ (T-1)/z=v/2+2/w := by
  rw [hu,hv,hw]
  constructor
  · field_simp [hT]
  constructor <;> field_simp [hT,hz] <;> ring

theorem shifted_scores_at_parity_collision {z : F} (hz : z≠0) :
    (1+z)/(-1)+2=1-z ∧ (-1-z)+2=1-z ∧
      ((-1:F)-1)/z+2=2*(z-1)/z := by
  constructor
  · ring
  constructor
  · ring
  · field_simp [hz]
    ring

theorem harmonic_differential_ratio {r θ : F} (hr : r≠0) (hθ : θ≠0)
    (contact : (2+r^3)^3/(128*r^3) = -27/(16*θ^3)) :
    θ^3*(2+r^3)^3 = -216*r^3 := by
  have h := (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr))
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hθ))).mp contact
  linear_combination h/16

/-- A torsion pair on the parity curve forces the constant quotient
of an elliptic coset to be torsion. -/
theorem harmonic_coset_torsion {G : Type*} [AddCommGroup G] {R S D : G}
    {a b : ℤ} (h : D=b•R-a•S) (hr : (6:ℤ)•R=0) (hs : (3:ℤ)•S=0) :
    (6:ℤ)•D=0 := by
  have hs' : (6:ℤ)•S=0 := by rw [show (6:ℤ)=2*3 by norm_num,mul_zsmul,hs,zsmul_zero]
  simp only [h,zsmul_sub,smul_comm (6:ℤ) b,smul_comm (6:ℤ) a,hr,hs',zsmul_zero,sub_zero]

theorem exact_degree_cap {d₁ d₂ d₃ b t₂ t₃ : ℕ}
    (order_sum : d₁+d₂+d₃=b+3*(t₂+t₃)) (h₂ : t₂≤3) (h₃ : t₃≤9) :
    d₁+d₂+d₃≤b+36 := by omega

/-- Two independent pullbacks require a two-dimensional character
eigenspace. The order-one branch counts are multiples of three. -/
theorem parity_branch_minimum {g b eig : ℕ}
    (he : 2≤eig) (phase : b%3=0)
    (rr : 3*eig+3=3*g+2*b) :
    (g=0 → 6≤b) ∧ (g=1 → 3≤b) := by omega

theorem gauss_quotient_degree {G e : ℕ} (hG : G≤10) (pullback : 3*e+2≤2*G) :
    e≤6 := by omega

/-- A primitive relation is bounded by the cofactors of an integral
rank-two degree pairing matrix. This is the cofactor estimate. -/
theorem cofactor_bound {bound a b c d : ℤ}
    (ha : abs a ≤ 2*bound) (hb : abs b ≤ 2*bound)
    (hc : abs c ≤ 2*bound) (hd : abs d ≤ 2*bound) :
    abs (a*d-b*c) ≤ 8*bound^2 := by
  have hnn : 0 ≤ 2*bound := (abs_nonneg a).trans ha
  calc
    abs (a*d-b*c) ≤ abs (a*d)+abs (b*c) := abs_sub _ _
    _ ≤ (2*bound)*(2*bound)+(2*bound)*(2*bound) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha hd (abs_nonneg _) hnn)
        (mul_le_mul hb hc (abs_nonneg _) hnn)
    _ = _ := by ring

end Parity

section Transfer

/-- The companion polynomial gives finitely many slopes for every
retained pair. The fixed-profile input concerns the full primitive lift. -/
theorem finite_from_parity_readings {A : Type*} (S : Set A) (f g T : A→ℚ)
    (pairFinite : ((fun a => (f a,g a)) '' S).Finite)
    (physical : ∀ a∈S,f a≠0 ∧
      g a*(T a)^2*(T a+2*f a-1)=f a*(2*T a+(1-T a)*f a))
    (full : ∀ u v t : ℚ,{a∈S | f a=u ∧ g a=v ∧ T a=t}.Finite) : S.Finite := by
  apply (pairFinite.biUnion (fun uv huv => show {a∈S | (f a,g a)=uv}.Finite from by
    obtain ⟨a,ha,rfl⟩ := huv
    have H := WholeSquareTieMarkedDependence.finite_companion_slopes
      (g := g a) (physical a ha).1
    apply (H.biUnion (fun t _ => full (f a) (g a) t)).subset
    rintro z ⟨hz,h⟩
    have hf : f z=f a := congrArg Prod.fst h
    have hg : g z=g a := congrArg Prod.snd h
    refine Set.mem_iUnion₂.mpr ⟨T z,?_,hz,hf,hg,rfl⟩
    simpa only [Set.mem_setOf_eq,←hf,←hg] using (physical z hz).2)).subset
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨(f a,g a),⟨a,ha,rfl⟩,ha,rfl⟩

theorem parity_menu_iff_finite {A K : Type*} (S : Set A) (classOf : A→K)
    (fixed : ∀ k,{a∈S | classOf a=k}.Finite) :
    S.Finite ↔ (classOf '' S).Finite := by
  constructor
  · intro h
    exact h.image _
  · intro h
    apply (h.biUnion (fun k _ => fixed k)).subset
    intro a ha
    exact Set.mem_iUnion₂.mpr ⟨classOf a,⟨a,ha,rfl⟩,ha,rfl⟩

end Transfer

#print axioms projection_degree_options
#print axioms cm_fixed_order_three
#print axioms first_flex_mobius
#print axioms flex_conjugate_same
#print axioms flex_conjugate_inverse
#print axioms no_real_flex_fixed
#print axioms inverse_flex_excludes_chamber
#print axioms parity_radical_product
#print axioms shifted_score_chart
#print axioms shifted_scores_at_parity_collision
#print axioms harmonic_differential_ratio
#print axioms harmonic_coset_torsion
#print axioms exact_degree_cap
#print axioms parity_branch_minimum
#print axioms gauss_quotient_degree
#print axioms cofactor_bound
#print axioms finite_from_parity_readings
#print axioms parity_menu_iff_finite

end OMA.SemiMagicCubes.WholeSquareTieIndependentParity
