import WholeSquareTieLowGenusLift
import WholeSquareTieMarkedDependence

/-! Local parity contact and the diagonal profile direction on fixed tie curves. -/
namespace OMA.SemiMagicCubes.WholeSquareTieCosetContact

section Field

variable {F : Type*} [Field F]

/-- Rotate the three opponent scores. On the split profile this rotates
the three marks with ordinates $2T,-2/z,-4/(T(-2/z))$. -/
theorem cyclic_parameters {T z L : F} (hT : T ≠ 0) (hz : z ≠ 0) (hL : L ≠ 0) :
    (1-(1+L*z))/((1-T*L)-1)=z/T ∧
    ((1+L*z)-1)/((1-T*L*z)-1)=-1/T := by
  rw [show (1-T*L)-1 = -(T*L) by ring,
      show (1-T*L*z)-1 = -(T*L*z) by ring]
  constructor <;> field_simp [hT,hz,hL] <;> ring

variable [CharZero F]

/-- The two leading coefficients at the harmonic node, with the
zero-profile tangent chosen as local parameter. -/
theorem profile_contact {r : F} (hr : r ≠ 0) :
    (-1/(16*r^3)) * (-(2+r^3)/2)^3 = (2+r^3)^3/(128*r^3) := by
  field_simp [hr]
  ring

/-- A common parity-curve parameter supplies the second computation
of the same product. The ratio $q$ is the repeated/singleton index. -/
theorem contact_gives_cubic {r q : F} (hr : r ≠ 0) (hq : q ≠ 0)
    (h : (2+r^3)^3/(128*r^3) = -27*q^3/16) :
    ∃ ε : F, ε^3 = 1 ∧ (ε*r)^3 + 6*q*(ε*r) + 2 = 0 := by
  let d := 6*q*r
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq) hr
  have hh := (div_eq_iff (mul_ne_zero (by norm_num : (128:F) ≠ 0) (pow_ne_zero 3 hr))).mp h
  rw [show (-27*q^3/16)*(128*r^3) = -216*q^3*r^3 by ring] at hh
  have hc : (-(2+r^3))^3 = d^3 := by
    dsimp [d]
    linear_combination -hh
  let ε := -(2+r^3)/d
  have hε : ε^3 = 1 := by
    dsimp [ε]
    rw [div_pow,hc,div_self (pow_ne_zero 3 hd)]
  refine ⟨ε,hε,?_⟩
  have hl := (div_mul_cancel₀ (-(2+r^3)) hd : ε*d = -(2+r^3))
  rw [mul_pow,hε,one_mul]
  dsimp [d] at hl
  linear_combination hl

omit [CharZero F] in
/-- Vieta's formulas on $Y=mX+b$ and $Y^2=X^3+1$. -/
theorem collinear_ordinate_product (m b x y z : F)
    (hs : x+y+z=m^2) (hp : x*y+x*z+y*z = -2*m*b)
    (hm : x*y*z=b^2-1) :
    (m*x+b+1)*(m*y+b+1)*(m*z+b+1)=(b+1)^3 := by
  linear_combination m*(b+1)^2*hs+m^2*(b+1)*hp+m^3*hm

omit [CharZero F] in
theorem diagonal_pencil_discriminant (m : F) :
    let a := -m^2
    let b := 6*m
    let c := (-8 : F)
    a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c = 4*(m^6-432) := by
  dsimp only
  ring

/-- The contact quadratic from cubing the derivative of the moving product
has no multiple root. -/
theorem product_contact_simple {m n u : F} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : n^3*(u+2)^2-m^3*(u-2)^2=0)
    (hd : n^3*(u+2)-m^3*(u-2)=0) : False := by
  have he : 4*n^3*(u+2)=0 := by linear_combination h-(u-2)*hd
  have hu := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn))
  have he' : m^3*(u-2)=0 := by rw [hu,mul_zero,zero_sub,neg_eq_zero] at hd; exact hd
  have hu' := (mul_eq_zero.mp he').resolve_left (pow_ne_zero 3 hm)
  have h4 : (4:F)=0 := by linear_combination hu-hu'
  exact (by norm_num : (4:F) ≠ 0) h4

omit [CharZero F] in
theorem product_derivative_at_zero {m n u v : F} (hu : u ≠ 0) (h : u*v = -4) :
    m^3*v^3*(u*(u-2))^2+n^3*u^3*(v*(v-2))^2 =
      64/u*(n^3*(u+2)^2-m^3*(u-2)^2) := by
  have hv : v = -4/u := (eq_div_iff hu).mpr (by rw [mul_comm]; exact h)
  rw [hv]
  field_simp [hu]
  ring

omit [CharZero F] in
/-- Radicand of the free profile mark for the two nonconstant products of
an opposite pair translated by a flex. -/
theorem opposite_pair_radicals {u : F} (hu : u ≠ 0) (h₂ : u-2 ≠ 0) :
    (8/(u*(u-2)))*(8/(u*(u-2))-2)=16*(4-u*(u-2))/(u*(u-2))^2 ∧
    (-4*(u-2)/u^2)*(-4*(u-2)/u^2-2)=8*(u-2)*(u^2+2*u-4)/u^4 := by
  constructor <;> field_simp [hu,h₂] <;> ring

omit [CharZero F] in
theorem double_ordinate_factors (y : F) :
    8*y^3-(y^4+18*y^2-27)=-(y-3)^3*(y+1) ∧
    -8*y^3-(y^4+18*y^2-27)=-(y+3)^3*(y-1) := by
  constructor <;> ring

omit [CharZero F] in
theorem double_product_numerators (y : F) :
    (y+3)^3*(y-1)+8*y^3*(y+1)=9*y^4+16*y^3+18*y^2-27 ∧
    (y+3)*(y-3)^3+16*y^3=y^4+10*y^3+54*y-81 := by
  constructor <;> ring

/-- Coefficients of a square of a monic quadratic cannot give either
quartic numerator from the slope with degrees one and four. -/
theorem double_product_not_squares {a b : F} :
    ¬ (18*a=16 ∧ 18*a*b=0 ∧ 9*b^2= -27) ∧
    ¬ (2*a=10 ∧ 2*a*b=54 ∧ a^2+2*b=0) := by
  constructor
  · rintro ⟨ha,hab,hb⟩
    have h : 16*b=0 := by linear_combination hab-b*ha
    have h0 := (mul_eq_zero.mp h).resolve_left (by norm_num : (16:F) ≠ 0)
    rw [h0] at hb
    norm_num at hb
  · rintro ⟨ha,hab,hb⟩
    have h₁ : a=5 := by linear_combination ha/2
    subst a
    have h₂ : (179:F)=0 := by linear_combination 5*hb-hab
    exact (by norm_num : (179:F)≠0) h₂

end Field

/-- An Eisenstein root $x+y\sqrt{-3}$ of the contact cubic has these
real and imaginary coefficient identities. A nonzero imaginary part
gives a rational point with nonzero ordinate on the fixed Mordell curve. -/
theorem cm_contact_point {x y q : ℚ} (hy : y ≠ 0)
    (hreal : x^3-9*x*y^2+6*q*x+2 = 0)
    (himag : 3*x^2*y-3*y^3+6*q*y = 0) :
    ∃ Y : ℚ, Y ≠ 0 ∧ Y^2=(2*q)^3+1 := by
  have hprod : y*(3*x^2-3*y^2+6*q)=0 := by linear_combination himag
  have hzero := (mul_eq_zero.mp hprod).resolve_left hy
  have hq : 2*q = y^2-x^2 := by linear_combination hzero/3
  have hx : x*(x^2+3*y^2)=1 := by linear_combination -hreal/2+3*x*hq/2
  refine ⟨y*(3*x^2+y^2),mul_ne_zero hy (by positivity),?_⟩
  calc
    (y*(3*x^2+y^2))^2 = (x*(x^2+3*y^2))^2+(y^2-x^2)^3 := by ring
    _ = (2*q)^3+1 := by rw [hx,←hq]; ring

/-- The only arithmetic input is the rational-point classification
for the fixed curve with nonzero ordinate. -/
theorem nonreal_contact_impossible {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (oddA : ¬ (2:ℤ) ∣ a) (evenB : (2:ℤ) ∣ b)
    (mordell : ∀ X Y : ℚ, Y ≠ 0 → Y^2=X^3+1 → X=0 ∨ X=2)
    {x y : ℚ} (hy : y ≠ 0)
    (hreal : x^3-9*x*y^2+6*((a:ℚ)/b)*x+2 = 0)
    (himag : 3*x^2*y-3*y^3+6*((a:ℚ)/b)*y = 0) : False := by
  obtain ⟨Y,hY,he⟩ := cm_contact_point hy hreal himag
  have hbr : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have har : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  rcases mordell _ _ hY he with hz | ht
  · exact (mul_ne_zero (by norm_num) (div_ne_zero har hbr)) hz
  · have hq : (a:ℚ)/b=1 := by linarith
    have heq : (a:ℚ)=b := ((div_eq_iff hbr).mp hq).trans (one_mul _)
    have hab : a=b := by exact_mod_cast heq
    exact oddA (by simpa [hab] using evenB)

/-- Coordinates in the basis $1,\zeta$ of each phase line. -/
theorem phase_line_coefficients {α γ : ℚ}
    (h : ∃ t : ℚ, (α,γ)=(t,0) ∨ (α,γ)=(0,t) ∨ (α,γ)=(-t,-t)) :
    α=0 ∨ γ=0 ∨ α=γ := by
  obtain ⟨t,ht⟩ := h
  rcases ht with e | e | e
  · exact Or.inr (Or.inl (congrArg Prod.snd e))
  · exact Or.inl (congrArg Prod.fst e)
  · exact Or.inr (Or.inr ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm))

/-- The split Mordell curve also controls three rational profile slopes
when the contact cubic has three distinct roots. -/
theorem distinct_contact_roots_impossible
    (mordell : ∀ X Y : ℚ, Y ≠ 0 → Y^2=X^3+1 → X=0 ∨ X=2)
    {x y z : ℚ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : x+y+z=0) (hp : x*y*z = -2) : False := by
  have h : x*y*(x+y)=2 := by linear_combination x*y*hs-hp
  have hn : x*y ≠ 0 := by
    intro he
    rw [he,zero_mul] at h
    norm_num at h
  let Y := x*y*(x-y)/2
  have hY : Y ≠ 0 := div_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr hxy)) (by norm_num)
  have he : Y^2=(- (x*y))^3+1 := by
    calc
      Y^2 = (x*y*(x+y))^2/4-(x*y)^3 := by dsimp [Y]; ring
      _ = _ := by rw [h]; ring
  rcases mordell _ _ hY he with hz | ht
  · exact hn (neg_eq_zero.mp hz)
  · have hprod : x*y = -2 := by linarith
    rw [hprod] at h
    have hsum : x+y = -1 := by linarith
    have hz : z = 1 := by linarith
    have hfact : (x-1)*(y-1)=0 := by linear_combination hprod-hsum
    rcases mul_eq_zero.mp hfact with h₁ | h₂
    · exact hxz ((sub_eq_zero.mp h₁).trans hz.symm)
    · exact hyz ((sub_eq_zero.mp h₂).trans hz.symm)

theorem viete_contact {x y z q : ℚ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x^3+6*q*x+2=0) (hy : y^3+6*q*y+2=0) (hz : z^3+6*q*z+2=0) :
    x+y+z=0 ∧ x*y*z = -2 := by
  have diff {u v : ℚ} (hn : u ≠ v)
      (hu : u^3+6*q*u+2=0) (hv : v^3+6*q*v+2=0) :
      u^2+u*v+v^2+6*q=0 := by
    apply (mul_eq_zero.mp (show (u-v)*(u^2+u*v+v^2+6*q)=0 by
      linear_combination hu-hv)).resolve_left (sub_ne_zero.mpr hn)
  have d₁ := diff hxy hx hy
  have d₂ := diff hxz hx hz
  have hsum : x+y+z=0 :=
    (mul_eq_zero.mp (show (y-z)*(x+y+z)=0 by linear_combination d₁-d₂)).resolve_left
      (sub_ne_zero.mpr hyz)
  exact ⟨hsum, by linear_combination x*y*hsum-x*d₁+hx⟩

theorem unequal_order_contact {m n : ℕ} (h : 9*min m n = 6*m+3*n) : m=n := by omega

theorem product_branch_lower_bound {pole branch : ℕ} (hp : 9 ≤ pole)
    (zeros : pole ≤ 2*branch) : 5 ≤ branch := by omega

theorem zero_normal_genus_budget {g G b bad : ℕ} (hG : 6≤G) (rh : G+2=3*g+b)
    (hb : b≤6) (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) :
    g=1 ∧ G≤7 ∧ bad=0 := by omega

theorem zero_normal_projection_degree {d g G : ℕ} (hd : 0<d) (hg : 6≤g)
    (hG : G≤10) (proj : G=1+d*(g-1)) : d=1 := by
  by_contra hn
  have h : 10 ≤ d*(g-1) := Nat.mul_le_mul (by omega : 2≤d) (by omega : 5≤g-1)
  omega

theorem six_fixed_branches {G b : ℕ} (phase : b%3=0)
    (hG : 6≤G) (rh : G+2=3+b) (cap : b≤6) : G=7 ∧ b=6 := by omega

theorem five_good_branch_budget {g G b good bad : ℕ}
    (hg : g ≤ 1) (hG : 2 ≤ G) (rh : G+2=3*g+b)
    (phase : b%3=0) (sum : b=good+bad) (cap : good ≤ 5)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) :
    G=4 ∧ (g=0 → 0<bad) := by
  have gs := WholeSquareTieRankTwoCurves.surviving_graph_genera
    hg hG rh phase sum (by omega : good ≤ 9) lift
  omega

/-- Once the normalization projects isomorphically to the profile curve
there is at most one fixed branch over each of the three admissible nodes. -/
theorem three_profile_branch_budget {g G b bad : ℕ}
    (hG : 2 ≤ G) (rh : G+2=3*g+b) (phase : b%3=0) (cap : b≤3)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) :
    g=1 ∧ G=4 ∧ b=3 ∧ bad=0 := by omega

theorem genus_four_projection_degree {d g : ℕ}
    (hd : 0<d) (hg : 3≤g) (rh : d*(g-1)=3) : d=1 := by
  by_contra hn
  have a : 2 ≤ d := by omega
  have b : 2 ≤ g-1 := by omega
  have h : 4 ≤ d*(g-1) := Nat.mul_le_mul a b
  omega

/-- Over a smaller profile curve the swap pairs the allowed fixed branches
with disallowed ones. Only one lift per allowed branch can be a good tuple. -/
theorem swapped_profile_obstruction {g G b good bad d g₀ q₀ fixed : ℕ}
    (hd : 3≤d) (hg₀ : 3≤g₀) (hG : G≤10) (proj : G=1+d*(g₀-1))
    (hr₀ : fixed+3*q₀=g₀+2) (swapped : 2*good≤fixed)
    (rh : G+2=3*g+b) (phase : b%3=0) (sum : b=good+bad)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3)) : False := by
  have hg₄ : g₀≤4 := by
    by_contra hn
    have h : 12≤d*(g₀-1) := Nat.mul_le_mul hd (by omega : 4≤g₀-1)
    omega
  have hi : 6≤d*(g₀-1) := Nat.mul_le_mul hd (by omega : 2≤g₀-1)
  have h := (WholeSquareTieRankTwoCurves.one_good_node_budget
    (by omega : 2≤G) rh phase sum (by omega : good≤3) lift).1
  omega

/-- For the diagonal direction the degree of the étale projection is
at least two because degree one would lift reversed flex tuples. -/
theorem diagonal_genus_obstruction {g G b good bad d : ℕ}
    (hG : 2 ≤ G) (rh : G+2=3*g+b) (phase : b%3=0)
    (sum : b=good+bad) (cap : good≤3)
    (lift : (g=1 ∧ bad=0) ∨ (g=0 ∧ bad≤3))
    (proj : G=1+3*d) (rev : 2≤d) : False := by
  have hg := (WholeSquareTieRankTwoCurves.one_good_node_budget hG rh phase sum cap lift).1
  omega

#print axioms cyclic_parameters
#print axioms profile_contact
#print axioms contact_gives_cubic
#print axioms collinear_ordinate_product
#print axioms diagonal_pencil_discriminant
#print axioms product_contact_simple
#print axioms product_derivative_at_zero
#print axioms opposite_pair_radicals
#print axioms double_ordinate_factors
#print axioms double_product_numerators
#print axioms double_product_not_squares
#print axioms cm_contact_point
#print axioms nonreal_contact_impossible
#print axioms phase_line_coefficients
#print axioms distinct_contact_roots_impossible
#print axioms viete_contact
#print axioms unequal_order_contact
#print axioms product_branch_lower_bound
#print axioms zero_normal_genus_budget
#print axioms zero_normal_projection_degree
#print axioms six_fixed_branches
#print axioms five_good_branch_budget
#print axioms three_profile_branch_budget
#print axioms genus_four_projection_degree
#print axioms swapped_profile_obstruction
#print axioms diagonal_genus_obstruction

end OMA.SemiMagicCubes.WholeSquareTieCosetContact
