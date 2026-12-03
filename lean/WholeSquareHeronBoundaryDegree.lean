import WholeSquareHeronLowGenus

/-! Contact charges and the two-axis rigidity at permutation boundary points. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronBoundaryDegree

open scoped BigOperators
abbrev I := Fin 3

private def signedHeron {F : Type*} [CommRing F] (p : I → F) :=
  2*∑ j, (p j)^2 - (∑ j, p j)^2

/-- A rectangle-free row overlap contains at most one nonzero product.
On the Heron boundary it then contains none. -/
theorem sparse_heron_zero {F : Type*} [Field F] (p : I → F)
    (sparse : ∀ i j, i ≠ j → p i ≠ 0 → p j = 0)
    (heron : signedHeron p = 0) : ∀ i, p i = 0 := by
  intro i
  by_contra hn
  have same (j : I) (ne : j ≠ i) : p j = 0 := sparse i j (Ne.symm ne) hn
  unfold signedHeron at heron
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at heron
  fin_cases i
  · change p (0 : I) ≠ 0 at hn
    have a := same (1 : I) (by decide)
    have b := same (2 : I) (by decide)
    rw [a,b] at heron
    exact (pow_ne_zero 2 hn) (by linear_combination heron)
  · change p (1 : I) ≠ 0 at hn
    have a := same (0 : I) (by decide)
    have b := same (2 : I) (by decide)
    rw [a,b] at heron
    exact (pow_ne_zero 2 hn) (by linear_combination heron)
  · change p (2 : I) ≠ 0 at hn
    have a := same (0 : I) (by decide)
    have b := same (1 : I) (by decide)
    rw [a,b] at heron
    exact (pow_ne_zero 2 hn) (by linear_combination heron)

/-- If the rectangle-free Heron support has disjoint rows, the common
line sums and a nonzero cell force a permutation support. -/
theorem permutation_support {F : Type*} [Field F] (a : I → I → F) (S : F)
    (rows : ∀ i, ∑ j, a i j = S) (cols : ∀ j, ∑ i, a i j = S)
    (one : ∃ i j, a i j ≠ 0)
    (disjoint : ∀ i k j, i ≠ k → a i j ≠ 0 → a k j = 0) :
    ∃ σ : Equiv.Perm I, ∀ i j, a i j ≠ 0 ↔ i = σ j := by
  classical
  obtain ⟨i,j,hij⟩ := one
  have eq : S = a i j := by
    rw [← cols j]
    apply Finset.sum_eq_single i
    · intro k _ hki
      exact disjoint i k j (Ne.symm hki) hij
    · simp
  have Sn : S ≠ 0 := eq ▸ hij
  have existsCol (j : I) : ∃ i, a i j ≠ 0 := by
    by_contra! h
    exact Sn (by simpa [h] using (cols j).symm)
  have existsRow (i : I) : ∃ j, a i j ≠ 0 := by
    by_contra! h
    exact Sn (by simpa [h] using (rows i).symm)
  let f (j : I) := (existsCol j).choose
  have fn (j : I) : a (f j) j ≠ 0 := (existsCol j).choose_spec
  have unique {i j : I} (hn : a i j ≠ 0) : i = f j := by
    by_contra n
    exact fn j (disjoint i (f j) j n hn)
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨j,hj⟩ := existsRow i
    exact ⟨j,(unique hj).symm⟩
  choose g hg using surj
  have gi : Function.Injective g := fun x y h => (hg x).symm.trans ((congrArg f h).trans (hg y))
  have gs := Finite.surjective_of_injective gi
  have fi : Function.Injective f := by
    intro x y eq
    obtain ⟨u,rfl⟩ := gs x
    obtain ⟨v,rfl⟩ := gs y
    rw [hg u,hg v] at eq
    exact congrArg g eq
  let σ := Equiv.ofBijective f ⟨fi,fun x => ⟨g x,hg x⟩⟩
  exact ⟨σ,fun i j => ⟨unique,fun h => h.symm ▸ fn j⟩⟩

/-- For a permutation contact the sum on the three principal rectangles
is T and the sum on the six others is 3T. -/
theorem permutation_spread {lo hi T : ℕ} (small : 3*lo ≤ T) (large : 3*T ≤ 6*hi) :
    3*lo ≤ 2*hi := by omega

/-- At a permutation contact the extreme corner orders yield the
linear charge for poles and finite zero-abscissa marks. -/
theorem permutation_contact_charge {k lo hi u v : ℚ}
    (spread : 3*lo ≤ 2*hi) (pole : lo = k/3 - 2*u) (flex : hi = k/3+v) :
    k ≤ 18*u+6*v := by linarith

/-- With all marks finite, if the largest flex log has order one it
forces a single unramified contact of Heron order six. -/
theorem critical_orders {e k p ℓ : ℕ} (ep : 0 < e) (kp : 0 < k)
    (pmin : 3 ≤ p) (simple : ℓ ≤ 1) (charge : e*k ≤ 6*ℓ)
    (integral : e*k%6=0) (logOrder : 3*ℓ+e*k = 3*(e*p)) :
    e=1 ∧ k=6 ∧ p=3 ∧ ℓ=1 := by
  have pos := Nat.mul_pos ep kp
  have ek : e*k=6 := by omega
  have ep' := Nat.mul_le_mul_left e pmin
  have es : e=1 := by omega
  subst e
  omega

/-- Two complementary nonprincipal rectangles contain the six
positive off-diagonal root orders at a permutation. -/
theorem critical_cell_orders {a b c d e f : ℕ}
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d) (ep : 0<e) (fp : 0<f)
    (one : a+b+c≤3) (two : d+e+f≤3) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 := by omega

/-- A mixed footprint pays the two baseline log orders using one
one-pole CM sum with ramification at least two. -/
theorem mixed_charge {K a b r₁ r₂ ram : ℕ} (estimate : K ≤ 18*a+6*b)
    (first : a ≤ r₁+1) (second : b ≤ r₂+1) (two : 2 ≤ ram) :
    K ≤ 18*(r₁+r₂)+12*ram := by omega

/-- The diagonal ordinate read from the two flex jets. -/
theorem diagonal_read {F : Type*} [Field F] {s a b y : F}
    (two : (2:F) ≠ 0) (sn : s ≠ 0) (an : a ≠ 0) (h : (y-s)*a^3+(y+s)*b^3=0) :
    a^3+b^3≠0 ∧ y=s*(a^3-b^3)/(a^3+b^3) := by
  have need : a^3+b^3 ≠ 0 := by
    intro n
    have van : 2*s*a^3 = 0 := by linear_combination (y+s)*n-h
    exact (mul_ne_zero (mul_ne_zero two sn) (pow_ne_zero _ an)) van
  exact ⟨need,(eq_div_iff need).mpr (by linear_combination h)⟩

/-- Comparing the diagonal read on its row and column multiplies the
crossed linear forms, after cubing. -/
theorem crossed_flex_products {F : Type*} [Field F] {s a b c d y : F}
    (yn : y-s ≠ 0) (first : (y-s)*a^3+(y+s)*b^3=0)
    (second : (y-s)*c^3+(y+s)*d^3=0) : (a*d)^3=(c*b)^3 := by
  have e : (y-s)*((a*d)^3-(c*b)^3)=0 := by linear_combination d^3*first-b^3*second
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left yn)

/-- In the split case two diagonal ratios are different, because the
plus forms in nonincident slots cannot coincide. -/
theorem distinct_split_scales {F : Type*} [Field F] {a b c d e K : F}
    (dn : d≠0) (en : e≠0) (ae : a*e=K) (cd : c*d=K) (bc : b≠c) :
    a/d ≠ b/e := by
  intro eq
  have m := (div_eq_div_iff dn en).mp eq
  have z : (b-c)*d=0 := by linear_combination ae-cd-m
  exact bc (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right dn))

/-- Two different scales give private simple zeros in the two cubic
classes of the diagonal pair. The displayed value is their shared
Kummer representative before taking a cube root. -/
theorem private_diagonal_zero {F : Type*} [Field F] {a b : F}
    (an : a≠0) (ab : a≠b) :
    (-1/a) * (a*(-1/a)+1)=0 ∧ (-1/a) * (b*(-1/a)+1)≠0 := by
  constructor
  · field_simp
    ring
  · refine mul_ne_zero (div_ne_zero (by simp) an) ?_
    intro eq
    apply ab
    field_simp at eq
    linear_combination eq

/-- The sum of the three contact budgets, with a bound on the number of
remaining critical contacts, gives a coefficient-independent degree bound. -/
theorem uniform_degree_budget {h d R n K : ℕ}
    (contacts : 12*h*d≤54+810*R+6*n) (torsion : n≤36*K) :
    12*h*d≤54+810*R+216*K := by omega

/-- The good integral model at two is the same rational elliptic curve. -/
theorem model_at_two {R : Type*} [CommRing R] (X Y : R) :
    (8*Y+4)^2-(4*X)^3-16 = 64*(Y^2+Y-X^3) := by ring

/-- The reduction has two affine points and one point at infinity. -/
theorem reduction_two_affine :
    (Finset.univ.filter (fun P : ZMod 2 × ZMod 2 => P.2^2+P.2=P.1^3)).card = 2 := by
  decide +kernel

/-- At the good reduction the tangent has slope X². The ordinate of
its double is Y⁴+1, so negated doubling is fourth-power Frobenius. -/
theorem doubling_y_at_two {F : Type*} [Field F] {X Y : F} (two : (2:F)=0)
    (curve : Y^2+Y=X^3) : X^6+Y+X^3+1=Y^4+1 := by
  rw [show X^6=(X^3)^2 by ring, ←curve]
  linear_combination (Y^3+Y^2+Y)*two

/-- The units of the unramified quadratic ring modulo 2^(n+1) are
all ring elements except the multiples of two. -/
theorem cm_units_at_two (n : ℕ) : (2^(n+1))^2-(2^n)^2 = 3*4^n := by
  have p : (2^n : ℕ)^2 = 4^n := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [pow_succ 2, mul_pow, p]
  omega

/-- Below valuation one third the degree-four term of the formal
doubling series is strictly smaller than every other possible term. -/
theorem doubling_minimum {v : ℚ} (vp : 0 < v) (small : v < 1/3) :
    4*v < 1+v ∧ 4*v < 1+2*v ∧ 4*v < 1+3*v ∧
      (∀ j : ℕ, 4 < j → 4*v < (j:ℚ)*v) := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro j hj
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) vp

/-- At first 2-torsion the linear and degree-four valuations tie. -/
theorem first_torsion_valuation {v : ℚ} (tie : 4*v = 1+v) : v=1/3 := by linarith

/-- Iterating the valuation comparison gives the denominator that
forces the full inertia image. -/
theorem torsion_valuation_denominator (v : ℕ → ℚ) (base : v 0=1/3)
    (step : ∀ n, v n=4*v (n+1)) (n : ℕ) : (3*4^n)*v n=1 := by
  induction n with
  | zero => norm_num [base]
  | succ n ih =>
    calc
      (3*4^(n+1))*v (n+1) = (3*4^n)*(4*v (n+1)) := by ring
      _ = 1 := by rw [←step n,ih]

/-- The inertia action fixes the odd part and translates the full
tuple by a nonzero 2-torsion point. -/
theorem high_two_inertia {A : Type*} [AddCommGroup A] (σ : A →+ A)
    {P₂ P' : A} {n : ℕ} (fix : σ P'=P') (action : σ P₂=(1+2^n:ℕ) • P₂)
    (nonzero : (2^n:ℕ) • P₂ ≠ 0) (killed : (2^(n+1):ℕ) • P₂=0) :
    let T := (2^n:ℕ) • P₂
    σ (P₂+P')=P₂+P'+T ∧ T≠0 ∧ (2:ℕ) • T=0 := by
  dsimp only
  refine ⟨?_,nonzero,?_⟩
  · rw [map_add,fix,action,add_nsmul,one_nsmul]
    abel
  · rw [smul_smul, ←pow_succ']
    exact killed

/-- Frobenius squared acts as [-2] on the odd part and leaves a
translation in the two-torsion group. -/
theorem small_two_frobenius {A : Type*} [AddCommGroup A] (σ : A →+ A)
    {P₂ P' : A} (killed : (2:ℤ) • P₂=0) (frob : σ P'=(-2:ℤ) • P') :
    σ (P₂+P')=(-2:ℤ) • (P₂+P')+σ P₂ ∧ (2:ℤ) • σ P₂=0 := by
  constructor
  · have negKilled : (-2:ℤ) • P₂=0 := by rw [neg_zsmul,killed,neg_zero]
    rw [map_add,frob,smul_add,negKilled,zero_add,add_comm]
  · rw [←map_zsmul,killed,map_zero]

/-- A free involution would give an impossible genus for the quotient
of the genus-four normalization. A degree-four selfmap is also ruled out. -/
theorem genus_four_intersections (g R : ℕ) :
    6+4 ≠ 4*g ∧ 6 ≠ 4*6+R := by omega

/-- The 16 low-primary and 15 high-primary intersections account for
all torsion points of the diagonal pair curve. -/
theorem pair_torsion_cap {small high : ℕ} (frob : small ≤ 2^4*(2^2*18))
    (inertia : high ≤ (2^4-1)*18) : small+high ≤ 1422 := by omega

/-- The explicit torsion cap replaces K in the full boundary budget. -/
theorem numerical_root_degrees {h d R n : ℕ}
    (contacts : 12*h*d≤54+810*R+6*n) (torsion : n≤36*(3*1422)) :
    (h=2 → R≤18 → d≤39003) ∧ (h=3 → R≤54 → d≤26812) ∧
      (h=6 → R≤78 → d≤13676) := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl bound <;> omega

/-- In the degree norm the determinant estimate is now independent
of the large-twist exponent. -/
theorem numerical_relation_bound {h d k : ℕ} (contacts : 3*k ≤ 8*h*d)
    (degree : (h=2 ∧ d≤39003) ∨ (h=3 ∧ d≤26812) ∨ (h=6 ∧ d≤13676)) :
    k ≤ 218816 := by rcases degree with ⟨rfl,hd⟩ | ⟨rfl,hd⟩ | ⟨rfl,hd⟩ <;> omega

/-- Divisibility in the connected subgroup lifts a 6-torsion quotient
class to a 6-torsion representative of the whole translated surface. -/
theorem torsion_representative {G : Type*} [AddCommGroup G] (A : AddSubgroup G) {T : G}
    (target : (6:ℤ) • T ∈ A)
    (divide : ∀ a ∈ A, ∃ b ∈ A, (6:ℤ) • b=a) :
    ∃ T' : G, T-T' ∈ A ∧ (6:ℤ) • T'=0 := by
  obtain ⟨b,hb,eq⟩ := divide _ target
  refine ⟨T-b,?_,?_⟩
  · have e : T-(T-b)=b := by abel
    simpa only [e] using hb
  · rw [smul_sub,eq,sub_self]

#print axioms sparse_heron_zero
#print axioms permutation_support
#print axioms permutation_spread
#print axioms permutation_contact_charge
#print axioms critical_orders
#print axioms critical_cell_orders
#print axioms mixed_charge
#print axioms diagonal_read
#print axioms crossed_flex_products
#print axioms distinct_split_scales
#print axioms private_diagonal_zero
#print axioms uniform_degree_budget
#print axioms model_at_two
#print axioms reduction_two_affine
#print axioms doubling_y_at_two
#print axioms cm_units_at_two
#print axioms doubling_minimum
#print axioms first_torsion_valuation
#print axioms torsion_valuation_denominator
#print axioms high_two_inertia
#print axioms small_two_frobenius
#print axioms genus_four_intersections
#print axioms pair_torsion_cap
#print axioms numerical_root_degrees
#print axioms numerical_relation_bound
#print axioms torsion_representative
end OMA.SemiMagicCubes.WholeSquareHeronBoundaryDegree
