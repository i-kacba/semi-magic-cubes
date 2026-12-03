import WholeSquareCornerRatioGrid
import WholeSquareCornerRatioPower

/-! A mixed cube class on a second rectangle of a fixed corner. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerMixedClass

open ResearchClaims WholeSquareCornerRatioLine WholeSquareCornerRatioPower
open WholeSquareCornerRatioGrid WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalFibres (FibreFinite ordered_rectangle)
open WholeSquareNineCornerCharts (left right)

def HasClass (d x : ℚ) : Prop := ∃ z : ℚ, x=d*z^3

theorem class_neg (d x : ℚ) : HasClass d (-x) ↔ HasClass d x := by
  constructor <;> rintro ⟨z,h⟩ <;> refine ⟨-z,?_⟩ <;> linear_combination -h

theorem class_mul_cube (d x a : ℚ) (a0 : a≠0) : HasClass d (a^3*x) ↔ HasClass d x := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z/a,?_⟩
    rw [div_pow]
    field_simp [a0]
    linear_combination h
  · rintro ⟨z,h⟩
    refine ⟨a*z,?_⟩
    rw [h]
    ring

theorem class_cancel_fixed {d k x : ℚ} (kn : k≠0) (h : HasClass d (k*x)) :
    HasClass (d/k) x := by
  obtain ⟨z,e⟩ := h
  refine ⟨z,?_⟩
  field_simp [kn]
  linear_combination e

theorem side_start_finite (fg : GenusTwoFinite) {H B d : ℚ}
    (hp : 0<H) (bp : 0<B) (dn : d≠0) :
    {X : ℚ | (∃ x : ℚ, x^3=X) ∧ (∃ y : ℚ, y^3=X+H) ∧ HasClass d (X-B)}.Finite := by
  have n : (1/d^2:ℚ)≠0 := div_ne_zero one_ne_zero (pow_ne_zero _ dn)
  apply (fg (1/d^2) 0 (-H) B n (by linarith) (by linarith) (by linarith)).subset
  rintro X ⟨⟨x,hx⟩,⟨y,hy⟩,z,hz⟩
  refine ⟨x*y*z^2,?_⟩
  have eq : z^3=(X-B)/d := (eq_div_iff dn).2 (by linear_combination -hz)
  rw [mul_pow,mul_pow,pow_right_comm z 2 3,hx,hy,eq,div_pow]
  ring

theorem finite_x_class (fg : GenusTwoFinite) {A H V B d : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) (bp : 0<B) (dn : d≠0) :
    {p ∈ completions A H V | HasClass d (p.1-B)}.Finite := by
  apply (finite_completions_x fg ap hp vp (side_start_finite fg hp bp dn)).subset
  rintro p ⟨h,c⟩
  exact ⟨h,h.2 0,h.2 1,c⟩

theorem finite_u_class (fg : GenusTwoFinite) {A H V B d : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) (bp : 0<B) (dn : d≠0) :
    {p ∈ completions A H V | HasClass d (p.2-B)}.Finite := by
  apply (finite_completions_u fg ap hp vp (side_start_finite fg vp bp dn)).subset
  rintro p ⟨h,c⟩
  exact ⟨h,h.2 2,h.2 3,c⟩

def rowGap (A V X : ℚ) (i : I) := (![X-(A+V),X-A,V] : I → ℚ) i
def colGap (A H U : ℚ) (j : I) := (![U-(A+H),U-A,H] : I → ℚ) j
def mixed (A H V : ℚ) (p : ℚ×ℚ) (i j : I) :=
  rowGap A V p.1 i * colGap A H p.2 j

def SharesOne (i j : I) : Prop := (i≠2 ∧ j=2) ∨ (i=2 ∧ j≠2)

theorem finite_shared_completions (fg : GenusTwoFinite) {A H V d : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) (dn : d≠0)
    {i j : I} (shared : SharesOne i j) :
    {p ∈ completions A H V | HasClass d (mixed A H V p i j)}.Finite := by
  rcases shared with ⟨hi,rfl⟩|⟨rfl,hj⟩
  · have one (B : ℚ) (bp : 0<B) :
        {p ∈ completions A H V | HasClass d ((p.1-B)*H)}.Finite := by
      apply (finite_x_class fg ap hp vp bp (div_ne_zero dn hp.ne')).subset
      rintro p ⟨h,c⟩
      exact ⟨h,class_cancel_fixed hp.ne' (by rwa [mul_comm])⟩
    fin_cases i
    · exact one (A+V) (add_pos ap vp)
    · exact one A ap
    · contradiction
  · have one (B : ℚ) (bp : 0<B) :
        {p ∈ completions A H V | HasClass d (V*(p.2-B))}.Finite := by
      apply (finite_u_class fg ap hp vp bp (div_ne_zero dn vp.ne')).subset
      rintro p ⟨h,c⟩
      exact ⟨h,class_cancel_fixed vp.ne' c⟩
    fin_cases j
    · exact one (A+H) (add_pos ap hp)
    · exact one A ap
    · contradiction

/-- If the left factor runs over finitely many cube classes then the
mixed equation needs no extra restriction for the finite-grid transfer. -/
theorem finite_disjoint_of_left_classes (fg : GenusTwoFinite) {A H V d : ℚ}
    (ap : 0<A) (hp : 0<H) (vp : 0<V) {i j : I} (hi : i≠2)
    {S : Set ℚ} (fs : S.Finite) (sn : ∀ s ∈ S, s≠0) :
    {p ∈ completions A H V | HasClass d (mixed A H V p i j) ∧
      ∃ s ∈ S, HasClass s (rowGap A V p.1 i)}.Finite := by
  have one (s : ℚ) (sz : s≠0) :
      {p ∈ completions A H V | HasClass s (rowGap A V p.1 i)}.Finite := by
    fin_cases i
    · exact finite_x_class fg ap hp vp (add_pos ap vp) sz
    · exact finite_x_class fg ap hp vp ap sz
    · contradiction
  apply (fs.biUnion (t:=fun s => {p ∈ completions A H V | HasClass s (rowGap A V p.1 i)})
    (fun s hs => one s (sn s hs))).subset
  rintro p ⟨hc,_,s,hs,c⟩
  exact Set.mem_iUnion₂.mpr ⟨s,hs,hc,c⟩

/-- The two new gap factors and the ninth value have the stated
elementary symmetric expressions for every anchor choice. -/
theorem cross_equations {A H V X U d z w : ℚ} (i j : I) (hi : i≠2) (hj : j≠2)
    (mixedEq : mixed A H V (X,U) i j=d*z^3) (ninth : w^3=X+U-A) :
    let B := (![A+V,A,0] : I → ℚ) i
    let C := (![A+H,A,0] : I → ℚ) j
    let K := B+C-A
    (X-B)*(U-C)=d*z^3 ∧ (X-B)+(U-C)=w^3-K ∧
      (X-B-(U-C))^2=(w^3-K)^2-4*d*z^3 := by
  dsimp only
  let B := (![A+V,A,0] : I → ℚ) i
  let C := (![A+H,A,0] : I → ℚ) j
  have p : (X-B)*(U-C)=d*z^3 := by
    fin_cases i <;> fin_cases j <;> first | exact mixedEq | contradiction
  have s : (X-B)+(U-C)=w^3-(B+C-A) := by linear_combination -ninth
  refine ⟨p,s,?_⟩
  change _=(w^3-(B+C-A))^2-4*d*z^3
  rw [←s,mul_assoc 4 d,←p]
  ring

theorem mixed_valuation {p : ℕ} [Fact p.Prime] {a b d : ℚ}
    (an : a≠0) (bn : b≠0) (dn : d≠0) (h : HasClass d (a*b)) :
    (padicValRat p a : ZMod 3)+(padicValRat p b : ZMod 3) =
      (padicValRat p d : ZMod 3) := by
  obtain ⟨z,e⟩ := h
  have z0 : z≠0 := by
    rintro rfl
    exact mul_ne_zero an bn (by simpa using e)
  rw [←Int.cast_add,←padicValRat.mul an bn,e,
    padicValRat.mul dn (pow_ne_zero _ z0),padicValRat.pow]
  push_cast
  rw [show (3:ZMod 3)=0 by decide,zero_mul,add_zero]

/-- Outside the primes of the prescribed class every nonzero
factor residue is canceled by the residue of the other factor. -/
theorem mixed_bad_prime {p : ℕ} [Fact p.Prime] {a b d : ℚ}
    (an : a≠0) (bn : b≠0) (dn : d≠0) (h : HasClass d (a*b))
    (un : (padicValRat p d : ZMod 3)=0) :
    (padicValRat p a : ZMod 3)=-(padicValRat p b : ZMod 3) := by
  have e := (mixed_valuation (p:=p) an bn dn h).trans un
  linear_combination e

/-- At a good prime a nonzero cube-class residue in a difference
from a fixed unit cube can arise only through positive cancellation. -/
theorem bad_factor_at_unit {p : ℕ} [Fact p.Prime] {x B : ℚ}
    (xn : x≠0) (Bn : B≠0) (Bv : padicValRat p B=0) (tn : x^3-B≠0)
    (bad : (padicValRat p (x^3-B):ZMod 3)≠0) :
    padicValRat p x=0 ∧ 0<padicValRat p (x^3-B) := by
  have pv : padicValRat p (x^3) = 3*padicValRat p x := by rw [padicValRat.pow]; norm_num
  have bv : padicValRat p (-B)=0 := by rw [padicValRat.neg,Bv]
  have t0 : x^3+(-B)≠0 := by rwa [←sub_eq_add_neg]
  have vx : padicValRat p x=0 := by
    by_contra v
    have diff : padicValRat p (x^3)≠padicValRat p (-B) := by
      rw [pv,bv]
      exact mul_ne_zero (by decide) v
    have e := padicValRat.add_eq_min (p:=p) t0 (pow_ne_zero _ xn) (neg_ne_zero.mpr Bn) diff
    rw [←sub_eq_add_neg,pv,bv] at e
    rcases lt_or_gt_of_ne v with neg|pos
    · rw [min_eq_left (by omega)] at e
      apply bad
      rw [e,Int.cast_mul]
      norm_num only [Int.cast_ofNat]
      rw [show (3:ZMod 3)=0 by decide,zero_mul]
    · rw [min_eq_right (by omega)] at e
      exact bad (by rw [e,Int.cast_zero])
  have le := padicValRat.min_le_padicValRat_add (p:=p) t0
  rw [←sub_eq_add_neg,pv,bv,vx,mul_zero,min_self] at le
  exact ⟨vx,lt_of_le_of_ne le (fun h => bad (by rw [←h,Int.cast_zero]))⟩

private theorem unit_add_small {p : ℕ} [Fact p.Prime] {B t : ℚ}
    (Bn : B≠0) (Bv : padicValRat p B=0) (tp : 0<padicValRat p t) :
    padicValRat p (B+t)=0 := by
  have bn : B+t≠0 := by
    intro e
    have h : t=-B := by linarith
    rw [h,padicValRat.neg,Bv] at tp
    exact (lt_irrefl _ tp)
  have tn : t≠0 := by rintro rfl; simp at tp
  exact (padicValRat.add_eq_of_lt bn Bn tn (Bv ▸ tp)).trans Bv

/-- At a fresh cancellation prime all five exterior values, including the
ninth, are units when their fixed corner seeds are units. -/
theorem exterior_units_at_cancellation {p : ℕ} [Fact p.Prime] {A H V B C t u : ℚ}
    (seeds : ∀ b ∈ ({B,B+H,C,C+V,B+C-A} : Finset ℚ), b≠0 ∧ padicValRat p b=0)
    (tp : 0<padicValRat p t) (up : 0<padicValRat p u) :
    ∀ j, padicValRat p (values A H V (B+t) (C+u) j)=0 := by
  have val {b : ℚ} (h : b ∈ ({B,B+H,C,C+V,B+C-A} : Finset ℚ)) {v : ℚ}
      (vp : 0<padicValRat p v) : padicValRat p (b+v)=0 :=
    unit_add_small (seeds b h).1 (seeds b h).2 vp
  intro j
  fin_cases j
  · exact val (by simp) tp
  · change padicValRat p (B+t+H)=0
    rw [show B+t+H=B+H+t by ring]
    exact val (by simp) tp
  · exact val (by simp) up
  · change padicValRat p (C+u+V)=0
    rw [show C+u+V=C+V+u by ring]
    exact val (by simp) up
  · change padicValRat p (B+t+(C+u)-A)=0
    rw [show B+t+(C+u)-A=B+C-A+(t+u) by ring]
    by_cases h : t+u=0
    · rw [h,add_zero]
      exact (seeds _ (by simp)).2
    · have h' := padicValRat.min_le_padicValRat_add (p:=p) h
      exact val (by simp) ((lt_min tp up).trans_le h')

/-- Away from the prescribed and seed primes, the cube-class residue of
the common numerator gcd detects exactly the unresolved cancellation. -/
theorem common_numerator_residue {p : ℕ} [Fact p.Prime] {x y B C d : ℚ}
    (xn : x≠0) (yn : y≠0) (Bn : B≠0) (Cn : C≠0)
    (Bv : padicValRat p B=0) (Cv : padicValRat p C=0)
    (tn : x^3-B≠0) (un : y^3-C≠0) (dn : d≠0)
    (h : HasClass d ((x^3-B)*(y^3-C))) (dv : (padicValRat p d : ZMod 3)=0) :
    let a := padicValRat p (x^3-B)
    let b := padicValRat p (y^3-C)
    (a:ZMod 3)≠0 ↔ (↑(max 0 (min a b)) : ZMod 3)≠0 := by
  dsimp only
  let a := padicValRat p (x^3-B)
  let b := padicValRat p (y^3-C)
  have e : (a:ZMod 3)=-(b:ZMod 3) := mixed_bad_prime tn un dn h dv
  have same : (a:ZMod 3)≠0 ↔ (b:ZMod 3)≠0 := by rw [e,neg_ne_zero]
  change (a:ZMod 3)≠0 ↔ (↑(max 0 (min a b)) : ZMod 3)≠0
  constructor
  · intro az
    have bz := same.mp az
    have ap : 0<a := (bad_factor_at_unit xn Bn Bv tn az).2
    have bp : 0<b := (bad_factor_at_unit yn Cn Cv un bz).2
    rw [max_eq_right (le_min ap.le bp.le)]
    rcases le_total a b with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · intro excluded az
    have bz : (b:ZMod 3)=0 := by simpa [az] using e.symm
    have pick : max 0 (min a b)=0 ∨ max 0 (min a b)=a ∨ max 0 (min a b)=b := by omega
    rcases pick with z|z|z
    · exact excluded (by rw [z,Int.cast_zero])
    · exact excluded (by simpa only [z] using az)
    · exact excluded (by simpa only [z] using bz)

#print axioms class_neg
#print axioms class_mul_cube
#print axioms side_start_finite
#print axioms finite_shared_completions
#print axioms finite_disjoint_of_left_classes
#print axioms cross_equations
#print axioms mixed_valuation
#print axioms mixed_bad_prime
#print axioms bad_factor_at_unit
#print axioms exterior_units_at_cancellation
#print axioms common_numerator_residue

end OMA.SemiMagicCubes.WholeSquareCornerMixedClass
