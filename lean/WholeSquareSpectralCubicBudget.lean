import Mathlib

/-! The `p`-adic threshold for a cluster of three cubed scores and
the cubic-class budget of the two physical spectral fractions. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralCubicBudget

private theorem lower_sub {p : ℕ} [Fact p.Prime] {a b : ℚ} {h : ℤ}
    (hn : a-b ≠ 0) (ha : h ≤ padicValRat p a)
    (hb : b=0 ∨ h ≤ padicValRat p b) : h ≤ padicValRat p (a-b) := by
  rcases hb with rfl | hb
  · simpa using ha
  have hl := padicValRat.min_le_padicValRat_add (p := p) (by rwa [← sub_eq_add_neg] :
    a + -b ≠ 0)
  rw [padicValRat.neg, ← sub_eq_add_neg] at hl
  exact (le_min ha hb).trans hl

private theorem exact_sub {p : ℕ} [Fact p.Prime] {a b : ℚ} {h : ℤ}
    (ha : a≠0) (hn : a-b ≠ 0) (small : padicValRat p a < h)
    (hb : b=0 ∨ h ≤ padicValRat p b) : padicValRat p (a-b) = padicValRat p a := by
  rcases hb with rfl | hb
  · simp
  by_cases bz : b=0
  · simp [bz]
  have hd : padicValRat p a < padicValRat p (-b) := by
    rw [padicValRat.neg]
    exact small.trans_le hb
  rw [sub_eq_add_neg]
  exact padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) ha (neg_ne_zero.mpr bz) hd

/-- In the range below three times the cluster depth, the valuation
of the evaluation is a multiple of three. At or above the threshold,
the opposite coordinate is at least as deep as the cluster. -/
theorem evaluation_strata {p : ℕ} [Fact p.Prime] {j s t a b : ℚ} {h : ℤ}
    (hj : j≠0) (hs : s≠0) (unit : padicValRat p s=0)
    (ht : t≠0) (hta : t-a≠0) (htb : t-b≠0)
    (ha : a=0 ∨ h ≤ padicValRat p a) (hb : b=0 ∨ h ≤ padicValRat p b)
    (eval : t*(t-a)*(t-b)=j*s^3) :
    (padicValRat p j < 3*h → padicValRat p j=3*padicValRat p t) ∧
      (3*h ≤ padicValRat p j → h ≤ padicValRat p t) := by
  have e := congrArg (padicValRat p) eval
  rw [padicValRat.mul (mul_ne_zero ht hta) htb, padicValRat.mul ht hta,
    padicValRat.mul hj (pow_ne_zero 3 hs), padicValRat.pow, unit, mul_zero, add_zero] at e
  by_cases less : padicValRat p t < h
  · rw [exact_sub ht hta less ha, exact_sub ht htb less hb] at e
    exact ⟨fun _ => by omega, fun jdeep => by omega⟩
  · have le := le_of_not_gt less
    have la := lower_sub hta le ha
    have lb := lower_sub htb le hb
    exact ⟨fun jsmall => by omega, fun _ => le⟩

/-- On the even tie, when the odd score and its difference to the
isolated even cube are units, the repeated factor gives an even depth. -/
theorem tied_unit_even_depth {p : ℕ} [Fact p.Prime] {j t a s : ℚ}
    (hj : j ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0)
    (tu : padicValRat p t=0) (su : padicValRat p s=0)
    (eval : t*a^2=j*s^3) : 2 ∣ padicValRat p j := by
  have e := congrArg (padicValRat p) eval
  rw [padicValRat.mul ht (pow_ne_zero 2 ha), padicValRat.mul hj (pow_ne_zero 3 hs),
    padicValRat.pow, padicValRat.pow, tu, su, zero_add, mul_zero, add_zero] at e
  exact ⟨padicValRat p a, by norm_num at e; omega⟩

/-- Reduction of a collapsed triple identifies every opposite cube
with its centre. Primitivity makes that centre a unit. -/
theorem collapsed_units {F : Type*} [Field F] {s : Fin 3 → F} {c : F}
    (primitive : c≠0 ∨ ∃ i, s i≠0) (eval : ∀ i, (s i ^ 3-c)^3=0) :
    c≠0 ∧ ∀ i, s i ^ 3=c ∧ s i≠0 := by
  have match_c (i : Fin 3) : s i ^ 3=c := sub_eq_zero.mp <|
    by_contra fun h => (pow_ne_zero 3 h) (eval i)
  have hc : c≠0 := by
    rintro rfl
    rcases primitive with h | ⟨i,hi⟩
    · exact h rfl
    · exact (pow_ne_zero 3 hi) (match_c i)
  exact ⟨hc, fun i => ⟨match_c i, fun hi => hc (by simpa [hi] using (match_c i).symm)⟩⟩

/-- Divide the characteristic evaluation by the cube of the collision
scale. An extra prime factor in the invariant persists in the result. -/
theorem scaled_reduction {p : ℕ} [hp : Fact p.Prime]
    {g : ℕ} {u v w j x : ℤ} (hj : (p : ℤ)^(3*g+1) ∣ j)
    (eval : (p : ℤ)^(3*g)*(u*v*w)=j*x) :
    (u : ZMod p)*(v : ZMod p)*(w : ZMod p)=0 := by
  obtain ⟨r, hr⟩ := hj
  have hp0 : (p : ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  have div : (p : ℤ) ∣ u*v*w := by
    refine ⟨r*x, mul_left_cancel₀ (pow_ne_zero (3*g) hp0) ?_⟩
    rw [eval, hr, pow_succ]
    ring
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (u*v*w) p).2 div
  push_cast at hz
  exact hz

private theorem find_root {F : Type*} [Field F] {b : Fin 3 → F} {x : F}
    (eval : (x-b 0)*(x-b 1)*(x-b 2)=0) : ∃ k, x=b k := by
  rcases mul_eq_zero.mp eval with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, sub_eq_zero.mp h⟩
    · exact ⟨1, sub_eq_zero.mp h⟩
  · exact ⟨2, sub_eq_zero.mp h⟩

theorem same_residue_support {F : Type*} [Field F] {a b : Fin 3 → F}
    (ab : ∀ i, (a i-b 0)*(a i-b 1)*(a i-b 2)=0)
    (ba : ∀ i, (b i-a 0)*(b i-a 1)*(b i-a 2)=0) (x : F) :
    (∃ i, x=a i) ↔ ∃ i, x=b i := by
  constructor
  · rintro ⟨i,rfl⟩
    exact find_root (ab i)
  · rintro ⟨i,rfl⟩
    exact find_root (ba i)

/-- Three distinct reduced coordinates on the reference side force
the opposite coordinates to be distinct when all three evaluations vanish. -/
theorem distinct_reduction {F : Type*} [Field F] {a b : Fin 3 → F}
    (ha : Function.Injective a)
    (eval : ∀ i, (a i-b 0)*(a i-b 1)*(a i-b 2)=0) : Function.Injective b := by
  choose f hf using (fun i => find_root (eval i))
  have fi : Function.Injective f := by
    intro i j e
    apply ha
    rw [hf i, hf j, e]
  have fs : Function.Surjective f := Finite.surjective_of_injective fi
  intro i j h
  obtain ⟨i', rfl⟩ := fs i
  obtain ⟨j', rfl⟩ := fs j
  have e : a i'=a j' := by simpa only [hf] using h
  exact congrArg f (ha e)

theorem reduced_depths {p : ℕ} [hp : Fact p.Prime] (q : ℚ) :
    (padicValInt p q.num : ℤ)=max (padicValRat p q) 0 ∧
    (padicValNat p q.den : ℤ)=max (-padicValRat p q) 0 := by
  by_cases den : p ∣ q.den
  · have num : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have h := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hn) den
      rw [q.reduced.gcd_eq_one] at h
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp h)
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd num]
    omega
  · rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd den]
    omega

theorem card_depth {p : ℕ} [Fact p.Prime] {n d : ℚ} (hn : n≠0) (hd : d≠0) :
    padicValRat p (n/d^2)=padicValRat p n-2*padicValRat p d := by
  rw [padicValRat.div hn (pow_ne_zero 2 hd), padicValRat.pow]
  norm_num

/-- The two common depths use opposite ends of the interval of gap depths. -/
theorem two_common_depths (n g k : ℤ) (hk : 0 ≤ k) :
    min (max (n-2*g) 0) (max (n-2*(g+k)) 0)=max (n-2*(g+k)) 0 ∧
    min (max (2*g-n) 0) (max (2*(g+k)-n) 0)=max (2*g-n) 0 ∧
    max (max (2*g-n) 0) (max (2*(g+k)-n) 0)=max (2*(g+k)-n) 0 := by
  omega

theorem remove_fixed_factor (j c m : ℤ) (hc : 0 ≤ c) :
    max (max (j+c-2*m) 0-c) 0 = max (j-2*m) 0 := by
  omega

/-- The common denominator detects only depths below the cubic threshold,
even when the numerator (4J) contains extra powers at 2. -/
theorem common_denominator_cube {j c g : ℤ} (hc : 0≤c) (hg : 0≤g)
    (shallow : j < 3*g → 3 ∣ j) (den : 0 < max (2*g-(j+c)) 0) : 3 ∣ j := by
  apply shallow
  omega

/-- The cube cut off by the common marked gap causes no loss of cubic
class. The remaining depth splits into a common and a private term. -/
theorem cubic_budget {j g k : ℤ} (hg : 0≤g) (hk : 0≤k)
    (shallow : j<3*g → 3 ∣ j) :
    3 ∣ min j (3*g) ∧
    max (j-3*g) 0 =
      max (max (j-2*(g+k)) 0-g) 0 + min (max (j-3*g) 0) (2*k) := by
  constructor
  · by_cases less : j<3*g
    · rw [min_eq_left less.le]
      exact shallow less
    · rw [min_eq_right (le_of_not_gt less)]
      exact dvd_mul_right 3 g
  · omega

/-- Shallow transfer from a fixed direction, allowing it to be on the
other parity. The opposite differences all have depth at least j/3. -/
theorem shallow_other_side {j g m : ℤ} (hg : 0 ≤ g) (hgm : g ≤ m)
    (transfer : j ≤ 3*g) : max (max (j-2*m) 0-g) 0=0 := by
  omega

theorem fixed_direction_digit {j h g m : ℤ} (hg : 0 ≤ g) (hm : g ≤ m)
    (shallow : j ≤ 3*h → 3 ∣ j ∧ j ≤ 3*g)
    (deep : 3*h < j → g=h ∧ m=h) :
    3 ∣ j-max (max (j-2*m) 0-g) 0 := by
  by_cases bound : j ≤ 3*h
  · obtain ⟨cube, transfer⟩ := shallow bound
    simpa [shallow_other_side hg hm transfer] using cube
  · obtain ⟨rfl,rfl⟩ := deep (by omega)
    have eq : j-max (max (j-2*m) 0-m) 0 = 3*m := by omega
    rw [eq]
    exact dvd_mul_right 3 m

theorem private_barrier_of_unit_data {j g k : ℤ}
    (shallow : j < 3*g → 3 ∣ j)
    (num : max (j-2*(g+k)) 0=0) (den : max (2*(g+k)-j) 0=0)
    (digit : ¬ 3 ∣ j) : j=2*(g+k) ∧ g < 2*k := by
  have eq : j=2*(g+k) := by omega
  refine ⟨eq, ?_⟩
  by_contra! h
  rcases lt_or_eq_of_le (show j ≤ 3*g by omega) with lt | equal
  · exact digit (shallow lt)
  · exact digit (equal ▸ dvd_mul_right 3 g)

def dx {R : Type*} [CommRing R] (T u r v s : R) :=
  T*(u*s+r*v+r*s)+u*(u+r)*s+v*(v+s)*r

def dy {R : Type*} [CommRing R] (T u r v s : R) :=
  T*(u*v+u*s+r*v)+(u+r)*(v+s)*(u+v)

def delta {R : Type*} [CommRing R] (u r v s : R) :=
  u*r*(u+r)*v*s*(v+s)

/-- Positive additive values at simultaneous simple collisions of both axes. -/
theorem saturated_private {R : Type*} [CommRing R] (p : R) :
    dx 1 p 1 (2*p) 2=2+10*p+6*p^2 ∧
    dy 1 p 1 (2*p) 2=p*(10+14*p+6*p^2) ∧
    delta p 1 (2*p) 2=8*p^2*(p+1)^2 := by
  unfold dx dy delta
  constructor
  · ring
  constructor <;> ring

/-- The unmarked gap can vanish modulo a prime while both physical
gaps and the invariant are units. -/
theorem private_third {R : Type*} [CommRing R] (T : R) :
    dx T 1 2 4 5=23*T+87 ∧ dy T 1 2 4 5=17*T+135 ∧
    @delta R _ 1 2 4 5=1080 := by
  unfold dx dy delta
  constructor
  · ring
  constructor <;> ring

#print axioms evaluation_strata
#print axioms tied_unit_even_depth
#print axioms collapsed_units
#print axioms scaled_reduction
#print axioms same_residue_support
#print axioms distinct_reduction
#print axioms reduced_depths
#print axioms card_depth
#print axioms two_common_depths
#print axioms remove_fixed_factor
#print axioms common_denominator_cube
#print axioms cubic_budget
#print axioms shallow_other_side
#print axioms fixed_direction_digit
#print axioms private_barrier_of_unit_data
#print axioms saturated_private
#print axioms private_third

end OMA.SemiMagicCubes.WholeSquareSpectralCubicBudget
