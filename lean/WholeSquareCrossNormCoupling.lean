import WholeSquareNumeratorNormMedian
import WholeSquareQuarticCrossedCredit

/-! A common quadratic phase chart for the two opposite-edge norm pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormCoupling

open ResearchClaims WholeSquarePhasePartition
open scoped BigOperators

def Q {R : Type*} [CommRing R] (x y : R) := x^2+x*y+y^2
def X {R : Type*} [CommRing R] (a b c d : R) := a*d-b*c
def Y {R : Type*} [CommRing R] (a b c d : R) := a*c-b*d
def Z' {R : Type*} [CommRing R] (a b c d : R) := a*b-c*d

theorem norm_identities {R : Type*} [CommRing R] (a b c d : R) :
    X a b c d*Y a b c d=Q a b*(c*d)-Q c d*(a*b) ∧
    X a b c d*Z' a b c d=Q a c*(b*d)-Q b d*(a*c) := by
  constructor <;> simp only [X,Y,Z',Q] <;> ring

theorem cube_identities {R : Type*} [CommRing R] {a b c d : R} (e : a^3+d^3=b^3+c^3) :
    X a b c d*Q (a*d) (b*c)= -(b^3-a^3)*(c^3-a^3) ∧
    Y a b c d*Q (a*c) (b*d)= -(b^3-a^3)*(a^3+d^3) ∧
    Z' a b c d*Q (a*b) (c*d)= -(c^3-a^3)*(a^3+d^3) := by
  unfold X Y Z' Q
  refine ⟨?_,?_,?_⟩
  · linear_combination a^3*e
  · linear_combination -a^3*e
  · linear_combination -a^3*e

theorem fallback_dvd {a b c d u v : ℤ}
    (h₁ : u ∣ Q a b) (h₂ : u ∣ Q c d) (v₁ : v ∣ Q a c) (v₂ : v ∣ Q b d) :
    u*v ∣ X a b c d^2*Y a b c d*Z' a b c d := by
  have H : u ∣ X a b c d*Y a b c d := by
    rw [(norm_identities a b c d).1]
    exact dvd_sub (h₁.mul_right _) (h₂.mul_right _)
  have V : v ∣ X a b c d*Z' a b c d := by
    rw [(norm_identities a b c d).2]
    exact dvd_sub (v₁.mul_right _) (v₂.mul_right _)
  rw [show X a b c d^2*Y a b c d*Z' a b c d =
      (X a b c d*Y a b c d)*(X a b c d*Z' a b c d) by ring]
  exact mul_dvd_mul H V

theorem unit_quad {p : ℕ} [pr : Fact p.Prime] {a b : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (a0 : ¬ (p:ℤ) ∣ a) (same : (p:ℤ) ∣ a-b) :
    ¬ (p:ℤ) ∣ Q a b := by
  intro u
  have vp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr u
  have ab := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr same
  push_cast at ab
  have eq := sub_eq_zero.mp ab
  have au : (a:ZMod p)≠0 := fun h => a0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have tu : (3:ZMod p)≠0 := fun h => three ((ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using h))
  have red : (Q a b:ZMod p)=(3:ZMod p)*(a:ZMod p)^2 := by simp [Q,←eq]; ring
  have z : Q (a:ZMod p) (b:ZMod p)=0 := by
    simpa only [Q,Int.cast_add,Int.cast_mul,Int.cast_pow] using vp
  rw [red] at z
  exact (mul_ne_zero tu (pow_ne_zero _ au)) z

/-- If the common minor is hit, it carries the sum of the two gap
depths, rather than only their maximum or two copies of their minimum. -/
theorem shared_channel {p : ℕ} [pr : Fact p.Prime] {a b c d : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (a0 : ¬ (p:ℤ) ∣ a*d)
    (e : a^3+d^3=b^3+c^3) (hit : (p:ℤ) ∣ X a b c d)
    {r s : ℕ} (H : (p:ℤ)^r ∣ b^3-a^3) (V : (p:ℤ)^s ∣ c^3-a^3) :
    (p:ℤ)^(r+s) ∣ X a b c d := by
  let prime := Nat.prime_iff_prime_int.mp pr.out
  have q0 := unit_quad three a0 (show (p:ℤ) ∣ a*d-b*c from hit)
  have co : IsCoprime ((p:ℤ)^(r+s)) (Q (a*d) (b*c)) :=
    (prime.coprime_iff_not_dvd.mpr q0).pow_left
  apply co.dvd_of_dvd_mul_right
  rw [(cube_identities e).1,pow_add,neg_mul]
  exact dvd_neg.mpr (mul_dvd_mul H V)

/-- The two orientations use one common minor, or one reciprocal
product difference on each axis. -/
theorem unit_channels {p : ℕ} [pr : Fact p.Prime] {a b c d : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (a0 : ¬ (p:ℤ) ∣ a*d)
    (e : a^3+d^3=b^3+c^3) {r s : ℕ}
    (h₁ : (p:ℤ)^r ∣ Q a b) (h₂ : (p:ℤ)^r ∣ Q c d)
    (v₁ : (p:ℤ)^s ∣ Q a c) (v₂ : (p:ℤ)^s ∣ Q b d) :
    ((p:ℤ) ∣ X a b c d ∧ (p:ℤ)^(r+s) ∣ X a b c d) ∨
    (¬ (p:ℤ) ∣ X a b c d ∧ (p:ℤ)^r ∣ Y a b c d ∧ (p:ℤ)^s ∣ Z' a b c d) := by
  by_cases hit : (p:ℤ) ∣ X a b c d
  · left
    refine ⟨hit,shared_channel three a0 e hit ?_ ?_⟩
    · rw [show b^3-a^3=Q a b*(b-a) by unfold Q; ring]
      exact h₁.mul_right _
    · rw [show c^3-a^3=Q a c*(c-a) by unfold Q; ring]
      exact v₁.mul_right _
  · right
    let prime := Nat.prime_iff_prime_int.mp pr.out
    have co := prime.coprime_iff_not_dvd.mpr hit
    refine ⟨hit,?_,?_⟩
    · apply (co.pow_left (m:=r)).dvd_of_dvd_mul_left
      rw [(norm_identities a b c d).1]
      exact dvd_sub (h₁.mul_right _) (h₂.mul_right _)
    · apply (co.pow_left (m:=s)).dvd_of_dvd_mul_left
      rw [(norm_identities a b c d).2]
      exact dvd_sub (v₁.mul_right _) (v₂.mul_right _)

theorem unit_budget {p : ℕ} [pr : Fact p.Prime] {a b c d : ℤ}
    (three : ¬ (p:ℤ) ∣ 3) (a0 : ¬ (p:ℤ) ∣ a*d)
    (e : a^3+d^3=b^3+c^3) {r s : ℕ}
    (h₁ : (p:ℤ)^r ∣ Q a b) (h₂ : (p:ℤ)^r ∣ Q c d)
    (v₁ : (p:ℤ)^s ∣ Q a c) (v₂ : (p:ℤ)^s ∣ Q b d) :
    (p:ℤ)^(r+s) ∣ X a b c d*Y a b c d*Z' a b c d := by
  rcases unit_channels three a0 e h₁ h₂ v₁ v₂ with ⟨_,h⟩ | ⟨_,h,v⟩
  · exact (h.mul_right _).mul_right _
  · rw [pow_add,mul_assoc]
    exact (mul_dvd_mul h v).mul_left _

private abbrev I := Fin 3
private abbrev Pair := I×I

private def boxFn {R : Type} (g : Grid R) (F : R→R→R→R→R) (z : Pair) : R :=
  F (g (SixGapSharpness.indexPair z.1).1 (SixGapSharpness.indexPair z.2).1)
    (g (SixGapSharpness.indexPair z.1).1 (SixGapSharpness.indexPair z.2).2)
    (g (SixGapSharpness.indexPair z.1).2 (SixGapSharpness.indexPair z.2).1)
    (g (SixGapSharpness.indexPair z.1).2 (SixGapSharpness.indexPair z.2).2)

def rectangleBudget (g : Grid ℤ) (e : ℕ) :=
  ∏ z : Pair, ((boxFn g X z)^e * boxFn g Y z * boxFn g Z' z)

def lineDepth (g : Grid ℤ) (p : ℕ) :=
  (∑ i, padicValInt p (n g i:ℤ)) + ∑ j, padicValInt p (n (SixGaps.transpose g) j:ℤ)

private theorem norm_depth_dvd {g : Grid ℤ} (_hg : SortedRootGrid g)
    (p : ℕ) [Fact p.Prime] (i j : I) :
    (p:ℤ)^padicValInt p (n g i:ℤ) ∣ (q g i j:ℤ) := by
  apply (padicValInt_dvd _).trans
  have h : n g i ∣ q g i j := by
    unfold n gcdThree
    fin_cases j
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  exact_mod_cast h

private theorem rectangle_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    (p : ℕ) [pr : Fact p.Prime] (a : Pair) :
    let V := padicValInt p (n g a.1:ℤ)
    let H := padicValInt p (n (SixGaps.transpose g) a.2:ℤ)
    ((p:ℤ)^(H+V) ∣ (boxFn g X a)^2*boxFn g Y a*boxFn g Z' a) ∧
    ((¬ (p:ℤ) ∣ 3) → (∀ i j, ¬ (p:ℤ) ∣ g i j) →
      (p:ℤ)^(H+V) ∣ boxFn g X a*boxFn g Y a*boxFn g Z' a) := by
  dsimp only
  let x := SixGapSharpness.indexPair a.1
  let y := SixGapSharpness.indexPair a.2
  have ht := AxialSearch.transpose_grid hg
  have h₁ := norm_depth_dvd ht p a.2 x.1
  have h₂ := norm_depth_dvd ht p a.2 x.2
  have v₁ := norm_depth_dvd hg p a.1 y.1
  have v₂ := norm_depth_dvd hg p a.1 y.2
  rw [q_cast ht] at h₁ h₂
  rw [q_cast hg] at v₁ v₂
  change _ ∣ Q (g x.1 y.1) (g x.1 y.2) at h₁
  change _ ∣ Q (g x.2 y.1) (g x.2 y.2) at h₂
  change _ ∣ Q (g x.1 y.1) (g x.2 y.1) at v₁
  change _ ∣ Q (g x.1 y.2) (g x.2 y.2) at v₂
  constructor
  · rw [pow_add]
    exact fallback_dvd h₁ h₂ v₁ v₂
  · intro three unit
    have pn := Nat.prime_iff_prime_int.mp pr.out
    have ud := pn.not_dvd_mul (unit x.1 y.1) (unit x.2 y.2)
    have e : g x.1 y.1 ^ 3+g x.2 y.2 ^ 3=g x.1 y.2 ^ 3+g x.2 y.1 ^ 3 := by
      simpa only [add_comm (g x.2 y.1 ^ 3)] using AxialSearch.rectangle hg x.1 x.2 y.1 y.2
    exact unit_budget three ud e h₁ h₂ v₁ v₂

private theorem exponent_sum (g : Grid ℤ) (p : ℕ) :
    (∑ a : Pair, (padicValInt p (n (SixGaps.transpose g) a.2:ℤ)+padicValInt p (n g a.1:ℤ))) =
      3*lineDepth g p := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, lineDepth]
  ring

/-- All nine rectangles contribute on one common phase chart at each
prime. The nonunit fallback works without restrictions on the prime. -/
theorem all_rectangle_budget {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    ((p:ℤ)^(3*lineDepth g p) ∣ rectangleBudget g 2) ∧
    ((¬ (p:ℤ) ∣ 3) → (∀ i j, ¬ (p:ℤ) ∣ g i j) →
      (p:ℤ)^(3*lineDepth g p) ∣ rectangleBudget g 1) := by
  rw [←exponent_sum,←Finset.prod_pow_eq_pow_sum]
  unfold rectangleBudget
  refine ⟨Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => (rectangle_depth hg p a).1),?_⟩
  intro three unit
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => by
    simpa only [pow_one] using (rectangle_depth hg p a).2 three unit)

theorem simultaneous_budget {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset ℕ)
    (pr : ∀ p ∈ T, p.Prime) (three : ∀ p ∈ T, ¬ (p:ℤ) ∣ 3)
    (unit : ∀ p ∈ T, ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    (∏ p ∈ T,(p:ℤ)^(3*lineDepth g p)) ∣ rectangleBudget g 1 := by
  apply DeterminantCredit.combine_primes _ pr
  intro p hp
  let _ : Fact p.Prime := ⟨pr p hp⟩
  exact (all_rectangle_budget hg p).2 (three p hp) (unit p hp)

#print axioms norm_identities
#print axioms cube_identities
#print axioms shared_channel
#print axioms unit_channels
#print axioms unit_budget
#print axioms all_rectangle_budget
#print axioms simultaneous_budget

end OMA.SemiMagicCubes.WholeSquareCrossNormCoupling
