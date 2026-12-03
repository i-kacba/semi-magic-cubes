import RectangleQuotientRankFactorization
import WholeSquareSplitGaugeInterpolation
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The exact minimum of a split Eisenstein congruence lattice. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitIdealHeight

open RectangleQuotientRankDual RectangleQuotientRankFactorization NumberField
open scoped BigOperators

theorem norm_pos {x : ℤ × ℤ} (hx : x ≠ (0,0)) : 0 < znorm x := by
  have h : 0 ≤ znorm x := by
    unfold znorm
    nlinarith only [sq_nonneg (2*x.1-x.2),sq_nonneg x.2]
  exact lt_of_le_of_ne h (fun hz => hx (znorm_eq_zero hz.symm))

theorem modulus_dvd_norm {P : ℕ} {u : ZMod P} (hu : u^2+u+1 = 0)
    {x : ℤ × ℤ} (hx : ev u x = 0) : (P : ℤ) ∣ znorm x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [← ev_norm hu,hx,zero_mul]

private theorem ev_add_pair {R : Type*} [CommRing R] (z : R) (x y : ℤ × ℤ) :
    ev z (x.1+y.1,x.2+y.2) = ev z x+ev z y := by
  simp only [ev,Int.cast_add]
  ring

section Cyclotomic

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation3 "η" => hζ.toInteger

include hζ in
private theorem exists_exact_norm_aux {P : ℕ} (hP : 0 < P) (u : ZMod P)
    (hu : u^2+u+1 = 0) : ∃ x : ℤ × ℤ, ev u x = 0 ∧ znorm x = P := by
  let : NeZero P := ⟨hP.ne'⟩
  let a : ℤ × ℤ := (P,0)
  let b : ℤ × ℤ := (-(u.val : ℤ),1)
  let I : Ideal (𝓞 K) := Ideal.span {ev η a, ev η b}
  have ua : ev u a = 0 := by simp [a,ev]
  have ub : ev u b = 0 := by simp [b,ev]
  have mem (x : ℤ × ℤ) (hx : ev η x ∈ I) : ev u x = 0 := by
    obtain ⟨v,w,h⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨v',rfl⟩ := ev_surj hζ v
    obtain ⟨w',rfl⟩ := ev_surj hζ w
    let c := zmul v' a
    let d := zmul w' b
    have eq : (c.1+d.1,c.2+d.2) = x := ev_inj hζ (by
      rw [ev_add_pair,show c = zmul v' a from rfl,show d = zmul w' b from rfl,
        ev_zmul (eta_rel hζ),ev_zmul (eta_rel hζ)]
      exact h)
    rw [← eq,ev_add_pair,show c = zmul v' a from rfl,show d = zmul w' b from rfl,
      ev_zmul hu,ev_zmul hu,ua,ub,mul_zero,mul_zero,add_zero]
  let d : 𝓞 K := Submodule.IsPrincipal.generator I
  obtain ⟨x,hx⟩ := ev_surj hζ d
  have ux : ev u x = 0 := mem x (hx.symm ▸ Submodule.IsPrincipal.generator_mem I)
  have am : ev η a ∈ I := Ideal.subset_span (by simp)
  have bm : ev η b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨y,hy⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp am
  obtain ⟨z,hz⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp bm
  obtain ⟨y',rfl⟩ := ev_surj hζ y
  obtain ⟨z',rfl⟩ := ev_surj hζ z
  have ya : zmul x y' = a := ev_inj hζ (by rw [ev_zmul (eta_rel hζ),hx]; exact hy.symm)
  have zb : zmul x z' = b := ev_inj hζ (by rw [ev_zmul (eta_rel hζ),hx]; exact hz.symm)
  have wedge : (zmul x y').1*(zmul x z').2-(zmul x y').2*(zmul x z').1 =
      znorm x*(y'.1*z'.2-y'.2*z'.1) := by
    simp only [zmul,znorm]
    ring
  have nd : znorm x ∣ (P : ℤ) := by
    refine ⟨y'.1*z'.2-y'.2*z'.1,?_⟩
    rw [ya,zb] at wedge
    simpa [a,b] using wedge
  have hp : (0 : ℤ) < P := by exact_mod_cast hP
  have xn : x ≠ (0,0) := by
    intro eq
    rw [eq,show znorm (0,0) = 0 by decide,zero_dvd_iff] at nd
    exact hp.ne' nd
  exact ⟨x,ux,le_antisymm (Int.le_of_dvd hp nd)
    (Int.le_of_dvd (norm_pos xn) (modulus_dvd_norm hu ux))⟩

end Cyclotomic

set_option backward.isDefEq.respectTransparency false in
/-- Every choice of conjugate orientations gives the same minimum norm.
The generator is obtained from the congruence, independently of any grid. -/
theorem exact_norm_minimum {P : ℕ} (hP : 0 < P) (u : ZMod P)
    (hu : u^2+u+1 = 0) :
    (∃ x : ℤ × ℤ, ev u x = 0 ∧ znorm x = P) ∧
      ∀ x : ℤ × ℤ, x ≠ (0,0) → ev u x = 0 → (P : ℤ) ≤ znorm x := by
  refine ⟨exists_exact_norm_aux
    (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hP u hu,?_⟩
  exact fun x hx h => Int.le_of_dvd (norm_pos hx) (modulus_dvd_norm hu h)

theorem norm_le_of_coordinates {x : ℤ × ℤ} {H : ℤ}
    (ha : |x.1| ≤ H) (hb : |x.2| ≤ H) : znorm x ≤ 3*H^2 := by
  have h0 := (abs_nonneg x.1).trans ha
  have a2 := pow_le_pow_left₀ (abs_nonneg x.1) ha 2
  have b2 := pow_le_pow_left₀ (abs_nonneg x.2) hb 2
  have ab := mul_le_mul ha hb (abs_nonneg x.2) h0
  rw [sq_abs] at a2 b2
  rw [← abs_mul] at ab
  have hprod : -(x.1*x.2) ≤ H^2 := by
    rw [pow_two]
    exact (neg_le_abs _).trans ab
  unfold znorm
  linarith only [a2,b2,hprod]

/-- A bound on a nonzero pair of grid-derived coordinates would give the
desired bound on the selected split part. -/
theorem cap_of_coordinate_height {P : ℕ} {u : ZMod P} (hu : u^2+u+1 = 0)
    {x : ℤ × ℤ} (hx : x ≠ (0,0)) (hr : ev u x = 0) {H C Z : ℤ}
    (ha : |x.1| ≤ H) (hb : |x.2| ≤ H) (cap : H^4 ≤ C*Z^7) :
    (P : ℤ)^2 ≤ 9*C*Z^7 := by
  have h := (Int.le_of_dvd (norm_pos hx) (modulus_dvd_norm hu hr)).trans
    (norm_le_of_coordinates ha hb)
  calc
    _ ≤ (3*H^2)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 9*H^4 := by ring
    _ ≤ _ := by linarith only [cap]

theorem split_root_power {p : ℕ} (hp : p.Prime) (hs : p % 3 = 1) (n : ℕ) :
    ∃ u : ZMod (p^n), u^2+u+1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  cases n with
  | zero =>
    rw [pow_zero]
    exact ⟨0,Subsingleton.elim _ _⟩
  | succ n =>
    have card : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 card
    have uv : (v : ZMod p)^3 = 1 := by
      have h := pow_orderOf_eq_one v
      rw [hv] at h
      simpa using congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) h
    have v1 : (v : ZMod p) ≠ 1 := by
      intro e
      have eq : v = 1 := Units.ext e
      simp [eq] at hv
    obtain ⟨a,ha,da⟩ := WholeSquareSplitGauge.lift_root_of_unity uv n
    have nd : ¬ (p : ℤ) ∣ a-1 := by
      intro d
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
      push_cast at e
      exact v1 (sub_eq_zero.mp (ha ▸ e))
    have q : (p : ℤ)^(n+1) ∣ a^2+a+1 := by
      apply (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr nd).pow_left).dvd_of_dvd_mul_right
      rw [show (a^2+a+1)*(a-1)=a^3-1 by ring]
      exact da
    refine ⟨(a : ZMod (p^(n+1))),?_⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+a+1) (p^(n+1))).mpr (by exact_mod_cast q)
    push_cast at h
    exact h

theorem split_root_product (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1) :
    ∃ u : ZMod (∏ p ∈ S, p^(e p)), u^2+u+1 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨0,Subsingleton.elim _ _⟩
  | @insert p S hn ih =>
    have pp := hp p (Finset.mem_insert_self _ _)
    obtain ⟨a,ha⟩ := split_root_power pp (hs p (Finset.mem_insert_self _ _)) (e p)
    obtain ⟨b,hb⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
      (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hn]
    have co : (p^(e p)).Coprime (∏ q ∈ S, q^(e q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes pp (hp q (Finset.mem_insert_of_mem hq))).mpr
        (fun h => hn (h ▸ hq))).pow _ _
    let iso := ZMod.chineseRemainder co
    refine ⟨iso.symm (a,b),iso.injective ?_⟩
    simp only [map_add,map_pow,map_one,map_zero,iso.apply_symm_apply]
    exact Prod.ext ha hb

#print axioms exact_norm_minimum
#print axioms split_root_product
#print axioms cap_of_coordinate_height

end OMA.SemiMagicCubes.WholeSquareSplitIdealHeight
