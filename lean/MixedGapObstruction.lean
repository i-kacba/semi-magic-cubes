import CubeRectangle
import EdgeProductGluing
import AxialGapSearch

/-! Gap-only exclusions for integral translates using a common inert prime. -/

namespace OMA.SemiMagicCubes.MixedGapObstruction

def quad (x y : ℤ) := x^2+x*y+y^2

/-- The product of two perpendicular cube gaps factors through the mixed root difference. -/
theorem norm_identity {a b c d : ℤ} (cube : a^3+d^3=b^3+c^3) :
    (b+c-a-d)*(quad a b*quad a c*quad (b+c-a) d) =
      (b^3-a^3)*(c^3-a^3)*(3*(b+c)) := by
  have mixed : (b+c-a-d)*quad (b+c-a) d = 3*(b-a)*(c-a)*(b+c) := by
    unfold quad; linear_combination -cube
  unfold quad at *
  linear_combination (a^2+a*b+b^2)*(a^2+a*c+c^2)*mixed

private theorem coprime_quad {p : ℕ} [hp : Fact p.Prime] (hi : p%3=2)
    {x y : ℤ} (h : ¬ (p:ℤ) ∣ x ∨ ¬ (p:ℤ) ∣ y) : IsCoprime (p:ℤ) (quad x y) := by
  apply (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
  intro hd
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (quad x y) p).mpr hd
  unfold quad at e
  push_cast at e
  obtain ⟨hx,hy⟩ := EdgeGluing.inert_quadratic_residue hi e
  exact h.elim (fun n => n ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx))
    (fun n => n ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy))

/-- At an inert prime where the two opposite corners are units, the mixed difference
takes the full product of prime powers present in the perpendicular cube gaps. -/
theorem mixed_dvd {p : ℕ} [Fact p.Prime] (hi : p%3=2)
    {a b c d : ℤ} (cube : a^3+d^3=b^3+c^3) (ha : ¬ (p:ℤ) ∣ a) (hd : ¬ (p:ℤ) ∣ d)
    {h v : ℕ} (hor : (p:ℤ)^h ∣ b^3-a^3) (ver : (p:ℤ)^v ∣ c^3-a^3) :
    (p:ℤ)^(h+v) ∣ b+c-a-d := by
  have cp := ((coprime_quad hi (Or.inl ha) (y:=b)).mul_right
    (coprime_quad hi (Or.inl ha) (y:=c))).mul_right
      (coprime_quad hi (Or.inr hd) (x:=b+c-a))
  apply cp.pow_left.dvd_of_dvd_mul_right
  rw [norm_identity cube,pow_add]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hor ver) _

private theorem unit_corners {p : ℕ} [hp : Fact p.Prime] {a b c d : ℤ}
    (cube : a^3+d^3=b^3+c^3) (hor : (p:ℤ) ∣ b^3-a^3) (ver : (p:ℤ) ∣ c^3-a^3)
    (small : ¬ (p:ℤ)^3 ∣ b^3-a^3) : ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ d := by
  have prime := Nat.prime_iff_prime_int.mp hp.out
  have ua : ¬ (p:ℤ) ∣ a := by
    intro ha
    have hab := dvd_add hor (dvd_pow ha (by decide : 3≠0))
    have hb := prime.dvd_of_dvd_pow (show (p:ℤ) ∣ b^3 by simpa using hab)
    exact small (dvd_sub (pow_dvd_pow_of_dvd hb 3) (pow_dvd_pow_of_dvd ha 3))
  refine ⟨ua,fun hd => ?_⟩
  have eq : a^3 = d^3-((b^3-a^3)+(c^3-a^3)) := by linarith only [cube]
  exact ua (prime.dvd_of_dvd_pow (show (p:ℤ) ∣ a^3 by
    rw [eq]; exact dvd_sub (dvd_pow hd (by decide : 3≠0)) (dvd_add hor ver)))

/-- A gap divisible by p but not p³ cannot lie too close to a perpendicular
gap divisible by the same inert prime, at any positive integral translate. -/
theorem first_gap_large {p : ℕ} [Fact p.Prime] (hi : p%3=2) {a b c d : ℤ}
    (ha : 0<a) (hb : a<b) (hc : a<c) (hcd : c<d) (cube : a^3+d^3=b^3+c^3)
    (hor : (p:ℤ) ∣ b^3-a^3) (ver : (p:ℤ) ∣ c^3-a^3) (small : ¬ (p:ℤ)^3 ∣ b^3-a^3) :
    (1+(p:ℤ)^2)^3 < 1+(b^3-a^3) := by
  obtain ⟨ua,ud⟩ := unit_corners cube hor ver small
  have div : (p:ℤ)^(1+1) ∣ b+c-a-d := mixed_dvd hi cube ua ud (by simpa using hor) (by simpa using ver)
  have low := Int.le_of_dvd (mixed_difference_pos a b c d ha hb hc cube) div
  change (p:ℤ)^2 ≤ b+c-a-d at low
  have lt : 1+(p:ℤ)^2 < 1+(b-a) := by omega
  have adj := (Odd.strictMono_pow (by decide : Odd 3)) lt
  have rem : 0 ≤ 3*(b-a)*(a-1)*(b+1) := by
    have h1 : 0 ≤ a-1 := by omega
    have h2 : 0 ≤ b-a := by omega
    have h3 : 0 ≤ b+1 := by omega
    positivity
  linarith only [adj,show (1+(b-a))^3 ≤ 1+(b^3-a^3) by nlinarith only [rem]]

/-- Even allowing the starting cube to vary, the horizontal gap (1+p)³−1
cannot meet a vertical gap divisible by the same inert prime. -/
theorem no_translated_prime_gap {p : ℕ} [hp : Fact p.Prime] (hi : p%3=2)
    {a b c d : ℤ} (ha : 0<a) (hb : a<b) (hc : a<c) (hcd : c<d)
    (cube : a^3+d^3=b^3+c^3) (hor : b^3-a^3=(1+(p:ℤ))^3-1) :
    ¬ (p:ℤ) ∣ c^3-a^3 := by
  intro ver
  have pp : 0 < (p:ℤ) := by exact_mod_cast hp.out.pos
  have dv : (p:ℤ) ∣ b^3-a^3 := by rw [hor]; exact ⟨3+3*(p:ℤ)+(p:ℤ)^2,by ring⟩
  have small : ¬ (p:ℤ)^3 ∣ b^3-a^3 := by
    rw [hor]
    rintro ⟨w,hw⟩
    have eq : (p:ℤ)*3 = (p:ℤ)*((p:ℤ)*((p:ℤ)*w-3-(p:ℤ))) := by linear_combination hw
    have three : (p:ℤ) ∣ 3 := ⟨_,mul_left_cancel₀ pp.ne' eq⟩
    have h3 : p ∣ 3 := by exact_mod_cast three
    have peq := (Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h3
    omega
  have bound := first_gap_large hi ha hb hc hcd cube dv ver small
  rw [hor,add_sub_cancel] at bound
  have p1 : 1 ≤ (p:ℤ) := by omega
  have le : 1+(p:ℤ) ≤ 1+(p:ℤ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr p1) pp.le]
  exact (not_lt_of_ge ((Odd.strictMono_pow (by decide : Odd 3)).monotone le)) bound

/-- In any sorted grid the same test applies to any chosen horizontal and
vertical gaps, independently of the row and column used to measure them. -/
theorem grid_prime_gap {p : ℕ} [Fact p.Prime] (hi : p%3=2)
    {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (u w : Fin 3) {i k j l : Fin 3} (hik : i<k) (hjl : j<l)
    (hor : g u l^3-g u j^3=(1+(p:ℤ))^3-1) : ¬ (p:ℤ) ∣ g k w^3-g i w^3 := by
  have rect := AxialSearch.rectangle hg i k j l
  have h := AxialSearch.rectangle hg i u j l
  have v := AxialSearch.rectangle hg i k j w
  have same : g k w^3-g i w^3=g k j^3-g i j^3 := by linarith only [v]
  rw [same]
  exact no_translated_prime_gap hi (hg.2.1 i j) (hg.2.2.1 i hjl)
    (hg.2.2.2.1 j hik) (hg.2.2.1 k hjl) (by linarith only [rect])
    (by linarith only [hor,h])

/-- Arbitrarily large primes give two cube gaps, separately realized starting at 1,
which no positive integral rectangle can realize together at any starting cube. -/
theorem unbounded_incompatible_gaps (N : ℕ) :
    ∃ p > N, Nat.Prime p ∧ p%3=2 ∧
      ¬ ∃ a b c d : ℤ, 0<a ∧ a<b ∧ a<c ∧ c<d ∧ a^3+d^3=b^3+c^3 ∧
        b^3-a^3=(1+(p:ℤ))^3-1 ∧ c^3-a^3=(1+4*(p:ℤ))^3-1 := by
  obtain ⟨p,large,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (by decide : (3:ℕ) ≠ 0) (by decide : Nat.Coprime 2 3)
  let : Fact p.Prime := ⟨hp⟩
  have hi : p%3=2 := hmod
  refine ⟨p,large,hp,hi,?_⟩
  rintro ⟨a,b,c,d,ha,hb,hc,hcd,cube,hor,ver⟩
  apply no_translated_prime_gap hi ha hb hc hcd cube hor
  rw [ver]
  exact ⟨12+48*(p:ℤ)+64*(p:ℤ)^2,by ring⟩

#print axioms unbounded_incompatible_gaps
#print axioms no_translated_prime_gap
#print axioms grid_prime_gap
#print axioms norm_identity
#print axioms mixed_dvd
#print axioms first_gap_large

end OMA.SemiMagicCubes.MixedGapObstruction
