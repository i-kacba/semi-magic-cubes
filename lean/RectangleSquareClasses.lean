import FourRectangles
import RationalGapDenominator
import Mathlib.Data.Nat.Squarefree

/-! Opposite-corner square classes for arbitrary positive perpendicular gaps. -/

namespace OMA.SemiMagicCubes.RectangleSquareClasses

open RationalGapDenominator

/-- The diagonal product ratio of the roots of a rectangle at normalized base t. -/
def Mark (h v : ℕ) (t r : ℚ) : Prop :=
  r^3*(t+h)*(t+v) = t*(t+h+v)

/-- The absolute integral primitive norm of the reduced ratio. -/
def norm (r : ℚ) : ℕ := (Q r.num r.den).natAbs

def diagonalAtThree (r : ℚ) : Prop := (3 : ℤ) ∣ r.num-(r.den : ℤ)

private theorem abs_dvd {p : ℕ} {a : ℤ} : p ∣ a.natAbs ↔ (p : ℤ) ∣ a :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

private theorem primitive (r : ℚ) : IsCoprime r.num (r.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)

private theorem qpos (r : ℚ) : 0 < Q r.num r.den := by
  have v : (0 : ℤ)<r.den := by exact_mod_cast r.den_pos
  unfold Q
  nlinarith only [sq_nonneg (2*r.num+(r.den : ℤ)),sq_pos_of_pos v]

private theorem norm_cast (r : ℚ) : (norm r : ℤ)=Q r.num r.den :=
  Int.natAbs_of_nonneg (qpos r).le

private theorem norm_pos (r : ℚ) : 0 < norm r := by
  exact_mod_cast (norm_cast r).symm ▸ qpos r

private theorem units {p : ℕ} (hp : p.Prime) {r : ℚ} (hd : (p : ℤ) ∣ Q r.num r.den) :
    ¬ (p : ℤ) ∣ r.num ∧ ¬ (p : ℤ) ∣ (r.den : ℤ) := by
  let u := r.num
  let d : ℤ := r.den
  let P := (p : ℤ)
  have both : P ∣ u → P ∣ d → False := by
    intro x y
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((primitive r).isUnit_of_dvd' x y)
  have pp := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hu
    apply both hu
    apply pp.dvd_of_dvd_pow (n := 2)
    rw [show d^2 = Q u d-u*(u+d) by unfold Q; ring]
    exact dvd_sub hd (hu.mul_right _)
  · intro hv
    suffices hu : P ∣ u from both hu hv
    apply pp.dvd_of_dvd_pow (n := 2)
    rw [show u^2 = Q u d-d*(u+d) by unfold Q; ring]
    exact dvd_sub hd (hv.mul_right _)

private theorem diff_cube {p : ℕ} {u d : ℤ} (hq : (p : ℤ) ∣ Q u d) :
    (p : ℤ) ∣ u^3-d^3 := by
  rw [show u^3-d^3=Q u d*(u-d) by unfold Q; ring]
  exact hq.mul_right _

/-- Every prime of the primitive norm is ramified or split, including at the denominator. -/
theorem norm_primes {r : ℚ} {p : ℕ} (hp : p.Prime) (hd : p ∣ norm r) :
    p=3 ∨ p%3=1 := by
  have hq := abs_dvd.mp hd
  by_cases h3 : p=3
  · exact Or.inl h3
  right
  by_contra hn
  have h₀ : ¬ 3 ∣ p := fun d =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have rem := Nat.mod_lt p (by decide : 0 < 3)
  have h2 : p%3=2 := by omega
  obtain ⟨hu,hv⟩ := units hp hq
  exact Q_not_dvd hp h3 hu (root_congr hp h2 hv (diff_cube hq)) hq

/-- The valuation at three is exactly zero or one, with a precise residue test. -/
theorem three_exponent (r : ℚ) :
    (norm r).factorization 3 = if (3 : ℤ) ∣ r.num-(r.den : ℤ) then 1 else 0 := by
  let u := r.num
  let d : ℤ := r.den
  by_cases e : (3 : ℤ) ∣ u-d
  · rw [if_pos e]
    have hq : (3 : ℤ) ∣ Q u d := by
      rw [show Q u d=3*d^2+(u-d)*(u+2*d) by unfold Q; ring]
      exact dvd_add (dvd_mul_right ..) (e.mul_right _)
    obtain ⟨k,hk,kn⟩ := Q_three (units Nat.prime_three hq).1 e
    have nd : ¬ (3:ℕ)^2 ∣ norm r := by
      intro div
      obtain ⟨j,hj⟩ := abs_dvd.mp div
      apply kn
      exact ⟨j,by change Q u d = ((3^2 : ℕ) : ℤ)*j at hj; norm_num at hj; linarith⟩
    have hi := Nat.prime_three.factorization_pos_of_dvd (norm_pos r).ne' (abs_dvd.mpr hq)
    have lo := mt (Nat.prime_three.pow_dvd_iff_le_factorization (norm_pos r).ne').mpr nd
    omega
  · rw [if_neg e]
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => e (root_congr_three (diff_cube (abs_dvd.mp hd)))

/-- Completing the square with doubled midpoint works for gaps of either parity. -/
theorem sextic {h v : ℕ} {t r : ℚ} (m : Mark h v t r) :
    (1-r^3)*(((h : ℚ)+v)^2-((h : ℚ)-v)^2*r^3) = ((2*t+h+v)*(1-r^3))^2 := by
  unfold Mark at m
  linear_combination 4*(1-r^3)*m

private theorem square_product {h v : ℕ} {t r : ℚ} (m : Mark h v t r) :
    IsSquare (Q r.num r.den * (((r.den : ℤ)-r.num)*
      (((h : ℤ)+v)^2*(r.den : ℤ)^3-((h : ℤ)-v)^2*r.num^3))) := by
  let u := r.num
  let d : ℤ := r.den
  have dr : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  have e := sextic m
  have rat : r=(u : ℚ)/d := by simpa [u,d] using r.num_div_den.symm
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(2*t+h+v)*((d : ℚ)^3-(u : ℚ)^3),?_⟩
  unfold Q
  push_cast
  rw [rat] at e
  field_simp [dr] at e
  change _ = (2*t+h+v)*((r.den : ℚ)^3-(r.num : ℚ)^3)*
    ((2*t+h+v)*((r.den : ℚ)^3-(r.num : ℚ)^3))
  dsimp [u,d] at e
  push_cast at e
  linear_combination e

private theorem odd_dvd_other {p : ℕ} {A B : ℤ} (odd : Odd (A.natAbs.factorization p))
    (sq : IsSquare (A*B)) : (p : ℤ) ∣ B := by
  by_contra bad
  have bz : B ≠ 0 := fun e => bad (e ▸ dvd_zero _)
  have az : A ≠ 0 := by rintro rfl; simp at odd
  obtain ⟨z,hz⟩ := sq
  have n : A.natAbs*B.natAbs=z.natAbs^2 := by simpa only [Int.natAbs_mul,pow_two] using congrArg Int.natAbs hz
  have ex := congrArg (fun N : ℕ => N.factorization p) n
  simp only [Nat.factorization_mul (Int.natAbs_ne_zero.mpr az) (Int.natAbs_ne_zero.mpr bz),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd (fun h => bad (abs_dvd.mp h)),add_zero] at ex
  obtain ⟨k,hk⟩ := odd
  omega

/-- A prime occurring to odd exponent in the primitive norm must be three, or a
split prime dividing an axis gap. Coprimality of the gaps is unnecessary. -/
theorem odd_support {h v : ℕ} {t r : ℚ} (m : Mark h v t r) {p : ℕ}
    (hp : p.Prime) (odd : Odd ((norm r).factorization p)) :
    p=3 ∨ (p%3=1 ∧ p ∣ h*v) := by
  have pd : p ∣ norm r := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at odd
    exact (by decide : ¬Odd (0:ℕ)) odd
  rcases norm_primes hp pd with h3|split
  · exact Or.inl h3
  right; refine ⟨split,?_⟩
  have h3 : p≠3 := by omega
  have hq := abs_dvd.mp pd
  obtain ⟨hu,hv⟩ := units hp hq
  let u := r.num
  let d : ℤ := r.den
  let G := ((h : ℤ)+v)^2*d^3-((h : ℤ)-v)^2*u^3
  have div : (p : ℤ) ∣ (d-u)*G := odd_dvd_other odd (square_product m)
  have pp := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_or_dvd div with diff|other
  · have eq : (p : ℤ) ∣ u-d := by simpa only [neg_sub, dvd_neg] using (dvd_neg.mpr diff)
    exact False.elim (Q_not_dvd hp h3 hu eq hq)
  · have pd' : (p : ℤ) ∣ (4*((h : ℤ)*v))*d^3 := by
      rw [show (4*((h : ℤ)*v))*d^3 = G+Q u d*((h-v : ℤ)^2*(u-d)) by dsimp [G,Q]; ring]
      exact dvd_add other (hq.mul_right _)
    rcases pp.dvd_or_dvd pd' with hh|hd
    · rcases pp.dvd_or_dvd hh with four|ax
      · have : p ∣ 4 := by exact_mod_cast four
        have := Nat.le_of_dvd (by decide : 0<4) this
        have := hp.two_le
        interval_cases p <;> norm_num at *
      · exact_mod_cast ax
    · exact False.elim (hv (pp.dvd_of_dvd_pow hd))

/-- Finite candidate square classes for one pair of positive integer gaps. -/
def twists (h v : ℕ) : Finset ℕ :=
  (3*(h*v)).divisors.filter fun c => Squarefree c ∧ ∀ p ∈ c.primeFactors, p=3 ∨ p%3=1

private theorem prime_odd_iff {k c N p : ℕ} (hk : k≠0) (hc : Squarefree c)
    (eq : k^2*c=N) (hp : p.Prime) : p ∣ c ↔ Odd (N.factorization p) := by
  subst N
  rw [Nat.factorization_mul (pow_ne_zero _ hk) hc.ne_zero, Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have bound := hc.natFactorization_le_one p
  constructor
  · intro hd
    have := hp.factorization_pos_of_dvd hc.ne_zero hd
    exact ⟨k.factorization p,by omega⟩
  · rintro ⟨z,hz⟩
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hz
    omega

/-- The reduced norm has a positive square part and squarefree part with exact
parity at three. The latter belongs to a finite set depending only on the gaps. -/
theorem finite_square_class {h v : ℕ} (hh : 0<h) (hv : 0<v) {t r : ℚ} (m : Mark h v t r) :
    ∃ c ∈ twists h v, ∃ k : ℕ, 0<k ∧ k^2*c=norm r ∧ (3 ∣ c ↔ diagonalAtThree r) := by
  obtain ⟨c,k,hc,hk,e,sq⟩ := Nat.sq_mul_squarefree_of_pos (norm_pos r)
  have sup {p : ℕ} (hp : p ∈ c.primeFactors) : p=3 ∨ p%3=1 ∧ p ∣ h*v := by
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    exact odd_support m prime ((prime_odd_iff hk.ne' sq e prime).mp div)
  have nz : 3*(h*v) ≠ 0 := by positivity
  have div : c ∣ 3*(h*v) := by
    rw [← Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff nz]
    intro p hp
    apply (Nat.mem_primeFactors_of_ne_zero nz).mpr
    refine ⟨Nat.prime_of_mem_primeFactors hp,?_⟩
    rcases sup hp with rfl|hs
    · exact dvd_mul_right .. 
    · exact hs.2.trans (dvd_mul_left ..)
  refine ⟨c,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨div,nz⟩,sq,?_⟩,k,hk,e,?_⟩
  · intro p hp
    exact (sup hp).imp_right And.left
  · rw [prime_odd_iff hk.ne' sq e Nat.prime_three,three_exponent]
    unfold diagonalAtThree
    split <;> simp_all

/-- The short Weierstrass map uses the undivided sum and difference of gaps. -/
theorem twist_map {a b c r w : ℚ} (hr : r ≠ 1)
    (e : w^2=c*(1-r)*(a^2-b^2*r^3)) :
    let x := c*(a^2-b^2)/(1-r)+c*b^2
    let y := c*(a^2-b^2)*w/(1-r)^2
    y^2=x^3-3*c^2*a^2*b^2*x+c^3*a^2*b^2*(a^2+b^2) := by
  dsimp only
  field_simp [sub_ne_zero.mpr hr.symm]
  linear_combination c^2*(a^2-b^2)^2*e

/-- Discriminant of the short model, nonzero for positive unequal axis gaps and c>0. -/
theorem discriminant (a b c : ℚ) :
    -16*(4*(-3*c^2*a^2*b^2)^3 + 27*(c^3*a^2*b^2*(a^2+b^2))^2) =
    -432*c^6*a^4*b^4*(a^2-b^2)^2 := by ring

/-- The candidate also records the exact norm equation. It can be recovered as
the squarefree part of the actual reduced ratio. -/
theorem marked_twist {h v : ℕ} (hh : 0<h) (hv : 0<v) {t r : ℚ} (m : Mark h v t r) :
    ∃ c ∈ twists h v, (3 ∣ c ↔ diagonalAtThree r) ∧ ∃ z w : ℚ,
      r^2+r+1=c*z^2 ∧ w^2=c*(1-r)*(((h : ℚ)+v)^2-((h : ℚ)-v)^2*r^3) := by
  obtain ⟨c,mem,k,hk,e,ram⟩ := finite_square_class hh hv m
  let z := (k : ℚ)/r.den
  have ez : r^2+r+1=c*z^2 := by
    have num : (r.num : ℚ)^2 + (r.num : ℚ)*r.den + (r.den : ℚ)^2=(k : ℚ)^2*c := by
      have ei : (k : ℤ)^2*c=Q r.num r.den := by rw [← norm_cast]; exact_mod_cast e
      exact_mod_cast ei.symm
    rw [← r.mul_den_eq_num] at num
    dsimp [z]
    field_simp
    linear_combination num
  have nz : z≠0 := by dsimp [z]; positivity
  refine ⟨c,mem,ram,z,(2*t+h+v)*(1-r^3)/z,ez,?_⟩
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 nz)).mpr
  linear_combination -(sextic m) + (1-r)*(((h : ℚ)+v)^2-((h : ℚ)-v)^2*r^3)*ez

private theorem mod3_one {r : ℚ} : diagonalAtThree r ↔ (r.num : ZMod 3)=(r.den : ZMod 3) := by
  unfold diagonalAtThree
  calc
    _ ↔ ((r.num-(r.den : ℤ) : ℤ) : ZMod 3)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
    _ ↔ _ := by push_cast; exact sub_eq_zero

private theorem unit3 {r : ℚ} (e : diagonalAtThree r) : (r.den : ZMod 3)≠0 := by
  intro zero
  have cp : IsCoprime (r.num : ZMod 3) ((r.den : ℤ) : ZMod 3) := (primitive r).intCast
  simp only [Int.cast_natCast,mod3_one.mp e,zero] at cp
  exact not_isCoprime_zero_zero cp

/-- At three, a long rectangle and its two consecutive subrectangles cannot
have exactly two ramified square classes. This holds even with nonunit ratios. -/
theorem three_gluing {r s q : ℚ} (eq : r*s=q) :
    (diagonalAtThree r → (diagonalAtThree q ↔ diagonalAtThree s)) ∧
    (diagonalAtThree s → (diagonalAtThree q ↔ diagonalAtThree r)) := by
  have red {r s q : ℚ} (e : r*s=q) (diag : diagonalAtThree r) :
      diagonalAtThree q ↔ diagonalAtThree s := by
    have num : r.num*s.num*(q.den : ℤ)=q.num*(r.den : ℤ)*s.den := by
      have rat : (r.num : ℚ)*s.num*q.den=(q.num : ℚ)*r.den*s.den := by
        rw [← r.mul_den_eq_num,← s.mul_den_eq_num,← q.mul_den_eq_num]
        linear_combination (r.den : ℚ)*s.den*q.den*e
      exact_mod_cast rat
    have cross := congrArg (fun n : ℤ => (n : ZMod 3)) num
    push_cast at cross
    rw [mod3_one.mp diag] at cross
    have e' : (s.num : ZMod 3)*(q.den : ZMod 3)=(q.num : ZMod 3)*(s.den : ZMod 3) := by
      apply mul_left_cancel₀ (unit3 diag)
      linear_combination cross
    rw [mod3_one,mod3_one]
    constructor
    · intro same
      apply mul_right_cancel₀ (unit3 (mod3_one.mpr same))
      rw [same] at e'
      linear_combination e'
    · intro same
      apply mul_right_cancel₀ (unit3 (mod3_one.mpr same))
      rw [same] at e'
      linear_combination -e'
  exact ⟨red eq, red ((mul_comm ..).trans eq)⟩

/-- The diagonal product of the roots of a specified rectangle. -/
def ratio (g : ResearchClaims.Grid ℚ) (i k j l : Fin 3) : ℚ :=
  g i j*g k l/(g i l*g k j)

/-- Horizontal and vertical concatenation hold simultaneously on every such grid. -/
theorem ratio_gluing {g : ResearchClaims.Grid ℚ} (pos : ∀ i j, 0<g i j)
    (i k m j l n : Fin 3) :
    ratio g i k j l * ratio g i k l n=ratio g i k j n ∧
    ratio g i k j l * ratio g k m j l=ratio g i m j l := by
  have nz (i j) := (pos i j).ne'
  unfold ratio
  constructor <;> field_simp [nz]

private theorem normalize {H V : ℚ} (hH : 0<H) (hV : 0<V) :
    ∃ (h v : ℕ) (L : ℚ), 0<h ∧ 0<v ∧ h.Coprime v ∧ 0<L ∧ H=L*h ∧ V=L*v := by
  let s := H/V
  have hs : 0<s := div_pos hH hV
  have hd : 0 < (s.den : ℚ) := by exact_mod_cast s.den_pos
  have absnum : (s.num.natAbs : ℚ) = s.num := by
    calc
      _ = ((s.num.natAbs : ℤ) : ℚ) := by simp
      _ = _ := by rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr hs).le]
  refine ⟨s.num.natAbs,s.den,V/s.den,Int.natAbs_pos.mpr (Rat.num_pos.mpr hs).ne',
    s.den_pos,s.reduced,div_pos hV hd,?_,(div_mul_cancel₀ _ hd.ne').symm⟩
  rw [absnum,← s.mul_den_eq_num]
  dsimp [s]
  field_simp

/-- Every row pair and column pair supplies the same marked equation with the
actual diagonal ratio, using primitive integer gaps and a positive common scale. -/
theorem grid_mark {g : ResearchClaims.Grid ℚ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i<k) (hjl : j<l) :
    ∃ (h v : ℕ) (L : ℚ), 0<h ∧ 0<v ∧ h.Coprime v ∧ 0<L ∧
      g i l^3-g i j^3=L*h ∧ g k j^3-g i j^3=L*v ∧
      Mark h v (g i j^3/L) (ratio g i k j l) := by
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  obtain ⟨h,v,L,hh,hv,cop,hL,hH,hV⟩ :=
    normalize (sub_pos.mpr (mono (hg.2.2.1 i hjl))) (sub_pos.mpr (mono (hg.2.2.2.1 j hik)))
  refine ⟨h,v,L,hh,hv,cop,hL,hH,hV,?_⟩
  have rect : g i j^3+g k l^3=g i l^3+g k j^3 := by
    linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 i l,hg.2.2.2.2 k j,hg.2.2.2.2 k l]
  have addH : g i j^3/L+h=g i l^3/L := by field_simp; linarith
  have addV : g i j^3/L+v=g k j^3/L := by field_simp; linarith
  have addHV : g i j^3/L+h+v=g k l^3/L := by field_simp; linarith
  unfold Mark ratio
  rw [addHV,addH,addV,div_pow,mul_pow,mul_pow]
  field_simp [(hg.2.1 i l).ne',(hg.2.1 k j).ne']

/-- At a common base, four anchored diagonal ratios leave precisely the first
row and first column cube classes to be checked. Indices equal to zero contribute
only the identity. Here the entries are values, prior to taking cube roots. -/
theorem axes_and_diagonals_iff {g : ResearchClaims.Grid ℚ} (pos : ∀ i j, 0<g i j) :
    (∀ i j, FourRectangles.Cube (g i j/g 0 0)) ↔
      (∀ i, FourRectangles.Cube (g i 0/g 0 0)) ∧
      (∀ j, FourRectangles.Cube (g 0 j/g 0 0)) ∧
      ∀ i j, FourRectangles.Cube (ratio g 0 i 0 j) := by
  have nz (i j) := (pos i j).ne'
  constructor
  · intro all
    refine ⟨fun i => all i 0,fun j => all 0 j,?_⟩
    intro i j
    obtain ⟨x,hx⟩ := all i j
    obtain ⟨b,hb⟩ := all i 0
    obtain ⟨c,hc⟩ := all 0 j
    refine ⟨x/(b*c),?_⟩
    rw [div_pow,mul_pow,hx,hb,hc]
    unfold ratio
    field_simp [nz]
  · rintro ⟨rows,cols,diag⟩ i j
    obtain ⟨x,hx⟩ := diag i j
    obtain ⟨b,hb⟩ := rows i
    obtain ⟨c,hc⟩ := cols j
    refine ⟨x*(b*c),?_⟩
    simp only [mul_pow,hx,hb,hc]
    unfold ratio
    field_simp [nz]

/-- Direct compatibility of three chosen squarefree twists along one horizontal
or vertical concatenation. Three may divide zero, one, or all three coefficients. -/
theorem twist_three_line {r s q : ℚ} {c₁ c₂ c₃ : ℕ} (e : r*s=q)
    (h₁ : 3 ∣ c₁ ↔ diagonalAtThree r) (h₂ : 3 ∣ c₂ ↔ diagonalAtThree s)
    (h₃ : 3 ∣ c₃ ↔ diagonalAtThree q) :
    (3 ∣ c₁ → (3 ∣ c₃ ↔ 3 ∣ c₂)) ∧ (3 ∣ c₂ → (3 ∣ c₃ ↔ 3 ∣ c₁)) := by
  simpa only [h₁,h₂,h₃] using three_gluing e

/-- A point retains its reduced ratio, its forced square class, and both
coordinates of the map from the quartic. -/
def TwistPoint (h v : ℕ) (r : ℚ) : Prop :=
  let a := (h : ℚ)+v
  let b := (h : ℚ)-v
  ∃ c ∈ twists h v, (3 ∣ c ↔ diagonalAtThree r) ∧ ∃ z w : ℚ,
    r^2+r+1=c*z^2 ∧ w^2=c*(1-r)*(a^2-b^2*r^3) ∧
    let x := c*(a^2-b^2)/(1-r)+c*b^2
    let y := c*(a^2-b^2)*w/(1-r)^2
    (c : ℚ)*a^2<x ∧ y^2=x^3-3*(c : ℚ)^2*a^2*b^2*x+(c : ℚ)^3*a^2*b^2*(a^2+b^2)

/-- Positive rectangles give an affine point beyond the endpoint c(h+v)^2
on one of the finite list of models. -/
theorem marked_point {h v : ℕ} (hh : 0<h) (hv : 0<v) {t r : ℚ} (ht : 0<t)
    (m : Mark h v t r) : TwistPoint h v r := by
  unfold TwistPoint
  dsimp only
  have H : 0 < (h : ℚ) := by exact_mod_cast hh
  have V : 0 < (v : ℚ) := by exact_mod_cast hv
  have den : 0 < (t+h)*(t+v) := by positivity
  have e : r^3=t*(t+h+v)/((t+h)*(t+v)) :=
    (eq_div_iff den.ne').mpr (by simpa only [Mark,mul_assoc] using m)
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have r₀ : 0<r := mono.lt_iff_lt.mp (by rw [e]; norm_num; positivity)
  have r₁ : r<1 := mono.lt_iff_lt.mp (by
    rw [e,one_pow,div_lt_one den]
    nlinarith only [mul_pos H V])
  obtain ⟨c,mem,ram,z,w,ez,ew⟩ := marked_twist hh hv m
  have squarefree := (Finset.mem_filter.mp mem).2.1
  have hc : 0<(c : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero squarefree.ne_zero
  have diff : 0<((h : ℚ)+v)^2-((h : ℚ)-v)^2 := by nlinarith only [mul_pos H V]
  refine ⟨c,mem,ram,z,w,ez,ew,?_,twist_map r₁.ne ew⟩
  have up : (c : ℚ)*(((h : ℚ)+v)^2-((h : ℚ)-v)^2) <
      (c : ℚ)*(((h : ℚ)+v)^2-((h : ℚ)-v)^2)/(1-r) := by
    apply (lt_div_iff₀ (by linarith : 0<1-r)).mpr
    nlinarith only [mul_pos (mul_pos hc diff) r₀]
  linarith only [up]

/-- A four-cube face whose integral roots are all units at three always has
ramified twist, by reducing its additive equation modulo nine. -/
theorem unit_face_three {a b c d : ℤ} (eq : a^3+d^3=b^3+c^3)
    (ha : ¬3 ∣ a) (hb : ¬3 ∣ b) (hc : ¬3 ∣ c) (hd : ¬3 ∣ d) :
    diagonalAtThree ((a : ℚ)*d/(b*c)) := by
  let r := (a : ℚ)*d/(b*c)
  have nonzero {x : ℤ} (h : ¬3 ∣ x) : (3 : ZMod 9)*(x : ZMod 9)≠0 := by
    intro e
    have d9 : (9 : ℤ) ∣ 3*x := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact e)
    exact h (by omega)
  have test : ∀ A B C D : ZMod 9, 3*A≠0 → 3*B≠0 → 3*C≠0 → 3*D≠0 →
      A^3+D^3=B^3+C^3 → 3*(A*D-B*C)=0 := by decide +kernel
  have mod9 := test _ _ _ _ (nonzero ha) (nonzero hb) (nonzero hc) (nonzero hd)
    (by simpa using congrArg (fun z : ℤ => (z : ZMod 9)) eq)
  have d9 : (9 : ℤ) ∣ 3*(a*d-b*c) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (by push_cast; exact mod9)
  have residues : (a : ZMod 3)*d=(b : ZMod 3)*c := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*d-b*c) 3).mpr (by omega)
    push_cast at z
    exact sub_eq_zero.mp z
  have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun e => hb (e ▸ dvd_zero _) : b≠0)
  have c0 : (c : ℚ) ≠ 0 := by exact_mod_cast (fun e => hc (e ▸ dvd_zero _) : c≠0)
  have cross : r.num*(b*c)=a*d*r.den := by
    have e : (r.num : ℚ)*(b*c)=(a : ℚ)*d*r.den := by
      rw [← r.mul_den_eq_num]
      dsimp [r]
      field_simp
    exact_mod_cast e
  have mc := congrArg (fun z : ℤ => (z : ZMod 3)) cross
  push_cast at mc
  rw [residues,mul_comm ((b : ZMod 3)*c)] at mc
  apply mod3_one.mpr
  have bu : (b : ZMod 3)≠0 := fun e => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have cu : (c : ZMod 3)≠0 := fun e => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  exact mul_right_cancel₀ (mul_ne_zero bu cu) mc

/-- All nine twists have a factor three when all nine integral roots are units there. -/
theorem unit_grid_three {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (unit : ∀ i j, ¬ 3 ∣ g i j) (i k j l : Fin 3) :
    diagonalAtThree (ratio (fun a b => (g a b : ℚ)) i k j l) := by
  apply unit_face_three _ (unit i j) (unit i l) (unit k j) (unit k l)
  linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 i l,hg.2.2.2.2 k j,hg.2.2.2.2 k l]

/-- Row-major nine-bit masks for the three column pairs within each row pair.
The pairs are ordered short, short, long on each axis. -/
def ramificationMasks : List ℕ :=
  (List.range 512).filter fun m =>
    let ok := fun i j k => (m.testBit i).toNat+(m.testBit j).toNat+(m.testBit k).toNat != 2
    ok 0 1 2 && ok 3 4 5 && ok 6 7 8 && ok 0 3 6 && ok 1 4 7 && ok 2 5 8

private def valuationMask (a b c d : ℤ) : ℕ :=
  [a,b,a+b,c,d,c+d,a+c,b+d,a+b+c+d].foldr (fun x n => 2*n+if x=0 then 1 else 0) 0

private def valuationMasks : List ℕ := do
  let choices : List ℤ := [-2,-1,0,1,2]
  let a ← choices
  let b ← choices
  let c ← choices
  let d ← choices
  return valuationMask a b c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- All 50 masks satisfying the six line tests occur for abstract multiplicative
ratios. Use the four powers of three with exponents a,b,c,d in [-2,2].
This certificate concerns gluing alone, before imposing the cube-value equations. -/
theorem ramification_mask_table :
    ramificationMasks.length=50 ∧ ramificationMasks.all (fun m => valuationMasks.contains m) = true := by
  decide +kernel

/-- Three compatible gap sizes with separately valid diagonal marks. Their exact
squarefree norm classes, 273, 1, 39, cannot occur together on a rectangle line. -/
theorem incompatible_individual_marks :
    (Mark 7 117 4 (8/11) ∧ Mark 65 117 63 (7/8) ∧ Mark 72 117 3 (2/5)) ∧
    (norm (8/11)=273 ∧ norm (7/8)=13^2 ∧ norm (2/5)=39 ∧
      Squarefree (273 : ℕ) ∧ Squarefree (39 : ℕ)) ∧
    ¬ ∃ r s q : ℚ, r*s=q ∧ (3 ∣ (273:ℕ) ↔ diagonalAtThree r) ∧
      (3 ∣ (1:ℕ) ↔ diagonalAtThree s) ∧ (3 ∣ (39:ℕ) ↔ diagonalAtThree q) := by
  refine ⟨by norm_num [Mark],by decide +kernel,?_⟩
  rintro ⟨r,s,q,eq,hr,hs,hq⟩
  have line := (twist_three_line eq hr hs hq).1 (by decide)
  exact (by decide : ¬3 ∣ (1:ℕ)) (line.mp (by decide))

/-- Every chosen rectangle in a sorted root grid has unequal coprime normalized
gaps and a marked point for its actual diagonal product ratio. -/
theorem grid_twist_point {g : ResearchClaims.Grid ℚ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i<k) (hjl : j<l) :
    ∃ (h v : ℕ) (L : ℚ), 0<h ∧ 0<v ∧ h≠v ∧ h.Coprime v ∧ 0<L ∧
      g i l^3-g i j^3=L*h ∧ g k j^3-g i j^3=L*v ∧ TwistPoint h v (ratio g i k j l) := by
  obtain ⟨h,v,L,hh,hv,cop,hL,hH,hV,m⟩ := grid_mark hg hik hjl
  have ne : h≠v := by
    rintro rfl
    have e : g i l^3=g k j^3 := by linarith only [hH,hV]
    exact hik.ne (hg.1 ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective e)).1
  exact ⟨h,v,L,hh,hv,ne,cop,hL,hH,hV,marked_point hh hv (div_pos (pow_pos (hg.2.1 i j) _) hL) m⟩

/-- The matched norm and quartic data recover the unique positive base for a
single diagonal ratio. The positive square root chooses the branch. -/
theorem point_iff_unique_base {h v : ℕ} (hh : 0<h) (hv : 0<v) {r : ℚ}
    (hr₀ : 0<r) (hr₁ : r<1) :
    TwistPoint h v r ↔ ∃! t : ℚ, 0<t ∧ Mark h v t r := by
  constructor
  · rintro ⟨c,_,_,z,w,ez,ew,_⟩
    let a := (h : ℚ)+v
    let b := (h : ℚ)-v
    let s := |w*z|/(1-r^3)
    have H : 0<(h : ℚ) := by exact_mod_cast hh
    have V : 0<(v : ℚ) := by exact_mod_cast hv
    have one : 0<1-r^3 := sub_pos.mpr (by simpa using
      (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) hr₁)
    have e : (w*z)^2=(1-r^3)*(a^2-b^2*r^3) := by
      change w^2=c*(1-r)*(a^2-b^2*r^3) at ew
      rw [mul_pow,ew]
      linear_combination -(1-r)*(a^2-b^2*r^3)*ez
    have rel : s^2*(1-r^3)=a^2-b^2*r^3 := by
      dsimp [s]
      rw [div_pow,sq_abs,e]
      field_simp [one.ne']
    have pos : 0 < (a^2-b^2)*r^3 := by
      apply mul_pos _ (pow_pos hr₀ _)
      dsimp [a,b]
      nlinarith only [mul_pos H V]
    have big : a<s := by
      by_contra! le
      have sn : 0 ≤ s := div_nonneg (abs_nonneg _) one.le
      have up := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sn le 2) one.le
      nlinarith only [up,rel,pos]
    let t := (s-a)/2
    have ht : 0<t := by dsimp [t]; linarith
    have mt : Mark h v t r := by
      unfold Mark
      dsimp only [t,a,b] at rel ⊢
      linear_combination -rel / 4
    refine ⟨t,⟨ht,mt⟩,?_⟩
    rintro u ⟨hu,mu⟩
    have sq := (sextic mu).symm.trans (sextic mt)
    have U : 0<(2*u+h+v)*(1-r^3) := mul_pos (by positivity) one
    have T : 0<(2*t+h+v)*(1-r^3) := mul_pos (by positivity) one
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp sq) with eq|neg
    · have eq' := mul_right_cancel₀ one.ne' eq
      linarith only [eq']
    · linarith only [U,T,neg]
  · rintro ⟨t,⟨ht,mt⟩,_⟩
    exact marked_point hh hv ht mt

#print axioms norm_primes
#print axioms three_exponent
#print axioms sextic
#print axioms odd_support
#print axioms finite_square_class
#print axioms twist_map
#print axioms discriminant
#print axioms marked_twist
#print axioms three_gluing
#print axioms ratio_gluing
#print axioms grid_mark
#print axioms axes_and_diagonals_iff
#print axioms twist_three_line
#print axioms marked_point
#print axioms unit_face_three
#print axioms unit_grid_three
#print axioms ramification_mask_table
#print axioms incompatible_individual_marks
#print axioms grid_twist_point
#print axioms point_iff_unique_base

end OMA.SemiMagicCubes.RectangleSquareClasses
