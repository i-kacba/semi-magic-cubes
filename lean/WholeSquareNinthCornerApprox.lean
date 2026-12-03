import WholeSquareGapUpperEight
import CubeProgressions

/-! A rational bracket using both directions of a missing corner. It gives
an exact completion test after rounding, with no bound on the input height. -/
namespace OMA.SemiMagicCubes.WholeSquareNinthCornerApprox

open WholeSquareEightGapContent

def lower (N u : ℚ) : ℚ := N/u^2
def upper (N u : ℚ) : ℚ := (2*u+lower N u)/3

/-- The cubic norm of the tangent estimate has this exact square factor. -/
theorem upper_error {N u : ℚ} (u0 : u ≠ 0) :
    (upper N u)^3-N = (u-lower N u)^2*(8*u+lower N u)/27 := by
  let l := lower N u
  have e : u^2*l=N := by unfold l lower; field_simp
  change ((2*u+l)/3)^3-N = (u-l)^2*(8*u+l)/27
  linear_combination e

theorem upper_valid {N u : ℚ} (np : 0 < N) (up : 0 < u) :
    0 < upper N u ∧ N ≤ (upper N u)^3 := by
  have lp : 0 < lower N u := by unfold lower; positivity
  have p : 0 < upper N u := by unfold upper; positivity
  have e := upper_error (N:=N) up.ne'
  have nonneg : 0 ≤ (u-lower N u)^2*(8*u+lower N u)/27 := by positivity
  exact ⟨p,by linarith only [e,nonneg]⟩

theorem lower_valid {N u : ℚ} (np : 0 < N) (up : 0 < u) (br : N ≤ u^3) :
    0 < lower N u ∧ lower N u ≤ u ∧ (lower N u)^3 ≤ N := by
  have lp : 0 < lower N u := by unfold lower; positivity
  have p : 0 < u^2 := sq_pos_of_pos up
  have h : lower N u ≤ u := by
    unfold lower
    apply (div_le_iff₀ p).mpr
    simpa [pow_succ,mul_comm] using br
  refine ⟨lp,h,?_⟩
  let l := lower N u
  have e : u^2*l=N := by unfold l lower; field_simp
  calc
    _ = l^2*l := by change l^3 = _; ring
    _ ≤ u^2*l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le h 2) lp.le
    _ = _ := e

def initial (N a b : ℚ) : ℚ := min (upper N a) (upper N b)

theorem initial_valid {N a b : ℚ} (np : 0 < N) (ap : 0 < a) (bp : 0 < b) :
    0 < initial N a b ∧ N ≤ (initial N a b)^3 := by
  rcases le_total (upper N a) (upper N b) with h | h
  · simpa only [initial,min_eq_left h] using upper_valid np ap
  · simpa only [initial,min_eq_right h] using upper_valid np bp

theorem contraction {N u : ℚ} (np : 0 < N) (up : 0 < u) (br : N ≤ u^3) :
    upper N u - lower N (upper N u) ≤ (2/3)*(u-lower N u) := by
  have p := (upper_valid np up).1
  have h := (lower_valid np up br).2.1
  have q : upper N u ≤ u := by unfold upper; linarith only [h]
  have low : lower N u ≤ lower N (upper N u) := by
    unfold lower
    exact div_le_div_of_nonneg_left np.le (sq_pos_of_pos p) (pow_le_pow_left₀ p.le q 2)
  unfold upper at *
  linarith only [low]

def iterate (N u : ℚ) : ℕ → ℚ
  | 0 => u
  | n+1 => upper N (iterate N u n)

theorem iterate_valid {N u : ℚ} (np : 0 < N) (up : 0 < u) (br : N ≤ u^3) (n : ℕ) :
    0 < iterate N u n ∧ N ≤ (iterate N u n)^3 := by
  induction n with
  | zero => exact ⟨up,br⟩
  | succ n ih => exact upper_valid np ih.1

theorem iterate_width {N u : ℚ} (np : 0 < N) (up : 0 < u) (br : N ≤ u^3) (n : ℕ) :
    iterate N u n-lower N (iterate N u n) ≤ (2/3)^n*(u-lower N u) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      have q := iterate_valid np up br n
      simp only [iterate,pow_succ]
      calc
        _ ≤ (2/3)*(iterate N u n-lower N (iterate N u n)) := contraction np q.1 q.2
        _ ≤ (2/3)*((2/3)^n*(u-lower N u)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring

/-- This elementary contraction is enough for a finite stopping index,
without any height cap on the given corner value. -/
theorem short_bracket {N u : ℚ} (np : 0 < N) (up : 0 < u) (br : N ≤ u^3) :
    ∃ n : ℕ, iterate N u n-lower N (iterate N u n) < 1 := by
  let w := u-lower N u
  obtain ⟨n,hn⟩ := exists_nat_gt (2*w)
  have bernoulli (i : ℕ) : 1+(i:ℚ)/2 ≤ (3/2)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
        rw [Nat.cast_succ,pow_succ]
        have e := mul_le_mul_of_nonneg_right ih (show (0:ℚ) ≤ 3/2 by norm_num)
        nlinarith only [e,Nat.cast_nonneg (α:=ℚ) i]
  have hn' : w < (3/2:ℚ)^n := by linarith only [hn,bernoulli n]
  refine ⟨n,(iterate_width np up br n).trans_lt ?_⟩
  have e := mul_lt_mul_of_pos_left hn' (show 0 < (2/3:ℚ)^n by positivity)
  rw [← mul_pow] at e
  norm_num at e
  exact e

theorem floor_candidate {N : ℤ} {l u : ℚ}
    (lc : l^3 ≤ (N:ℚ)) (uc : (N:ℚ) ≤ u^3) (thin : u-l < 1) :
    (∃ z : ℤ, z^3=N) ↔ (⌊u⌋ : ℤ)^3=N := by
  constructor
  · rintro ⟨z,hz⟩
    have e : (z:ℚ)^3 = (N:ℚ) := by exact_mod_cast hz
    have cube := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have lo := cube.le_iff_le.mp (lc.trans_eq e.symm)
    have hi := cube.le_iff_le.mp (e.trans_le uc)
    have f : ⌊u⌋ = z := Int.floor_eq_iff.mpr ⟨hi,by linarith only [thin,lo]⟩
    rwa [f]
  · intro h
    exact ⟨⌊u⌋,h⟩

/-- Once a bracket is shorter than one, its upper floor is the only
possible integer root. The constant term of its linear norm is the exact
completion test for every positive primitive or nonprimitive table. -/
theorem corner_rounding {y : Fin 8 → ℤ} (hc : Compatible y) (positive : 0 < values y 2 2)
    (a : 0 < y 5) (b : 0 < y 7) :
    let N := values y 2 2
    let u := initial (N:ℚ) (y 5) (y 7)
    ∃ n : ℕ, iterate (N:ℚ) u n-lower (N:ℚ) (iterate (N:ℚ) u n) < 1 ∧
      ((∃ z : ℤ, z^3 = y 4^3+y 6^3-y 0^3) ↔
        N-(⌊iterate (N:ℚ) u n⌋ : ℤ)^3 = 0) := by
  let N := values y 2 2
  let u := initial (N:ℚ) (y 5) (y 7)
  have p : 0 < (N:ℚ) := by exact_mod_cast positive
  have a' : 0 < (y 5:ℚ) := by exact_mod_cast a
  have b' : 0 < (y 7:ℚ) := by exact_mod_cast b
  have h := initial_valid p a' b'
  obtain ⟨n,thin⟩ := short_bracket p h.1 h.2
  refine ⟨n,thin,?_⟩
  have q := iterate_valid p h.1 h.2 n
  have z := lower_valid p q.1 q.2
  have eq : N=y 4^3+y 6^3-y 0^3 := by unfold N; rw [values_eq hc]; rfl
  change (∃ z : ℤ, z^3=y 4^3+y 6^3-y 0^3) ↔ N-(⌊iterate (N:ℚ) u n⌋ : ℤ)^3 = 0
  rw [←eq,floor_candidate z.2.2 q.2 thin]
  change (⌊iterate (N:ℚ) u n⌋ : ℤ)^3=N ↔ N-(⌊iterate (N:ℚ) u n⌋ : ℤ)^3=0
  omega

/-- Equality of the two tangent estimates is an explicit equation,
independent of the choice of projective normalization. -/
theorem tangent_difference {N a b : ℚ} (an : a ≠ 0) (bn : b ≠ 0) :
    3*a^2*b^2*(upper N a-upper N b) =
      (a-b)*(2*a^2*b^2-N*(a+b)) := by
  unfold upper lower
  field_simp
  ring

/-- The equal-estimate specialization of a full grid maps to a fixed
Mordell curve. This is a calculation of the map, with no rank input. -/
theorem resonance_mordell {z a b : ℚ} (ap : 0 < a) (bp : 0 < b) (zp : 0 < z)
    (ab : a ≠ b) (same : upper (z^3) a = upper (z^3) b) :
    (2*(a/b)+1)^2 = (2*(a/z))^3+1 ∧ 1 < 2*(a/b)+1 ∧ 2*(a/b)+1 ≠ 3 := by
  have d := tangent_difference (N:=z^3) ap.ne' bp.ne'
  rw [same,sub_self,mul_zero] at d
  have e := (mul_eq_zero.mp d.symm).resolve_left (sub_ne_zero.mpr ab)
  refine ⟨?_,by have h := div_pos ap bp; linarith,?_⟩
  · field_simp
    linear_combination -4*a*e
  · intro eq
    have h : a/b=1 := by linarith only [eq]
    exact ab (by simpa using (div_eq_iff bp.ne').mp h)

/-- The positive part of the fixed Mordell curve has one rational
point, by the existing two-isogeny descent. -/
theorem positive_mordell {X Y : ℚ} (xp : 0 < X) (yp : 0 < Y) (curve : Y^2=X^3+1) :
    X=2 ∧ Y=3 := by
  have p : 0 < X+1 := by linarith
  have e : (X+1)^2-3*(X+1)+3=(X+1)*(Y/(X+1))^2 := by
    field_simp [p.ne']
    linear_combination -curve
  have xx : X=2 := by
    rcases CubeProgressions.descent_abscissae p e with q | q <;> linarith only [q,xp]
  have eq : (Y-3)*(Y+3)=0 := by
    rw [xx] at curve
    linear_combination curve
  exact ⟨xx,sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))⟩

/-- Coincident estimates from two distinct positive known roots rule out
the ninth rational cube. No ordering of the anchors is required. -/
theorem tangent_collision_not_cube {N a b : ℚ} (np : 0 < N) (ap : 0 < a) (bp : 0 < b)
    (ab : a ≠ b) (same : upper N a=upper N b) :
    ¬ ∃ z : ℚ, z^3=N := by
  rintro ⟨z,rfl⟩
  have zp : 0 < z := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    (by simpa using np : (0:ℚ)^3 < z^3)
  obtain ⟨curve,yp,other⟩ := resonance_mordell ap bp zp ab same
  exact other (positive_mordell (by positivity) (by linarith only [yp]) curve).2

#print axioms upper_error
#print axioms upper_valid
#print axioms lower_valid
#print axioms initial_valid
#print axioms contraction
#print axioms iterate_width
#print axioms short_bracket
#print axioms floor_candidate
#print axioms corner_rounding
#print axioms tangent_difference
#print axioms resonance_mordell
#print axioms positive_mordell
#print axioms tangent_collision_not_cube

end OMA.SemiMagicCubes.WholeSquareNinthCornerApprox
