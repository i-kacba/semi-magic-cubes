import WholeSquareMovingUnits

/-! The four anchored multiplicative quotients of an additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleTorus

open ResearchClaims WholeSquareProjectiveUniform Polynomial

def quotient (g : Grid ℚ) (i j : Fin 3) : ℚ := g i j / (g i 0 * g 0 j)

def complement (x : ℚ) : ℚ := 1 - 1 / x^3

def determinant (A B C D : ℚ) : Prop := (1-A)*(1-D) = (1-B)*(1-C)

def Ordered (A B C D : ℚ) : Prop :=
  0 < D ∧ D < B ∧ D < C ∧ B < A ∧ C < A ∧ A < 1

/-- The factorization and its converse at each cell of a normalized grid. -/
theorem complement_iff {x y z : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1-(z/(x*y))^3 = complement x * complement y ↔ z^3+1=x^3+y^3 := by
  unfold complement
  rw [div_pow, mul_pow]
  constructor <;> intro H
  · field_simp [hx, hy] at H
    linear_combination -H
  · field_simp [hx, hy]
    linear_combination -H

/-- A nonzero complement entry identifies the one free scale on a fibre. -/
theorem fibre_factors {L M N P t u v w : ℚ} (ht : t ≠ 0) (hL : L ≠ 0)
    (eL : L=t*v) (eM : M=t*w) (eN : N=u*v) (eP : P=u*w) :
    u=(N/L)*t ∧ v=L/t ∧ w=M/t ∧ L*P=M*N := by
  have v0 : v ≠ 0 := by
    intro z
    apply hL
    simp [eL, z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eN,eL]
    field_simp [ht,v0]
  · exact (eq_div_iff ht).2 (by simpa [mul_comm] using eL.symm)
  · exact (eq_div_iff ht).2 (by simpa [mul_comm] using eM.symm)
  · rw [eL,eM,eN,eP]
    ring

/-- Every parameter in the fibre formula reconstructs the prescribed
complement matrix. This equality is independent of root extraction. -/
theorem fibre_factorization {L M N P t : ℚ} (ht : t ≠ 0) (hL : L ≠ 0)
    (hdet : L*P=M*N) :
    t*(L/t)=L ∧ t*(M/t)=M ∧ ((N/L)*t)*(L/t)=N ∧ ((N/L)*t)*(M/t)=P := by
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [ht,hL]
  linarith only [hdet]

theorem zero_factors {K : Type*} [Field K] {a b : Fin 2 → K}
    (h : ∀ i j, a i*b j=0) : (∀ i, a i=0) ∨ (∀ j, b j=0) := by
  by_cases z : ∀ i, a i=0
  · exact Or.inl z
  · push Not at z
    obtain ⟨i,hi⟩ := z
    exact Or.inr fun j => (mul_eq_zero.mp (h i j)).resolve_left hi

/-- Every full sorted rational grid maps into the ordered determinant
threefold. The two middle quotient coordinates may agree. -/
theorem grid_shape {g : Grid ℚ} (hg : g ∈ normalized) :
    Ordered ((quotient g 1 1)^3) ((quotient g 1 2)^3) ((quotient g 2 1)^3) ((quotient g 2 2)^3) ∧
    determinant ((quotient g 1 1)^3) ((quotient g 1 2)^3) ((quotient g 2 1)^3) ((quotient g 2 2)^3) := by
  have pos := hg.1.2.1
  have cp := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3))
  have small : (0 : Fin 3) < 1 := by decide
  have large : (1 : Fin 3) < 2 := by decide
  have r1 : 1 < g 1 0 := hg.2 ▸ hg.1.2.2.2.1 0 small
  have c1 : 1 < g 0 1 := hg.2 ▸ hg.1.2.2.1 0 small
  have complMono {a b : ℚ} (ap : 0 < a) (ab : a < b) : complement a < complement b := by
    unfold complement
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (pow_pos ap _) (cp ab)) _
  have row : complement (g 1 0) < complement (g 2 0) :=
    complMono (pos 1 0) (hg.1.2.2.2.1 0 large)
  have col : complement (g 0 1) < complement (g 0 2) :=
    complMono (pos 0 1) (hg.1.2.2.1 0 large)
  have a : 0 < complement (g 1 0) := by
    have := complMono (by norm_num : (0:ℚ)<1) r1
    norm_num [complement] at this ⊢
    exact this
  have b : 0 < complement (g 0 1) := by
    have := complMono (by norm_num : (0:ℚ)<1) c1
    norm_num [complement] at this ⊢
    exact this
  have ap := a.trans row
  have bp := b.trans col
  have fac (i j : Fin 3) : 1-(quotient g i j)^3 = complement (g i 0) * complement (g 0 j) :=
    (complement_iff (pos i 0).ne' (pos 0 j).ne').2 (by simpa [hg.2] using hg.1.2.2.2.2 i j)
  have dpos : 0 < ((quotient g 2 2)^3) :=
    pow_pos (div_pos (pos 2 2) (mul_pos (pos 2 0) (pos 0 2))) _
  have e₁ := mul_lt_mul_of_pos_right row bp
  have e₂ := mul_lt_mul_of_pos_left col ap
  have e₃ := mul_lt_mul_of_pos_left col a
  have e₄ := mul_lt_mul_of_pos_right row b
  have e₅ := mul_pos a b
  refine ⟨⟨dpos, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · linarith only [fac 2 2, fac 1 2, e₁]
  · linarith only [fac 2 2, fac 2 1, e₂]
  · linarith only [fac 1 2, fac 1 1, e₃]
  · linarith only [fac 2 1, fac 1 1, e₄]
  · linarith only [fac 1 1, e₅]
  · unfold determinant
    rw [fac 1 1, fac 1 2, fac 2 1, fac 2 2]
    ring

theorem product_order {A B C D : ℚ} (h : Ordered A B C D)
    (hd : determinant A B C D) : A*D < B*C := by
  obtain ⟨_,_,_,hb,hc,ha⟩ := h
  have H := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hc)
  have eq : (A-B)*(A-C) = (1-A)*(B*C-A*D) := by
    unfold determinant at hd
    linear_combination -A*hd
  rw [eq] at H
  exact sub_pos.mp (pos_of_mul_pos_right H (sub_nonneg.mpr ha.le))

/-- The ordered determinant relation cannot hold on rational powers of
one rational base. After shifting the least exponent, the largest term
is unique and makes a monic polynomial. -/
theorem no_power_shape {q : ℚ} (q0 : 0 < q) (q1 : q < 1) {a b c d : ℕ}
    (h : Ordered (q^a) (q^b) (q^c) (q^d))
    (e : determinant (q^a) (q^b) (q^c) (q^d)) : False := by
  have st := pow_right_strictAnti₀ q0 q1
  have ab : a < b := st.lt_iff_gt.mp h.2.2.2.1
  have ac : a < c := st.lt_iff_gt.mp h.2.2.2.2.1
  have bd : b < d := st.lt_iff_gt.mp h.2.1
  have cd : c < d := st.lt_iff_gt.mp h.2.2.1
  have sm : b+c < a+d := st.lt_iff_gt.mp (by simpa only [pow_add] using product_order h e)
  let Q : ℤ[X] := X^(b-a)+X^(c-a)-X^(d-a)-X^(b+c-a)-C 1
  let P : ℤ[X] := X^d+Q
  have dx {n : ℕ} (hn : n < d) : degree (X^n : ℤ[X]) < (d : WithBot ℕ) := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hn
  have dc : degree (C (1 : ℤ)) < (d : WithBot ℕ) := by
    rw [degree_C (by decide : (1 : ℤ) ≠ 0)]
    exact WithBot.coe_lt_coe.mpr (show 0 < d by omega)
  have a0 : 0 < a := by
    apply st.lt_iff_gt.mp
    simpa using h.2.2.2.2.2
  have deg : degree Q < (d : WithBot ℕ) := by
    unfold Q
    have h₁ := (degree_add_le (X^(b-a) : ℤ[X]) (X^(c-a))).trans_lt
      (max_lt (dx (by omega)) (dx (by omega)))
    have h₂ := (degree_sub_le _ (X^(d-a) : ℤ[X])).trans_lt (max_lt h₁ (dx (by omega)))
    have h₃ := (degree_sub_le _ (X^(b+c-a) : ℤ[X])).trans_lt (max_lt h₂ (dx (by omega)))
    exact (degree_sub_le _ _).trans_lt (max_lt h₃ dc)
  have ep : aeval q P = 0 := by
    simp [P,Q]
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero a q0.ne')
    simp only [mul_add,mul_sub,mul_one,← pow_add,
      Nat.add_sub_of_le ab.le,Nat.add_sub_of_le ac.le,Nat.add_sub_of_le (ab.trans bd).le,
      Nat.add_sub_of_le (show a ≤ b+c by omega)]
    unfold determinant at e
    rw [pow_add, pow_add]
    linear_combination e
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic (monic_X_pow_add deg : P.Monic) ep
  change q = (z : ℚ) at hz
  rw [hz] at q0 q1
  have z0 : 0 < z := by exact_mod_cast q0
  have z1 : z < 1 := by exact_mod_cast q1
  omega

/-- Cyclic-group formulation for the image of the whole rational grid. -/
theorem no_cyclic_grid {g : Grid ℚ} (hg : g ∈ normalized) {q : ℚ} (q0 : 0 < q) (q1 : q < 1)
    (h : ∀ i j, ∃ n : ℤ, (quotient g i j)^3 = q^n) : False := by
  obtain ⟨a,ha⟩ := h 1 1
  obtain ⟨b,hb⟩ := h 1 2
  obtain ⟨c,hc⟩ := h 2 1
  obtain ⟨d,hd⟩ := h 2 2
  have ⟨ord,det⟩ := grid_shape hg
  rw [ha,hb,hc,hd] at ord det
  have st := zpow_right_strictAnti₀ q0 q1
  have a0 : 0 ≤ a := (st.lt_iff_gt.mp (by simpa using ord.2.2.2.2.2)).le
  have b0 : 0 ≤ b := a0.trans (st.lt_iff_gt.mp ord.2.2.2.1).le
  have c0 : 0 ≤ c := a0.trans (st.lt_iff_gt.mp ord.2.2.2.2.1).le
  have d0 : 0 ≤ d := b0.trans (st.lt_iff_gt.mp ord.2.1).le
  have qa : q^a.toNat=q^a := by rw [← zpow_natCast,Int.toNat_of_nonneg a0]
  have qb : q^b.toNat=q^b := by rw [← zpow_natCast,Int.toNat_of_nonneg b0]
  have qc : q^c.toNat=q^c := by rw [← zpow_natCast,Int.toNat_of_nonneg c0]
  have qd : q^d.toNat=q^d := by rw [← zpow_natCast,Int.toNat_of_nonneg d0]
  exact no_power_shape (a := a.toNat) (b := b.toNat) (c := c.toNat) (d := d.toNat)
    q0 q1 (by rwa [qa,qb,qc,qd]) (by rwa [qa,qb,qc,qd])

/-- Two points on the same difference cubic give positive ordered rational
quotients. Choosing infinitely many such points is a separate elliptic input. -/
theorem difference_shapes {x b y d : ℚ} (hd : 0 < d) (hdb : d < b) (hb : b < 1)
    (hx : x^3-b^3=7) (hy : y^3-d^3=7) :
    Ordered ((x/2)^3) (b^3) ((y/2)^3) (d^3) ∧
      determinant ((x/2)^3) (b^3) ((y/2)^3) (d^3) := by
  have cp := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3))
  have bd := cp hdb
  have b1 : b^3 < 1 := by simpa using cp hb
  have d1 := bd.trans b1
  have ex : (x/2)^3=(7+b^3)/8 := by ring_nf at hx ⊢; linarith
  have ey : (y/2)^3=(7+d^3)/8 := by ring_nf at hy ⊢; linarith
  rw [ex,ey]
  unfold Ordered determinant
  refine ⟨⟨pow_pos hd _, bd, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals linarith only [b1,d1,bd]

/-- Two private primes in the eight-root family also have simple roots,
as detected by a nonzero first difference divided by the prime. -/
theorem private_simple_roots :
    let F := WholeSquareMovingUnits.rawRoot
    (F 17 1 - F 0 1) % 17^2 ≠ 0 ∧ (F 29 5 - F 0 5) % 29^2 ≠ 0 := by
  decide +kernel

/-- Two unit coordinate directions cannot both be approximated to
precision strictly smaller than one half by points of a common line. -/
theorem line_separation {a b c d : ℝ} (h : a*d=b*c)
    (ha : |a-1| < 1/2) (hb : |b| < 1/2) (hc : |c| < 1/2) (hd : |d-1| < 1/2) : False := by
  have ap : 1/2 < a := by linarith only [(abs_lt.mp ha).1]
  have dp : 1/2 < d := by linarith only [(abs_lt.mp hd).1]
  have big : (1/2)*(1/2) < a*d := mul_lt_mul_of_pos_left dp (by norm_num) |>.trans
    (mul_lt_mul_of_pos_right ap (by linarith))
  have small : |b*c| < (1/2)*(1/2) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hb.le (abs_nonneg c)).trans_lt
      (mul_lt_mul_of_pos_left hc (by norm_num))
  exact (not_lt_of_ge ((le_abs_self (b*c)).trans small.le)) (h ▸ big)

#print axioms complement_iff
#print axioms fibre_factors
#print axioms fibre_factorization
#print axioms zero_factors
#print axioms grid_shape
#print axioms product_order
#print axioms no_power_shape
#print axioms no_cyclic_grid
#print axioms difference_shapes
#print axioms private_simple_roots
#print axioms line_separation

end OMA.SemiMagicCubes.WholeSquareRectangleTorus
