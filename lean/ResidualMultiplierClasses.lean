import ResidualRowDenominator
import ExclusiveDiagonalSignatureRow

/-! # The residual multiplier and the class of a scale-133 row

`ResidualRowDenominator.residual_multiplier` gives `3h = e·R³` with `e ∣ 3·gcd(H, K)` and
`R = w / ∏ Pᵢ`, and `ExclusiveDiagonalSignatureRow.row_seven` puts the twists `(A, B, C)` among
seven classes. With `b - a = h·A·P₀³` this gives `27·(b - a) = 9eA·(R·P₀)³`, and likewise for
the other two steps. Since `27` and `(R·P₀)³` are cubes, the cube class of every step at a prime
`l ≡ 1 (mod 3)` is the class of the explicit number `9eA`, `9eB` or `9eC`, with no unknown shift
for `h`. The certified residue enumeration `rowCheck_spec` covers every chart of the row,
including `l ∣ w` and the cases where two roots agree modulo `l`. At `l = 7` and `l = 19` this
leaves exactly fourteen pairs `(e, (A, B, C))`. -/

namespace OMA.SemiMagicCubes.ResidualMultiplierClasses

open RowLabelDenominators ExclusiveDiagonalSignature

/-- The actual step classes of a primitive scale-133 row form a triple of `al`. -/
theorem actual_triple {l a b c w : ℕ} {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))} (gd : Good l)
    (o0 : sigOK l 152551 = true) (o1 : sigOK l 8575441 = true) (o2 : sigOK l 8727992 = true)
    (n0 : ¬ l ^ 3 ∣ 152551) (n1 : ¬ l ^ 3 ∣ 8575441) (n2 : ¬ l ^ 3 ∣ 8727992)
    (hrow : rowCheck l al = true)
    (hab : a < b) (hbc : b < c) (hw : 0 < w) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) :
    ∃ T ∈ al, HasSig l (b - a) T.1.1 T.1.2 ∧ HasSig l (c - b) T.2.1.1 T.2.1.2 ∧
      HasSig l (c - a) T.2.2.1 T.2.2.2 := by
  have hl := gd.prime
  have lpos := hl.pos
  have hcb : c ^ 3 = b ^ 3 + 8575441 * w ^ 3 := by rw [hc, hb]; ring
  have copl : ¬ (l ∣ a ∧ l ∣ w) := fun ⟨x, y⟩ => by
    have d := Nat.dvd_gcd x y
    rw [cop.gcd_eq_one] at d
    exact hl.not_dvd_one d
  have nab : ¬ (l ∣ a ∧ l ∣ b) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · exact copl ⟨x, hlw⟩
    · exact n0 (cube_dvd hl hb hlw x y)
  have nac : ¬ (l ∣ a ∧ l ∣ c) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · exact copl ⟨x, hlw⟩
    · exact n2 (cube_dvd hl hc hlw x y)
  have nbc : ¬ (l ∣ b ∧ l ∣ c) := fun ⟨x, y⟩ => by
    by_cases hlw : l ∣ w
    · have d := Nat.dvd_sub (dvd_pow x (by norm_num : (3 : ℕ) ≠ 0))
        (dvd_mul_of_dvd_right (dvd_pow hlw (by norm_num : (3 : ℕ) ≠ 0)) 152551)
      rw [hb, Nat.add_sub_cancel] at d
      exact copl ⟨hl.dvd_of_dvd_pow d, hlw⟩
    · exact n1 (cube_dvd hl hcb hlw x y)
  have sAB := sig_diff gd hab hw hb (sigN_spec o0) nab
  have sBC := sig_diff gd hbc hw hcb (sigN_spec o1) nbc
  have sAC := sig_diff gd (hab.trans hbc) hw hc (sigN_spec o2) nac
  have mm := fun x => Nat.mod_modEq x l
  have eb : (b % l) ^ 3 % l = ((a % l) ^ 3 + 152551 * (w % l) ^ 3) % l := by
    calc (b % l) ^ 3 ≡ b ^ 3 [MOD l] := (mm b).pow 3
      _ = a ^ 3 + 152551 * w ^ 3 := hb
      _ ≡ (a % l) ^ 3 + 152551 * (w % l) ^ 3 [MOD l] :=
        (((mm a).pow 3).add (((mm w).pow 3).mul_left 152551)).symm
  have ec : (c % l) ^ 3 % l = ((a % l) ^ 3 + 8727992 * (w % l) ^ 3) % l := by
    calc (c % l) ^ 3 ≡ c ^ 3 [MOD l] := (mm c).pow 3
      _ = a ^ 3 + 8727992 * w ^ 3 := hc
      _ ≡ (a % l) ^ 3 + 8727992 * (w % l) ^ 3 [MOD l] :=
        (((mm a).pow 3).add (((mm w).pow 3).mul_left 8727992)).symm
  have r0 := fun {x y : ℕ} (hxy : ¬ (l ∣ x ∧ l ∣ y)) =>
    fun (h0 : x % l = 0 ∧ y % l = 0) => hxy ⟨Nat.dvd_of_mod_eq_zero h0.1, Nat.dvd_of_mod_eq_zero h0.2⟩
  have hT := rowCheck_spec hrow (Nat.mod_lt a lpos) (Nat.mod_lt w lpos) (Nat.mod_lt b lpos)
    (Nat.mod_lt c lpos) (r0 copl) eb ec (r0 nab) (r0 nbc) (r0 nac)
  rw [diffSig_mod, diffSig_mod, diffSig_mod] at hT
  exact ⟨_, hT, sAB, sBC, sAC⟩

/-- `27·step = n·m³` fixes the class of `step` as the class of the explicit number `n`. -/
theorem step_sig {l step n m : ℕ} (gd : Good l) (hs : 0 < step) (hm : 0 < m)
    (h27 : 27 * step = n * m ^ 3) (hn : sigOK l n = true) :
    HasSig l step (sigN l n).1 (sigN l n).2 := by
  have hl := gd.prime
  have lpos := hl.pos
  obtain ⟨k, c, hk⟩ := sig_exists hl hs
  have left := sig_mul hl (sig_cube gd (by norm_num : 0 < 3)) hk
  have right := sig_mul hl (sigN_spec hn) (sig_cube gd hm)
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num, h27] at left
  obtain ⟨u1, u2⟩ := sig_unique hl left right
  obtain ⟨kl, cl⟩ := sig_lt lpos hk
  obtain ⟨kl', cl'⟩ := sig_lt lpos (sigN_spec hn)
  simp only [Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one, Nat.mod_eq_of_lt kl,
    Nat.mod_eq_of_lt cl, Nat.mod_eq_of_lt kl', Nat.mod_eq_of_lt cl'] at u1 u2
  rw [u1, u2] at hk
  exact hk

/-- At a good prime with a row certificate, the classes of `9eA, 9eB, 9eC` form a triple of
`al`. -/
theorem local_triple {l a b c w h e A B C P0 P1 P2 R : ℕ}
    {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))} (gd : Good l)
    (o0 : sigOK l 152551 = true) (o1 : sigOK l 8575441 = true) (o2 : sigOK l 8727992 = true)
    (n0 : ¬ l ^ 3 ∣ 152551) (n1 : ¬ l ^ 3 ∣ 8575441) (n2 : ¬ l ^ 3 ∣ 8727992)
    (hrow : rowCheck l al = true)
    (hab : a < b) (hbc : b < c) (hw : 0 < w) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3)
    (hR : 0 < R) (q0 : 0 < P0) (q1 : 0 < P1) (q2 : 0 < P2) (h3 : 3 * h = e * R ^ 3)
    (e0 : b - a = h * (A * P0 ^ 3)) (e1 : c - b = h * (B * P1 ^ 3))
    (e2 : c - a = h * (C * P2 ^ 3))
    (s0 : sigOK l (9 * e * A) = true) (s1 : sigOK l (9 * e * B) = true)
    (s2 : sigOK l (9 * e * C) = true) :
    (sigN l (9 * e * A), sigN l (9 * e * B), sigN l (9 * e * C)) ∈ al := by
  have hl := gd.prime
  obtain ⟨T, hT, tA, tB, tC⟩ := actual_triple gd o0 o1 o2 n0 n1 n2 hrow hab hbc hw cop hb hc
  have key : ∀ X P : ℕ, 27 * (h * (X * P ^ 3)) = 9 * e * X * (R * P) ^ 3 := fun X P => by
    calc 27 * (h * (X * P ^ 3)) = 9 * X * P ^ 3 * (3 * h) := by ring
      _ = 9 * e * X * (R * P) ^ 3 := by rw [h3]; ring
  have dA := step_sig gd (Nat.sub_pos_of_lt hab) (Nat.mul_pos hR q0) (by rw [e0]; exact key A P0) s0
  have dB := step_sig gd (Nat.sub_pos_of_lt hbc) (Nat.mul_pos hR q1) (by rw [e1]; exact key B P1) s1
  have dC := step_sig gd (Nat.sub_pos_of_lt (hab.trans hbc)) (Nat.mul_pos hR q2)
    (by rw [e2]; exact key C P2) s2
  obtain ⟨uA1, uA2⟩ := sig_unique hl dA tA
  obtain ⟨uB1, uB2⟩ := sig_unique hl dB tB
  obtain ⟨uC1, uC2⟩ := sig_unique hl dC tC
  have hEq : (sigN l (9 * e * A), sigN l (9 * e * B), sigN l (9 * e * C)) = T :=
    Prod.ext (Prod.ext uA1 uA2) (Prod.ext (Prod.ext uB1 uB2) (Prod.ext uC1 uC2))
  rw [hEq]
  exact hT

/- ## The finite certificate -/

/-- The divisors of `3·gcd(152551, 8727992) = 399`. -/
def divs : List ℕ := [1, 3, 7, 19, 21, 57, 133, 399]

/-- The fourteen pairs `(e, (A, B, C))` left by the exact classes at 7 and 19. -/
def joint : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 151, 26), (3, 1, 151, 26), (1, 7, 1, 8), (3, 7, 1, 8), (7, 1, 7, 8), (21, 1, 7, 8),
    (1, 31, 151, 182), (3, 31, 151, 182), (1, 37, 1, 38), (3, 37, 1, 38), (1, 4921, 1, 8),
    (3, 4921, 1, 8), (133, 1147, 64477, 65624), (399, 1147, 64477, 65624)]

/-- The three explicit numbers have computable classes at `l`. -/
def sigsOK (l e : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  sigOK l (9 * e * t.1) && sigOK l (9 * e * t.2.1) && sigOK l (9 * e * t.2.2)

/-- The class triple of `(9eA, 9eB, 9eC)` is a row triple at `l`. -/
def passOK (l : ℕ) (al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (e : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  al.contains (sigN l (9 * e * t.1), sigN l (9 * e * t.2.1), sigN l (9 * e * t.2.2))

/-- For every class of `seven` and every divisor `e` of 399, both tests pass exactly when
`(e, class)` is in `joint`. -/
theorem certificate : seven.all (fun t => divs.all fun e =>
    sigsOK 7 e t && sigsOK 19 e t &&
      ((passOK 7 allowed7 e t && passOK 19 allowed19 e t) == joint.contains (e, t))) = true := by
  decide +kernel

theorem divs_of {e : ℕ} (he : e ∣ 399) : e ∈ divs := by
  have key : ∀ e < 400, e ∣ 399 → e ∈ divs := by decide +kernel
  exact key e (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) he)) he

theorem gcd399 : 3 * Nat.gcd 152551 8727992 = 399 := by norm_num

/- ## Rows -/

/-- The local test at a good prime with a row certificate, for an actual scale-133 row. -/
theorem row_pass {l : ℕ} {al : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))} (gd : Good l)
    (o0 : sigOK l 152551 = true) (o1 : sigOK l 8575441 = true) (o2 : sigOK l 8727992 = true)
    (n0 : ¬ l ^ 3 ∣ 152551) (n1 : ¬ l ^ 3 ∣ 8575441) (n2 : ¬ l ^ 3 ∣ 8727992)
    (hrow : rowCheck l al = true) (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) {e : ℕ}
    (h3 : 3 * r.differences.h = e * (r.w / ∏ i : Fin 4, r.rootDen i) ^ 3)
    (hs : sigsOK l e (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) = true) :
    passOK l al e (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) = true := by
  have pos : 0 < r.w / ∏ i : Fin 4, r.rootDen i := Nat.div_pos (Nat.le_of_dvd r.hw r.product_dvd)
    (Finset.prod_pos fun i _ => r.rootDen_pos i)
  set s := r.differences
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have q0 : s.q = s.twist 0 * r.rootDen 0 ^ 3 := s.step_eq_twist 0
  have q1 : s.t = s.twist 1 * r.rootDen 1 ^ 3 := s.step_eq_twist 1
  have q2 : s.v = s.twist 2 * r.rootDen 2 ^ 3 := s.step_eq_twist 2
  have e0 : r.b - r.a = s.h * (s.twist 0 * r.rootDen 0 ^ 3) := by
    rw [← q0, s.b_eq, Nat.add_sub_cancel_left, mul_comm]
  have e1 : r.c - r.b = s.h * (s.twist 1 * r.rootDen 1 ^ 3) := by
    rw [← q1, s.c_eq, Nat.add_sub_cancel_left, mul_comm]
  have e2 : r.c - r.a = s.h * (s.twist 2 * r.rootDen 2 ^ 3) := by
    rw [← q2, s.c_eq_a, Nat.add_sub_cancel_left, mul_comm]
  rw [sigsOK, Bool.and_eq_true, Bool.and_eq_true] at hs
  obtain ⟨⟨s0, s1⟩, s2⟩ := hs
  exact List.contains_iff_mem.mpr (local_triple gd o0 o1 o2 n0 n1 n2 hrow r.ab r.bc r.hw r.cop
    hb hc pos (r.rootDen_pos 0) (r.rootDen_pos 1) (r.rootDen_pos 2) h3 e0 e1 e2 s0 s1 s2)

/-- **Joint list.** In a primitive scale-133 row with `3h = e·R³`, `e ∣ 3·gcd(H, K)`, the pair of
`e` and the twist class is one of the fourteen pairs of `joint`. -/
theorem multiplier_classes (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) {e : ℕ}
    (he : e ∣ 3 * r.H.gcd r.K)
    (h3 : 3 * r.differences.h = e * (r.w / ∏ i : Fin 4, r.rootDen i) ^ 3) :
    (e, r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ joint := by
  have hcl := ExclusiveDiagonalSignatureRow.row_seven r hH hK
  rw [hH, hK, gcd399] at he
  have cert := List.all_eq_true.mp (List.all_eq_true.mp certificate _ hcl) e (divs_of he)
  rw [Bool.and_eq_true, Bool.and_eq_true] at cert
  obtain ⟨⟨g7, g19⟩, hj⟩ := cert
  obtain ⟨a7, b7, c7, d7, e7, f7⟩ := gapsOK 7 (by decide)
  obtain ⟨a19, b19, c19, d19, e19, f19⟩ := gapsOK 19 (by decide)
  rw [beq_iff_eq, row_pass good7 a7 b7 c7 d7 e7 f7 row7 r hH hK h3 g7,
    row_pass good19 a19 b19 c19 d19 e19 f19 row19 r hH hK h3 g19, Bool.and_self] at hj
  exact List.contains_iff_mem.mp hj.symm

/-- With `residual_multiplier`: every primitive scale-133 row has a multiplier `e ∣ 399` with
`3h = e·R³`, and `(e, twists)` is one of the fourteen pairs of `joint`. -/
theorem residual_classes (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    ∃ e : ℕ, e ∣ 399 ∧ 3 * r.differences.h = e * (r.w / ∏ i : Fin 4, r.rootDen i) ^ 3 ∧
      (e, r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ joint := by
  obtain ⟨e, he, h3⟩ := ResidualRowDenominator.residual_multiplier r r.differences
  refine ⟨e, ?_, h3, multiplier_classes r hH hK he h3⟩
  rwa [hH, hK, gcd399] at he

end OMA.SemiMagicCubes.ResidualMultiplierClasses

#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.actual_triple
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.step_sig
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.local_triple
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.certificate
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.divs_of
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.gcd399
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.row_pass
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.multiplier_classes
#print axioms OMA.SemiMagicCubes.ResidualMultiplierClasses.residual_classes
