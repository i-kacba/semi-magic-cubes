import SlopeInertGapValuation
import DeterminantCredit

/-! Common projective directions of root slopes at inert primes dividing a gap ratio,
its denominator or its difference from one. -/

namespace OMA.SemiMagicCubes.SlopeInertGapDirections

open RowSlopeSquare SlopeInertGapValuation

/-- Least nonnegative exponent of the required parity whose triple is at least e, for e≥0. -/
def depth (e : ℤ) := (e/3+e%3).toNat

theorem depth_le_iff {e : ℤ} (he : 0≤e) {a : ℤ} (parity : Even (e-a)) :
    (depth e:ℤ)≤a ↔ e≤3*a := by
  obtain ⟨x,h⟩ := parity
  unfold depth
  omega

private theorem positive_depth {a b : ℤ} (h : CompatibleOrders a b) (hb : 0 < b) :
    (depth b:ℤ)≤a := by
  have ha : 0≤a := by by_contra! h'; have := h.2.1 h'.le; omega
  exact (depth_le_iff hb.le h.2.2).mpr (h.1 ha).2

private theorem negative_orders {a b : ℤ} (h : CompatibleOrders a b) :
    CompatibleOrders (-a) (-b) := by
  obtain ⟨pos,neg,k,hk⟩ := h
  refine ⟨fun x => ?_,fun x => ?_,⟨-k,by omega⟩⟩
  · have := neg (by omega)
    omega
  · have := pos (by omega)
    omega

def exponent (p : ℕ) (β : ℚ) : ℕ :=
  let v := padicValRat p β
  if 0<v then depth v else if v<0 then depth (-v) else depth (max 0 (padicValRat p (1-β)))

def coordinate (p : ℕ) (β q : ℚ) : ℤ :=
  if 0<padicValRat p β then q.num else if padicValRat p β<0 then q.den else (q.den:ℤ)-q.num

private theorem dvd_num {p : ℕ} [Fact p.Prime] {q : ℚ} {e : ℕ} (h : (e:ℤ)≤padicValRat p q) :
    (p:ℤ)^e ∣ q.num := by
  rw [padicValRat_def] at h
  rw [padicValInt_dvd_iff]
  right
  omega

private theorem dvd_den {p : ℕ} [Fact p.Prime] {q : ℚ} {e : ℕ} (h : (e:ℤ)≤ -padicValRat p q) :
    (p:ℤ)^e ∣ (q.den:ℤ) := by
  rw [padicValRat_def] at h
  rw [padicValInt_dvd_iff,padicValInt.of_nat]
  right
  omega

private theorem dvd_complement {p : ℕ} [Fact p.Prime] {q : ℚ} {e : ℕ}
    (qn : 1-q≠0) (h : (e:ℤ)≤padicValRat p (1-q)) :
    (p:ℤ)^e ∣ (q.den:ℤ)-q.num := by
  have de : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have eq : (((q.den:ℤ)-q.num:ℤ):ℚ)=(1-q)*q.den := by
    push_cast
    rw [sub_mul,one_mul,q.mul_den_eq_num]
  have v := congrArg (padicValRat p) eq
  rw [padicValRat.mul qn de,padicValRat.of_int,padicValRat.of_nat] at v
  rw [padicValInt_dvd_iff]
  right
  omega

/-- All slopes of rows with these fixed gaps have a common homogeneous coordinate zero
mod p^exponent. The choice of coordinate depends only on H/K. -/
theorem row_coordinate {p : ℕ} [Fact p.Prime] (hi : p%3=2) {H K q : ℚ}
    (kn : K≠0) (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1) :
    (p:ℤ)^exponent p (H/K) ∣ coordinate p (H/K) q := by
  obtain ⟨v,w⟩ := row_orders hi qp q1 row
  have eq : (K-H)/K=1-H/K := by field_simp
  rw [eq] at w
  unfold exponent coordinate
  dsimp only
  split_ifs with a b
  · exact dvd_num (positive_depth v a)
  · exact dvd_den (positive_depth (negative_orders v) (neg_pos.mpr b))
  · by_cases c : 0<padicValRat p (1-H/K)
    · rw [max_eq_right c.le]
      exact dvd_complement (sub_pos.mpr q1).ne' (positive_depth w c)
    · simp [max_eq_left (le_of_not_gt c),depth]

theorem pair_power {p : ℕ} [Fact p.Prime] (hi : p%3=2) {H K q r : ℚ}
    (kn : K≠0) (qp : 0 < q) (q1 : q < 1) (rp : 0 < r) (r1 : r < 1)
    (qr : HasRow H K q 1) (rr : HasRow H K r 1) :
    (p:ℤ)^exponent p (H/K) ∣ r.num*q.den-q.num*r.den := by
  have a := row_coordinate hi kn qp q1 qr
  have b := row_coordinate hi kn rp r1 rr
  unfold coordinate at a b
  split_ifs at a b with z h
  · exact dvd_sub (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_left a _)
  · exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  · rw [show r.num*(q.den:ℤ)-q.num*(r.den:ℤ)=r.num*((q.den:ℤ)-q.num)-q.num*((r.den:ℤ)-r.num) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

def modulus (S : Finset ℕ) (β : ℚ) : ℕ := ∏ p ∈ S, p^exponent p β

theorem joint_power {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p) (hi : ∀ p ∈ S, p%3=2)
    {H K q r : ℚ} (kn : K≠0) (qp : 0 < q) (q1 : q < 1) (rp : 0 < r) (r1 : r < 1)
    (qr : HasRow H K q 1) (rr : HasRow H K r 1) :
    (modulus S (H/K):ℤ) ∣ r.num*q.den-q.num*r.den := by
  unfold modulus
  push_cast
  apply DeterminantCredit.combine_primes _ pr
  intro p h
  let _ : Fact p.Prime := ⟨pr p h⟩
  exact pair_power (hi p h) kn qp q1 rp r1 qr rr

/-- At scale 133 both permitted dyadic orders of the normalized root slope occur. -/
theorem scale133_dyadic :
    (∀ q : ℚ, 0 < q → q < 1 → HasRow 152551 8727992 q 1 →
      padicValRat 2 q = -1 ∨ padicValRat 2 q = -3) ∧
    HasRow 152551 8727992 (31/182) 1 ∧ padicValRat 2 (31/182) = -1 ∧
    HasRow 152551 8727992 (1/8) 1 ∧ padicValRat 2 (1/8) = -3 := by
  refine ⟨?_,⟨24,182,by norm_num,by norm_num,by norm_num,by norm_num⟩,by decide +kernel,
    ⟨115/3,168,by norm_num,by norm_num,by norm_num,by norm_num⟩,by decide +kernel⟩
  intro q qp q1 row
  have h := (row_orders (p:=2) (by decide) qp q1 row).1
  rw [show padicValRat 2 (152551/8727992) = -3 by decide +kernel] at h
  obtain ⟨pos,neg,k,e⟩ := h
  by_cases z : 0≤padicValRat 2 q
  · have := pos z
    omega
  · have := neg (by omega)
    omega

#print axioms depth_le_iff
#print axioms row_coordinate
#print axioms pair_power
#print axioms joint_power
#print axioms scale133_dyadic

end OMA.SemiMagicCubes.SlopeInertGapDirections
