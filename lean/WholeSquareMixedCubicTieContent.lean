import WholeSquareMixedCubicTieGeometry
import WholeSquareBlackboard

/-! The exact global content of the difference of the two marked cubes. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicTieContent

open WholeSquareMixedCubicTieGeometry (middle)
open WholeSquareBlackboard (padicValInt_pow)

theorem reduced_relation {R S : ℚ} (h : S ≠ R) :
    middle R S = R+(1-R)^2/(S-R) ∧
    (1-middle R S)*(R-S) = (1-R)*(1-S) := by
  unfold middle
  have n : S-R ≠ 0 := sub_ne_zero.mpr h
  constructor <;> field_simp [n] <;> ring

def crossDifference (A B C D : ℤ) : ℤ := A^3*D^3-B^3*C^3

def crossNumerator (A B C D : ℤ) : ℤ := C^3*D^3-2*A^3*D^3+A^3*B^3

theorem clear_cross {A B C D d e U V : ℤ} (h : C^3-A^3=d*U^3)
    (j : D^3-B^3=e*V^3) :
    crossDifference A B C D = e*(C*V)^3-d*(D*U)^3 ∧
      crossNumerator A B C D+crossDifference A B C D=d*e*(U*V)^3 := by
  unfold crossDifference crossNumerator
  constructor
  · linear_combination C^3*j-D^3*h
  · calc
      _ = (C^3-A^3)*(D^3-B^3) := by ring
      _ = _ := by rw [h,j]; ring

theorem projective_fraction {A B C D : ℤ} (hc : C ≠ 0) (hd : D ≠ 0)
    (hΔ : crossDifference A B C D ≠ 0) :
    let R : ℚ := ((A:ℚ)/C)^3
    let S : ℚ := ((B:ℚ)/D)^3
    R-S = (crossDifference A B C D : ℚ)/((C*D : ℤ):ℚ)^3 ∧
    middle R S = -(crossNumerator A B C D : ℚ)/(crossDifference A B C D : ℚ) := by
  dsimp only
  have c : (C : ℚ) ≠ 0 := by exact_mod_cast hc
  have d : (D : ℚ) ≠ 0 := by exact_mod_cast hd
  have n : (crossDifference A B C D : ℚ) ≠ 0 := by exact_mod_cast hΔ
  have dif : ((A:ℚ)/C)^3-((B:ℚ)/D)^3 =
      (crossDifference A B C D : ℚ)/((C*D : ℤ):ℚ)^3 := by
    unfold crossDifference
    push_cast
    field_simp [c,d]
  refine ⟨dif,?_⟩
  have dif' : ((B:ℚ)/D)^3-((A:ℚ)/C)^3 =
      -(crossDifference A B C D : ℚ)/((C*D : ℤ):ℚ)^3 := by
    rw [neg_div,←dif]
    ring
  unfold middle
  rw [dif']
  have neq : (A:ℚ)^3*(D:ℚ)^3-(B:ℚ)^3*(C:ℚ)^3 ≠ 0 := by
    simpa [crossDifference] using n
  unfold crossDifference crossNumerator
  push_cast
  field_simp [c,d,neq]

private theorem abs_denominator {a t : ℤ} {b : ℚ} (tn : t ≠ 0)
    (h : b^3=(a:ℚ)/t) : t.natAbs = Int.gcd a t*b.den^3 := by
  have e := congrArg Rat.den h
  rw [Rat.den_pow,←Rat.divInt_eq_div,Rat.den_divInt,if_neg tn] at e
  rw [e,mul_comm]
  rw [Int.gcd_comm a t]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left t.natAbs a.natAbs)).symm

private theorem gcd_add_arg (P N : ℤ) : Int.gcd (-P) N = Int.gcd N (P+N) := by
  apply Nat.dvd_antisymm
  · rw [←Int.natCast_dvd_natCast]
    have h := Int.gcd_dvd_left (-P) N
    have j := Int.gcd_dvd_right (-P) N
    apply Int.dvd_coe_gcd j
    simpa only [show N - -P = P+N by ring] using dvd_sub j h
  · rw [←Int.natCast_dvd_natCast]
    have h := Int.gcd_dvd_left N (P+N)
    have j := Int.gcd_dvd_right N (P+N)
    apply Int.dvd_coe_gcd _ h
    simpa only [show N-(P+N) = -P by ring] using dvd_sub h j

/-- The actual cube denominator of the middle value accounts for everything
outside this gcd, including primes dividing either marked coefficient. -/
theorem global_content {A B C D d e U V : ℤ} {b : ℚ} (hc : C ≠ 0) (hd : D ≠ 0)
    (hΔ : crossDifference A B C D ≠ 0) (h : C^3-A^3=d*U^3)
    (j : D^3-B^3=e*V^3) (hb : b^3=middle (((A:ℚ)/C)^3) (((B:ℚ)/D)^3)) :
    (crossDifference A B C D).natAbs =
      Int.gcd (crossDifference A B C D) (d*e*(U*V)^3)*b.den^3 := by
  have f : b^3=((-crossNumerator A B C D : ℤ):ℚ)/(crossDifference A B C D : ℚ) := by
    simpa only [Int.cast_neg] using hb.trans (projective_fraction hc hd hΔ).2
  have e' := abs_denominator hΔ f
  rw [gcd_add_arg, (clear_cross h j).2] at e'
  exact e'

private theorem val_neg (p : ℕ) (x : ℤ) : padicValInt p (-x) = padicValInt p x := by
  simp [padicValInt]

theorem valuation_sub_int {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (an : a ≠ 0) (bn : b ≠ 0) (sn : a-b ≠ 0)
    (h : padicValInt p a ≠ padicValInt p b) :
    padicValInt p (a-b) = min (padicValInt p a) (padicValInt p b) := by
  have an' : (a : ℚ) ≠ 0 := by exact_mod_cast an
  have bn' : (-(b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr bn
  have sn' : (a : ℚ) + ((-b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sn
  have eq := padicValRat.add_eq_min (p := p) sn' an' bn' (by simpa [padicValRat.of_int] using h)
  have changeL : (a : ℚ) + ((-b : ℤ) : ℚ) = ((a-b : ℤ) : ℚ) := by push_cast; ring
  rw [changeL] at eq
  exact_mod_cast (by simpa only [padicValRat.of_int,val_neg,Nat.cast_min] using eq :
    ((padicValInt p (a-b) : ℕ) : ℤ) = ↑(min (padicValInt p a) (padicValInt p b)))

theorem primitive_denominator_auxiliary {A U C d : ℤ} (h : C^3-A^3=d*U^3)
    (prim : ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ A ∧ (p:ℤ) ∣ U ∧ (p:ℤ) ∣ C)) :
    Nat.Coprime C.natAbs U.natAbs := by
  by_contra hn
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd C.natAbs U.natAbs ≠ 1 from hn)
  have hc : (p:ℤ) ∣ C := Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_left _ _))
  have hu : (p:ℤ) ∣ U := Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_right _ _))
  have ha : (p:ℤ) ∣ A^3 := by
    rw [show A^3=C^3-d*U^3 by linear_combination -h]
    exact dvd_sub (dvd_pow hc (by decide)) (dvd_mul_of_dvd_right (dvd_pow hu (by decide)) _)
  exact prim p hp ⟨(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ha,hu,hc⟩

/-- In a normalized difference a prime supported on only one auxiliary
coordinate contributes at most the fixed coefficient of the surviving term. -/
theorem one_coordinate_depth {p : ℕ} [Fact p.Prime] {d e C D U V : ℤ}
    (dn : d ≠ 0) (en : e ≠ 0) (cn : C ≠ 0) (dn' : D ≠ 0) (un : U ≠ 0) (vn : V ≠ 0)
    (xn : e*(C*V)^3-d*(D*U)^3 ≠ 0)
    (hC : padicValInt p C = 0) (hV : padicValInt p V = 0)
    (hU : 0 < padicValInt p U) (he : padicValInt p e < 3) :
    padicValInt p (e*(C*V)^3-d*(D*U)^3) = padicValInt p e := by
  have eq : padicValInt p (e*(C*V)^3) = padicValInt p e := by
    rw [padicValInt.mul en (pow_ne_zero _ (mul_ne_zero cn vn)),
      padicValInt_pow (mul_ne_zero cn vn),padicValInt.mul cn vn,hC,hV]
    simp
  have more : padicValInt p e < padicValInt p (d*(D*U)^3) := by
    rw [padicValInt.mul dn (pow_ne_zero _ (mul_ne_zero dn' un)),
      padicValInt_pow (mul_ne_zero dn' un),padicValInt.mul dn' un]
    omega
  rw [valuation_sub_int (mul_ne_zero en (pow_ne_zero _ (mul_ne_zero cn vn)))
      (mul_ne_zero dn (pow_ne_zero _ (mul_ne_zero dn' un))) xn (by omega),
    min_eq_left (by omega),eq]

private theorem gcd_cast_val {p : ℕ} (hp : p.Prime) (x : ℤ) :
    x.natAbs.factorization p = padicValInt p x := by rw [Nat.factorization_def _ hp]; rfl

/-- Remove the two residual auxiliary factors after extracting their common
content. The coprimalities are the primitive Fermat coordinate conditions. -/
theorem compact_content {d e C D U V M : ℤ}
    (dn : d ≠ 0) (en : e ≠ 0) (cn : C ≠ 0) (fn : D ≠ 0)
    (un : U ≠ 0) (vn : V ≠ 0) (mn : M ≠ 0)
    (hc : Nat.Coprime C.natAbs U.natAbs) (hf : Nat.Coprime D.natAbs V.natAbs)
    (huv : Nat.Coprime U.natAbs V.natAbs)
    (bd : ∀ p, p.Prime → padicValInt p d < 3)
    (be : ∀ p, p.Prime → padicValInt p e < 3)
    (hn : e*(C*V)^3-d*(D*U)^3 ≠ 0) :
    let N := e*(C*V)^3-d*(D*U)^3
    Int.gcd N (d*e*M^3*(U*V)^3) = Int.gcd N (d*e*M^3) := by
  dsimp only
  let N := e*(C*V)^3-d*(D*U)^3
  let J := d*e*M^3
  have N0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have jn : J ≠ 0 := mul_ne_zero (mul_ne_zero dn en) (pow_ne_zero _ mn)
  have j0 : J.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr jn
  have ju0 : (J*(U*V)^3).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mul_ne_zero jn (pow_ne_zero _ (mul_ne_zero un vn)))
  change Nat.gcd N.natAbs (J*(U*V)^3).natAbs = Nat.gcd N.natAbs J.natAbs
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero N0)).ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero N0)).ne'
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_gcd N0 ju0,Nat.factorization_gcd N0 j0]
    simp only [Finsupp.inf_apply,gcd_cast_val hp]
    rw [padicValInt.mul jn (pow_ne_zero _ (mul_ne_zero un vn)),
      padicValInt_pow (mul_ne_zero un vn),padicValInt.mul un vn]
    have cop {x y : ℤ} (h : x.natAbs.Coprime y.natAbs) (hy : 0 < padicValInt p y) :
        padicValInt p x = 0 := by
      have g := congrArg (fun n : ℕ => n.factorization p) h.gcd_eq_one
      by_cases x0 : x = 0
      · simp [x0]
      · by_cases y0 : y = 0
        · simp [y0] at hy
        · rw [Nat.factorization_gcd (Int.natAbs_ne_zero.mpr x0) (Int.natAbs_ne_zero.mpr y0)] at g
          simp only [Finsupp.inf_apply,Nat.factorization_one,Finsupp.zero_apply,gcd_cast_val hp] at g
          omega
    by_cases U0 : padicValInt p U = 0
    · by_cases V0 : padicValInt p V = 0
      · simp [U0,V0]
      · have val : padicValInt p N = padicValInt p d := by
          have neg : -N = d*(D*U)^3-e*(C*V)^3 := by dsimp [N]; ring
          have nn : d*(D*U)^3-e*(C*V)^3 ≠ 0 := neg ▸ neg_ne_zero.mpr hn
          have h := one_coordinate_depth en dn fn cn vn un nn (cop hf (by omega)) U0
            (by omega) (bd p hp)
          rw [←neg,val_neg] at h
          exact h
        rw [val]
        have ge : padicValInt p d ≤ padicValInt p J := by
          dsimp [J]
          rw [padicValInt.mul (mul_ne_zero dn en) (pow_ne_zero _ mn),padicValInt.mul dn en]
          omega
        omega
    · have val := one_coordinate_depth dn en cn fn un vn hn (cop hc (by omega))
        (cop huv.symm (by omega)) (by omega) (be p hp)
      change padicValInt p N = _ at val
      rw [val]
      have ge : padicValInt p e ≤ padicValInt p J := by
        dsimp [J]
        rw [padicValInt.mul (mul_ne_zero dn en) (pow_ne_zero _ mn),padicValInt.mul dn en]
        omega
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The nonconstant carrier is a single gcd after removing the shared
cube. This statement includes primes dividing the two coefficients. -/
theorem normalized_global_content {A B C D d e U V M : ℤ} {b : ℚ}
    (dn : d ≠ 0) (en : e ≠ 0) (cn : C ≠ 0) (fn : D ≠ 0)
    (un : U ≠ 0) (vn : V ≠ 0) (mn : M ≠ 0)
    (hc : Nat.Coprime C.natAbs U.natAbs) (hf : Nat.Coprime D.natAbs V.natAbs)
    (huv : Nat.Coprime U.natAbs V.natAbs)
    (bd : ∀ p, p.Prime → padicValInt p d < 3)
    (be : ∀ p, p.Prime → padicValInt p e < 3)
    (hΔ : crossDifference A B C D ≠ 0)
    (h : C^3-A^3=d*(M*U)^3) (j : D^3-B^3=e*(M*V)^3)
    (hb : b^3=middle (((A:ℚ)/C)^3) (((B:ℚ)/D)^3)) :
    let N := e*(C*V)^3-d*(D*U)^3
    crossDifference A B C D = M^3*N ∧
    N.natAbs = Int.gcd N (d*e*M^3)*b.den^3 := by
  dsimp only
  let N := e*(C*V)^3-d*(D*U)^3
  have f : crossDifference A B C D = M^3*N := by
    rw [(clear_cross h j).1]
    dsimp [N]
    ring
  have n0 : N ≠ 0 := (mul_ne_zero_iff.mp (f ▸ hΔ)).2
  refine ⟨f,?_⟩
  have g := global_content cn fn hΔ h j hb
  have scale : d*e*((M*U)*(M*V))^3 = M^3*(d*e*M^3*(U*V)^3) := by ring
  rw [f,scale,Int.natAbs_mul,Int.gcd_mul_left,mul_assoc,
    compact_content dn en cn fn un vn mn hc hf huv bd be n0] at g
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero _ mn))) g

/-- An exact denominator cube gives a signed witness for the represented
rational cube class. -/
theorem cube_representative {N B : ℤ} {G q : ℕ} (h : N.natAbs = G*q^3) :
    ∃ z : ℚ, (N:ℚ)/(B:ℚ)^3 = (G:ℚ)*z^3 := by
  have E : (N.natAbs:ℚ) = (G:ℚ)*(q:ℚ)^3 := by exact_mod_cast h
  by_cases hp : 0 ≤ N
  · have co : (N.natAbs:ℚ) = (N:ℚ) := by
      rw [←Int.cast_natCast,Int.natAbs_of_nonneg hp]
    have F := co.symm.trans E
    refine ⟨(q:ℚ)/B,?_⟩
    rw [F,div_pow,mul_div_assoc]
  · have co : (N.natAbs:ℚ) = -(N:ℚ) := by
      have e : (N.natAbs:ℤ) = -N := by
        rw [← Int.natAbs_neg N,Int.natAbs_of_nonneg (by omega : 0 ≤ -N)]
      rw [←Int.cast_natCast,e,Int.cast_neg]
    have F := co.symm.trans E
    refine ⟨-(q:ℚ)/B,?_⟩
    rw [show (N:ℚ) = -((G:ℚ)*(q:ℚ)^3) by linarith only [F],
      div_pow,show (-(q:ℚ))^3 = -((q:ℚ)^3) by ring]
    ring

/-- At the three blowups after the common point, the orders of the
difference are 4, 5, and 6. Only the first two have nonzero residue. -/
theorem contact_weights (m k : ℕ) (h : k ≤ 3*m) :
    let l₁ := min k (2*m-k)
    let l₂ := min (k-m) (3*m-k)
    k%3 = (l₁+2*l₂)%3 := by
  dsimp only
  by_cases h₁ : k ≤ m
  · rw [min_eq_left (by omega : k ≤ 2*m-k), Nat.sub_eq_zero_of_le h₁, min_eq_left (Nat.zero_le _)]
    simp
  by_cases h₂ : k ≤ 2*m
  · rw [min_eq_right (by omega : 2*m-k ≤ k),min_eq_left (by omega : k-m ≤ 3*m-k)]
    congr 1
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*m ≤ k),min_eq_right (Nat.zero_le _),
      min_eq_right (by omega : 3*m-k ≤ k-m),zero_add]
    omega

/-- In the balanced close range the middle cube is a unit whenever the
common product has greater order than the difference. Past the last
exceptional, the difference must have order divisible by three. -/
theorem beyond_contact {p : ℕ} [Fact p.Prime] {R S b : ℚ}
    (hn : R ≠ S) (bn : b ≠ 0) (rn : 1-R ≠ 0) (sn : 1-S ≠ 0)
    (eq : b^3=middle R S)
    (high : padicValRat p ((1-R)*(1-S)) < padicValRat p (R-S)) :
    padicValRat p (R-S) % 3 = padicValRat p ((1-R)*(1-S)) % 3 := by
  have balance := (reduced_relation hn.symm).2
  rw [←eq] at balance
  have t : ((1-R)*(1-S))/(R-S) ≠ 0 := div_ne_zero (mul_ne_zero rn sn) (sub_ne_zero.mpr hn)
  have q : 1-b^3 = ((1-R)*(1-S))/(R-S) := (eq_div_iff (sub_ne_zero.mpr hn)).mpr balance
  have v := padicValRat.div (p := p) (mul_ne_zero rn sn) (sub_ne_zero.mpr hn)
  have vx : padicValRat p (((1-R)*(1-S))/(R-S)) < 0 := by rw [v]; omega
  have target : padicValRat p (b^3) = padicValRat p (((1-R)*(1-S))/(R-S)) := by
    have eq'' : b^3 = -(((1-R)*(1-S))/(R-S)) + (1:ℚ) := by linarith only [q]
    conv_lhs => rw [eq'']
    have zn : -((1-R)*(1-S)/(R-S)) + (1:ℚ) ≠ 0 := eq'' ▸ pow_ne_zero _ bn
    rw [padicValRat.add_eq_of_lt zn (neg_ne_zero.mpr t) one_ne_zero
      (by simpa only [padicValRat.neg,padicValRat.one] using vx),padicValRat.neg]
  rw [padicValRat.pow, v] at target
  omega

/-- A nonzero good-prime residue forces equal positive approach depths
and a cancellation strictly between the two cubical cutoffs. -/
theorem good_depth_window {p : ℕ} [Fact p.Prime] {R S b : ℚ} {m n : ℕ}
    (hn : R ≠ S) (bn : b ≠ 0) (rn : 1-R ≠ 0) (sn : 1-S ≠ 0)
    (eq : b^3=middle R S)
    (hr : padicValRat p (1-R)=3*(m:ℤ)) (hs : padicValRat p (1-S)=3*(n:ℤ))
    (nz : padicValRat p (R-S)%3 ≠ 0) :
    m = n ∧ 0 < m ∧ 3*(m:ℤ) < padicValRat p (R-S) ∧ padicValRat p (R-S) < 6*(m:ℤ) := by
  have h : (1-S)+(-(1-R)) = R-S := by ring
  have ne : (1-S)+(-(1-R)) ≠ 0 := h ▸ sub_ne_zero.mpr hn
  have lower := padicValRat.min_le_padicValRat_add (p := p) ne
  rw [h,padicValRat.neg,hr,hs] at lower
  have mn : m = n := by
    by_contra hmn
    have val := padicValRat.add_eq_min (p := p) ne sn (neg_ne_zero.mpr rn) (by
      rw [padicValRat.neg,hr,hs]
      omega)
    rw [h,padicValRat.neg,hr,hs] at val
    rcases le_total m n with le | le
    · rw [min_eq_right (by omega)] at val
      omega
    · rw [min_eq_left (by omega)] at val
      omega
  rw [←mn,min_self] at lower
  have valP : padicValRat p ((1-R)*(1-S)) = 6*(m:ℤ) := by
    rw [padicValRat.mul rn sn,hr,hs,←mn]
    ring
  have upper : padicValRat p (R-S) ≤ 6*(m:ℤ) := by
    by_contra! hhi
    have t := beyond_contact hn bn rn sn eq (by rwa [valP])
    rw [valP] at t
    omega
  exact ⟨mn,by omega,by omega,by omega⟩

/-- The two remaining physical axial gaps reproduce the same class,
with the cube multiplier given by the interior and arm roots. -/
theorem axial_gap_product {r S b X Z a₁ a₂ c₁ c₂ : ℚ}
    (r0 : r ≠ 0) (hr : r^3 ≠ 1) (hs : S ≠ r^3)
    (hb : b^3 = middle (r^3) S)
    (hXZ : X*Z = WholeSquareMixedCubicTieGeometry.product (r^3) S)
    (a : a₁^3=1-X) (a' : a₂^3=1-WholeSquareMixedCubicTieGeometry.slope (r^3) S*X)
    (c : c₁^3=1-Z) (c' : c₂^3=1-WholeSquareMixedCubicTieGeometry.slope (r^3) S*Z) :
    (a₂^3-a₁^3)*(c₂^3-c₁^3) = (b^2/r)^3*(r^3-S) := by
  rw [a,a',c,c']
  calc
    _ = X*Z*(1-WholeSquareMixedCubicTieGeometry.slope (r^3) S)^2 := by ring
    _ = _ := by
      rw [hXZ,div_pow,show (b^2)^3=(b^3)^2 by ring,hb]
      unfold WholeSquareMixedCubicTieGeometry.product WholeSquareMixedCubicTieGeometry.slope middle
      have n1 : 1-r^3 ≠ 0 := sub_ne_zero.mpr hr.symm
      have nd : S-r^3 ≠ 0 := sub_ne_zero.mpr hs
      field_simp [r0,n1,nd,neg_ne_zero.mpr nd]
      ring

/-- Choice of local parameters before the four axial radicands are lifted. -/
theorem local_parameters {a t : ℚ} (ha : a ≠ 0) (ht : t ≠ 0) (h1 : 1-a ≠ 0) :
    let R := 1-a
    let S := 1-a*(1+t)
    (R-S = a*t) ∧
    WholeSquareMixedCubicTieGeometry.slope R S = (1-a)*(1+t) ∧
    WholeSquareMixedCubicTieGeometry.product R S = a/((1-a)*t) ∧
    middle R S = 1-a-a/t := by
  dsimp only
  have f : (1-a)-(1-a*(1+t))=a*t := by ring
  have g : (1-a*(1+t))-(1-a) = -(a*t) := by ring
  refine ⟨f,?_,?_,?_⟩
  · unfold WholeSquareMixedCubicTieGeometry.slope
    field_simp [ha]
    ring
  · unfold WholeSquareMixedCubicTieGeometry.product
    rw [f]
    field_simp [ha,ht,h1]
    ring
  · rw [(reduced_relation (sub_ne_zero.mp (g ▸ neg_ne_zero.mpr (mul_ne_zero ha ht)))).1,g]
    field_simp [ha,ht]
    ring

#print axioms reduced_relation
#print axioms clear_cross
#print axioms projective_fraction
#print axioms global_content
#print axioms primitive_denominator_auxiliary
#print axioms one_coordinate_depth
#print axioms compact_content
#print axioms normalized_global_content
#print axioms cube_representative
#print axioms contact_weights
#print axioms beyond_contact
#print axioms good_depth_window
#print axioms axial_gap_product
#print axioms local_parameters

end OMA.SemiMagicCubes.WholeSquareMixedCubicTieContent
