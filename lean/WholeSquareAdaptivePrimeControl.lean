import WholeSquareAdaptiveLineRadical
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Data.Nat.Log

/-! Simultaneous local cube roots on a primitive additive table, with six fresh marked primes. -/
namespace OMA.SemiMagicCubes.WholeSquareAdaptivePrimeControl

open WholeSquareAdaptiveLineRadical

abbrev I := Fin 3
abbrev Table := I → I → ℕ

def value (u v : I → ℕ) (R C : ℕ) : Table :=
  fun i j => (R*u i)^3 + (C*v j)^3

def LocalCubes (p : ℕ) [Fact p.Prime] (W : Table) : Prop :=
  ∃ g : I → I → ℤ_[p], ∀ i j, (g i j)^3 = (W i j : ℤ_[p])

def Primitive (W : Table) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i j, p ∣ W i j

/-- The largest integer whose cube divides the three values. -/
def cubeContent (a : I → ℕ) : ℕ :=
  Nat.findGreatest (fun d => d^3 ∣ a 0 ∧ d^3 ∣ a 1 ∧ d^3 ∣ a 2) (a 0)

theorem cubeContent_dvd {a : I → ℕ} (a0 : 0 < a 0) (n : ℕ) :
    n ∣ cubeContent a ↔ ∀ k, n^3 ∣ a k := by
  let P := fun d : ℕ => d^3 ∣ a 0 ∧ d^3 ∣ a 1 ∧ d^3 ∣ a 2
  have P_one : P 1 := by simp [P]
  have dp : 0 < cubeContent a := Nat.le_findGreatest a0 P_one
  have hP : P (cubeContent a) := Nat.findGreatest_of_ne_zero rfl dp.ne'
  have allP (m : ℕ) : P m ↔ ∀ k, m^3 ∣ a k := by
    constructor
    · rintro ⟨h0,h1,h2⟩ k
      fin_cases k <;> assumption
    · exact fun h => ⟨h 0,h 1,h 2⟩
  have bound {m : ℕ} (h : P m) : m ≤ a 0 := by
    have mp : 0 < m := by
      by_contra! h0
      have e : m=0 := by omega
      exact a0.ne' (by simpa [e] using h.1)
    exact (by simpa using Nat.pow_le_pow_right mp (show 1≤3 by decide) : m ≤ m^3).trans
      (Nat.le_of_dvd a0 h.1)
  constructor
  · intro hn k
    exact (pow_dvd_pow_of_dvd hn 3).trans ((allP _).mp hP k)
  · intro hn
    let l := Nat.lcm n (cubeContent a)
    have hl : P l := by
      apply (allP _).mpr
      intro k
      rw [show l^3 = Nat.lcm (n^3) (cubeContent a^3) by
        exact Nat.pow_lcm_pow.symm]
      exact Nat.lcm_dvd (hn k) ((allP _).mp hP k)
    have e : l = cubeContent a := le_antisymm (Nat.le_findGreatest (bound hl) hl)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
        intro z
        exact a0.ne' (by simpa [z] using hl.1))) (Nat.dvd_lcm_right ..))
    exact e ▸ Nat.dvd_lcm_left n (cubeContent a)

theorem cross_coprime {W : Table} (pos : ∀ i j, 0 < W i j)
    (add : ∀ i k j l, W i j + W k l = W i l + W k j) (prim : Primitive W)
    (i j : I) : (cubeContent (W i)).Coprime (cubeContent (fun k => W k j)) := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have row := (cubeContent_dvd (pos i 0) p).mp a
  have col := (cubeContent_dvd (pos 0 j) p).mp b
  have d : p ∣ p^3 := by exact ⟨p^2, by ring⟩
  apply prim p hp
  intro k l
  have h : p ∣ W i j + W k l := by
    rw [add]
    exact dvd_add (d.trans (row l)) (d.trans (col k))
  exact (Nat.dvd_add_iff_right (d.trans (row j))).mpr h

private theorem unit_norm {p n : ℕ} [hp : Fact p.Prime] (h : ¬ p ∣ n) :
    ‖(n : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h)

private theorem norm_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p:=p) (n:ℤ)

private theorem norm_dvd {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ (p:ℝ)^(-(k:ℤ)) ↔ p^k ∣ n := by
  simpa only [Int.cast_natCast, ← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_natCast] using
    Padic.norm_int_le_pow_iff_dvd (p:=p) (n:ℤ) k

private theorem local_sum {p a b : ℕ} [Fact p.Prime] (bp : 0 < b)
    (lt : ‖(b : ℚ_[p])‖ < ‖(a : ℚ_[p])‖) :
    (∃ x : ℤ_[p], x^3 = ((a^3+b^3 : ℕ) : ℤ_[p])) ∧
    ∀ k : ℕ, p^k ∣ a^3+b^3 ↔ p^k ∣ a^3 := by
  obtain ⟨x,xe,xn⟩ := dominated_cubes (by exact_mod_cast bp.ne') lt
  have int : ‖x‖ ≤ 1 := xn.trans_le (norm_le_one a)
  have ex : x^3 = ((a^3+b^3 : ℕ) : ℚ_[p]) := by push_cast; exact xe
  constructor
  · let c : ℤ_[p] := ⟨x,int⟩
    refine ⟨c,?_⟩
    apply Subtype.ext
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]
    exact ex
  · intro k
    rw [← norm_dvd (p:=p) (a^3+b^3) k, ← norm_dvd (p:=p) (a^3) k,
      ← ex, Nat.cast_pow, norm_pow, norm_pow, xn]

private theorem dominates {p R C u v : ℕ} [Fact p.Prime] (r : ¬ p ∣ R)
    (c : p ∣ C) (d : u^2 ∣ C) (up : 0 < u) :
    ‖((C*v : ℕ) : ℚ_[p])‖ < ‖((R*u : ℕ) : ℚ_[p])‖ := by
  push_cast
  rw [norm_mul, norm_mul, unit_norm r, one_mul]
  have cv : ‖(C : ℚ_[p])‖ * ‖(v : ℚ_[p])‖ ≤ ‖(C : ℚ_[p])‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (norm_le_one v)
  apply cv.trans_lt
  by_cases pu : p ∣ u
  · obtain ⟨f,hf⟩ := d
    have uh : ‖(u : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr pu
    have u0 : 0 < ‖(u : ℚ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast up.ne')
    calc
      ‖(C : ℚ_[p])‖ = ‖(u : ℚ_[p])‖^2 * ‖(f : ℚ_[p])‖ := by
        rw [hf, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
      _ ≤ ‖(u : ℚ_[p])‖^2 := mul_le_of_le_one_right (sq_nonneg _) (norm_le_one f)
      _ < ‖(u : ℚ_[p])‖ := by rw [pow_two]; exact mul_lt_of_lt_one_right u0 uh
  · rw [unit_norm pu]
    exact Padic.norm_natCast_lt_one_iff.mpr c

private theorem unit_dominates {p R C u v : ℕ} [Fact p.Prime] (r : p ∣ R)
    (c : ¬ p ∣ C) (vp : ¬ p ∣ v) :
    ‖((R*u : ℕ) : ℚ_[p])‖ < ‖((C*v : ℕ) : ℚ_[p])‖ := by
  push_cast
  rw [norm_mul, norm_mul, unit_norm c, unit_norm vp, mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one u)).trans_lt
    (Padic.norm_natCast_lt_one_iff.mpr r)

/-- At a marked place, the assigned line has prime valuation exactly
one in its content and all cells off that line are units. -/
def Marked (p : ℕ) (a : Table) (i : I) : Prop :=
  p ∣ cubeContent (a i) ∧ ¬ p^2 ∣ cubeContent (a i) ∧
  ∀ k, k ≠ i → ∀ j, ¬ p ∣ a k j

private theorem marked_row {p R C : ℕ} [hp : Fact p.Prime] {u v : I → ℕ} {i : I}
    (up : ∀ k, 0 < u k) (vp : ∀ j, 0 < v j) (rp : 0 < R) (cp : 0 < C)
    (r : ¬ p ∣ R) (c : p ∣ C) (d : ∀ k, (u k)^2 ∣ C)
    (ui : p ∣ u i) (ui2 : ¬ p^2 ∣ u i) (uo : ∀ k, k ≠ i → ¬ p ∣ u k) :
    LocalCubes p (value u v R C) ∧ Marked p (value u v R C) i := by
  have s (k j : I) := local_sum (p:=p) (mul_pos cp (vp j))
    (dominates (v:=v j) r c (d k) (up k))
  have pos : 0 < value u v R C i 0 :=
    (pow_pos (mul_pos rp (up i)) 3).trans_le (Nat.le_add_right _ _)
  have power (n : ℕ) (k j : I) :
      p^(n*3) ∣ value u v R C k j ↔ p^n ∣ R*u k := by
    rw [value, (s k j).2, pow_mul, Nat.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)]
  constructor
  · have all (k j : I) := (s k j).1
    choose g hg using all
    exact ⟨g,hg⟩
  · unfold Marked
    rw [cubeContent_dvd pos, cubeContent_dvd pos]
    refine ⟨fun j => (power 1 i j).mpr (by simpa only [pow_one] using dvd_mul_of_dvd_right ui R),
      ?_, ?_⟩
    · intro h
      have e := (power 2 i 0).mp (by simpa only [pow_mul] using h 0)
      have co := hp.out.coprime_iff_not_dvd.mpr r
      exact ui2 ((co.pow_left 2).dvd_of_dvd_mul_left e)
    · intro k ki j z
      have e := ((s k j).2 1).mp (by simpa only [pow_one, value] using z)
      have e' : p ∣ (R*u k)^3 := by simpa only [pow_one] using e
      exact (hp.out.dvd_mul.mp (hp.out.dvd_of_dvd_pow e')).elim r (uo k ki)

private def testMultiplier (B C : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (B+1)).filter (fun p => p.Prime ∧ ¬ p ∣ C), p

private theorem test_pos (B C : ℕ) : 0 < testMultiplier B C := by
  unfold testMultiplier
  exact Finset.prod_pos fun _ h => (Finset.mem_filter.mp h).2.1.pos

private theorem test_dvd {B C p : ℕ} (hp : p.Prime) (hb : p≤B) (hc : ¬ p ∣ C) :
    p ∣ testMultiplier B C :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hc⟩)

private theorem test_coprime (B C : ℕ) : (testMultiplier B C).Coprime C := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨_,h,n⟩ := Finset.mem_filter.mp hq
  exact h.coprime_iff_not_dvd.mpr n

private theorem test_le (B C : ℕ) : testMultiplier B C ≤ 4^B := by
  calc
      testMultiplier B C ≤ primorial B := by
        apply Nat.le_of_dvd (primorial_pos B)
        exact Finset.prod_dvd_prod_of_subset _ _ id (fun p h => by
          simp only [Finset.mem_filter] at h ⊢
          exact ⟨h.1,h.2.1⟩)
      _ ≤ _ := primorial_le_four_pow B

private theorem cube_eq_add_gap {p0 p1 : ℕ} (h : p0 < p1) :
    p0^3 + (p1^3-p0^3) = p1^3 := by
  have e : p0^3 ≤ p1^3 := Nat.pow_le_pow_left h.le 3
  omega

private theorem gap_coprime_primes {p0 p1 : ℕ} (h0 : p0.Prime) (h1 : p1.Prime)
    (lt : p0 < p1) :
    ¬ p0 ∣ p1^3-p0^3 ∧ ¬ p1 ∣ p1^3-p0^3 := by
  have eq := cube_eq_add_gap lt
  have d0 : p0 ∣ p0^3 := dvd_pow_self p0 (by decide)
  have d1 : p1 ∣ p1^3 := dvd_pow_self p1 (by decide)
  constructor
  · intro d
    have e : p0 ∣ p1^3 := eq ▸ dvd_add d0 d
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq h0 h1).mp (h0.dvd_of_dvd_pow e))
  · intro d
    have e : p1 ∣ p0^3 := (Nat.dvd_add_iff_left d).mpr (eq.symm ▸ d1)
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq h1 h0).mp (h1.dvd_of_dvd_pow e)).symm

private theorem no_common_gap_prime {p0 p1 u2 p : ℕ} (h0 : p0.Prime) (h1 : p1.Prime)
    (lt : p0<p1) (du : p1^3-p0^3 ∣ u2) (hp : p.Prime)
    (a : p ∣ p1^3-p0^3) (b : p ∣ u2^3-p0^3) (hu : p0≤u2) : False := by
  have eq : p0^3+(u2^3-p0^3)=u2^3 := by
    have h := Nat.pow_le_pow_left hu 3
    omega
  have e : p ∣ u2^3 := (a.trans du).trans (dvd_pow_self u2 (by decide))
  have d : p ∣ p0^3 := (Nat.dvd_add_iff_left b).mpr (eq.symm ▸ e)
  have same := (Nat.prime_dvd_prime_iff_eq hp h0).mp (hp.dvd_of_dvd_pow d)
  exact (gap_coprime_primes h0 h1 lt).1 (same ▸ a)

private theorem add_values (u v : I → ℕ) (R C : ℕ) (i k j l : I) :
    value u v R C i j + value u v R C k l =
      value u v R C i l + value u v R C k j := by unfold value; ring

private theorem values_primitive {u v : I → ℕ} {R C : ℕ} (co : R.Coprime C)
    (hu : StrictMono u) (hv0 : (v 0).Prime) (hv1 : (v 1).Prime) (hv : v 0 ≠ v 1)
    (gaps : ∀ p : ℕ, p.Prime → p ∣ (u 1)^3-(u 0)^3 → ¬ p ∣ (u 2)^3-(u 0)^3) :
    Primitive (value u v R C) := by
  intro p hp all
  by_cases pr : p ∣ R
  · have cr : ¬ p ∣ C := fun d =>
      hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pr d)
    have d (j : I) : p ∣ v j := by
      have l : p ∣ (R*u 0)^3 :=
        (dvd_mul_of_dvd_left pr (u 0)).trans (dvd_pow_self _ (by decide))
      have e : p ∣ (C*v j)^3 := (Nat.dvd_add_iff_right l).mpr (all 0 j)
      exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow e)).resolve_left cr
    exact hv (((Nat.prime_dvd_prime_iff_eq hp hv0).mp (d 0)).symm.trans
      ((Nat.prime_dvd_prime_iff_eq hp hv1).mp (d 1)))
  · have e (k : I) (hk : (0:I)≤k) : p ∣ (u k)^3-(u 0)^3 := by
      have h := Nat.pow_le_pow_left (hu.monotone hk) 3
      have eq : value u v R C k 0 =
          value u v R C 0 0 + R^3*((u k)^3-(u 0)^3) := by
        have sub : (u k)^3 = (u 0)^3+((u k)^3-(u 0)^3) := by omega
        unfold value
        simp only [mul_pow]
        nth_rewrite 1 [sub]
        ring
      have div : p ∣ R^3*((u k)^3-(u 0)^3) :=
        (Nat.dvd_add_iff_right (all 0 0)).mpr (eq ▸ all k 0)
      exact (hp.dvd_mul.mp div).resolve_left (fun d => pr (hp.dvd_of_dvd_pow d))
    exact gaps p hp (e 1 (by decide)) (e 2 (by decide))

private theorem value_injective {u v : I → ℕ} {R C : ℕ} (cp : 0<C)
    (hu : StrictMono u) (hv : StrictMono v) (sep : C*v 2<R) :
    Function.Injective (fun w : I × I => value u v R C w.1 w.2) := by
  have row {i k : I} (h : i<k) (j l : I) : value u v R C i j < value u v R C k l := by
    have a : u i+1≤u k := hu h
    have b : R*u i+R≤R*u k := by simpa [mul_add] using Nat.mul_le_mul_left R a
    have cj : C*v j < R := (Nat.mul_le_mul_left C (hv.monotone (Fin.le_last j))).trans_lt sep
    unfold value
    calc
      _ < (R*u i)^3 + R^3 :=
        Nat.add_lt_add_left (Nat.pow_lt_pow_left cj (by decide)) _
      _ ≤ (R*u i+R)^3 := by
        have ep : (R*u i+R)^3=(R*u i)^3+R^3+(3*(R*u i)^2*R+3*(R*u i)*R^2) := by ring
        omega
      _ ≤ (R*u k)^3 := Nat.pow_le_pow_left b 3
      _ ≤ _ := Nat.le_add_right _ _
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change value u v R C i j = value u v R C k l at eq
  have ik : i=k :=
    le_antisymm (le_of_not_gt fun h => (row h l j).ne eq.symm)
      (le_of_not_gt fun h => (row h j l).ne eq)
  subst k
  have col : StrictMono (value u v R C i) := by
    intro j l jl
    exact Nat.add_lt_add_left
      (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (hv jl) cp) (by decide)) _
  exact Prod.ext rfl (col.injective eq)

set_option exponentiation.threshold 512 in
private theorem height_bound {B R C : ℕ} {u v : I → ℕ} (hb : 2≤B)
    (u0 : u 0 ≤ 2*B) (u1 : u 1 ≤ 4*B) (u2 : u 2 ≤ 2^13*B^6) (u2pos : 0 < u 2)
    (vmax : ∀ j, v j ≤ 2^16*B^6)
    (ec : C=(u 0*u 1*u 2)^2)
    (er : R=testMultiplier B C*(C*v 2+1)*(v 0*v 1*v 2)^2)
    (sep : C*v 2<R) :
    value u v R C 2 2 ≤ 2^(440*B) := by
  have c : C≤2^32*B^16 := by
    rw [ec]
    calc
      _ ≤ (2*B*(4*B)*(2^13*B^6))^2 := by gcongr
      _ = _ := by ring
  have vv : (v 0*v 1*v 2)^2≤2^96*B^36 := by
    calc
      _ ≤ (2^16*B^6*(2^16*B^6)*(2^16*B^6))^2 := by gcongr <;> apply vmax
      _ = _ := by ring
  have cv : C*v 2+1≤2^49*B^22 := by
    have h : C*v 2≤2^48*B^22 := calc
      _ ≤ 2^32*B^16*(2^16*B^6) := Nat.mul_le_mul c (vmax 2)
      _ = _ := by ring
    have e : 0 < (2:ℕ)^48*B^22 := by positivity
    have eq : (2:ℕ)^49*B^22=2*(2^48*B^22) := by ring
    omega
  have ru : R*u 2≤2^158*B^64*4^B := by
    rw [er]
    calc
      _ ≤ 4^B*(2^49*B^22)*(2^96*B^36)*(2^13*B^6) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (test_le B C) cv) vv) u2
      _ = _ := by ring
  have b2 : B ≤ 2^B := (Nat.lt_two_pow_self (n:=B)).le
  have exp : 475+198*B ≤ 440*B := by omega
  have w : value u v R C 2 2 ≤ 2^475*B^192*4^(3*B) := by
    unfold value
    calc
      _ ≤ (2^158*B^64*4^B)^3+(2^158*B^64*4^B)^3 := by
        apply Nat.add_le_add (Nat.pow_le_pow_left ru 3)
        apply Nat.pow_le_pow_left _ 3
        exact sep.le.trans ((Nat.le_mul_of_pos_right R u2pos).trans ru)
      _ = _ := by rw [Nat.mul_comm 3 B, pow_mul]; ring
  calc
    _ ≤ 2^475*B^192*4^(3*B) := w
    _ ≤ 2^475*(2^B)^192*4^(3*B) := by gcongr
    _ = 2^(475+198*B) := by
      rw [← pow_mul, show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

/-- The same integer table serves all the specified places. Only the
p-adic roots are allowed to depend on the place. -/
structure Control (B : ℕ) (W : Table) (p q : I → ℕ) : Prop where
  parameters : ∃ (u v : I → ℕ) (R C : ℕ),
    (∀ i, 0 < u i ∧ 0 < v i) ∧ 0 < R ∧ 0 < C ∧ W = value u v R C
  rowPrime : ∀ i, (p i).Prime
  colPrime : ∀ j, (q j).Prime
  rowOrder : StrictMono p
  colOrder : StrictMono q
  freshRows : ∀ i, B < p i
  freshCols : ∀ j, B < q j
  separate : ∀ i j, p i < q j
  positive : ∀ i j, 0 < W i j
  add : ∀ i k j l, W i j + W k l = W i l + W k j
  distinct : Function.Injective (fun w : I × I => W w.1 w.2)
  primitive : Primitive W
  cross : ∀ i j, (cubeContent (W i)).Coprime (cubeContent (fun k => W k j))
  rowMarks : ∀ i, Marked (p i) W i
  colMarks : ∀ j, Marked (q j) (fun k i => W i k) j
  localRoots : ∀ t : ℕ, ∀ h : t.Prime,
    (t ≤ B ∨ t ∈ Set.range p ∨ t ∈ Set.range q) → @LocalCubes t ⟨h⟩ W
  noIntegerCube : ∀ i j a, W i j ≠ a^3
  maxValue : ∀ i j, W i j ≤ W 2 2
  height : B < W 2 2 ∧ W 2 2 ≤ 2^(440*B)

private theorem ordered_three {a b c : ℕ} (ab : a < b) (bc : b < c) :
    StrictMono (![a,b,c] : I → ℕ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
  | exact ab
  | exact bc
  | exact ab.trans bc
  | exact False.elim ((by decide : ¬ (_ : I) < _) h)

theorem bounded_control (B : ℕ) (hb : 2≤B) :
    ∃ (W : Table) (p q : I → ℕ), Control B W p q := by
  have bp : 0 < B := by omega
  obtain ⟨p0,p0prime,p0lo,p0hi⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
  obtain ⟨p1,p1prime,p1lo,p1hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*B) (by omega)
  obtain ⟨p2,p2prime,p2lo,p2hi⟩ := Nat.exists_prime_lt_and_le_two_mul (64*B^3) (by positivity)
  have p01 : p0<p1 := p0hi.trans_lt p1lo
  let U := p1^3-p0^3
  have Upos : 0<U := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left p01 (by decide))
  have Uhi : U≤64*B^3 := calc
    _ ≤ p1^3 := Nat.sub_le ..
    _ ≤ (2*(2*B))^3 := Nat.pow_le_pow_left p1hi 3
    _ = _ := by ring
  have p12 : p1<p2 := by
    have e : p1≤64*B^3 := calc
      _ ≤ p1^3 := by simpa using Nat.pow_le_pow_right p1prime.pos (show 1≤3 by decide)
      _ ≤ (2*(2*B))^3 := Nat.pow_le_pow_left p1hi 3
      _ = _ := by ring
    exact e.trans_lt p2lo
  let p : I → ℕ := ![p0,p1,p2]
  let u : I → ℕ := ![p0,p1,p2*U]
  have up2 : p2≤u 2 := Nat.le_mul_of_pos_right _ Upos
  have u2hi : u 2≤2^13*B^6 := calc
    _ ≤ (2*(64*B^3))*(64*B^3) := Nat.mul_le_mul p2hi Uhi
    _ = _ := by ring
  have po : StrictMono p := ordered_three p01 p12
  have uo : StrictMono u := ordered_three p01 (p12.trans_le up2)
  have pp (i : I) : (p i).Prime := by fin_cases i <;> assumption
  have up (i : I) : 0<u i := p0prime.pos.trans_le (uo.monotone (Fin.zero_le i))
  have fp (i : I) : B<p i := p0lo.trans_le (po.monotone (Fin.zero_le i))
  have pu (i : I) : p i ∣ u i := by
    fin_cases i
    · exact dvd_rfl
    · exact dvd_rfl
    · exact dvd_mul_right p2 U
  have noU (i : I) : ¬ p i ∣ U := by
    have h := gap_coprime_primes p0prime p1prime p01
    fin_cases i
    · exact h.1
    · exact h.2
    · exact fun d => (Uhi.trans_lt p2lo).not_ge (Nat.le_of_dvd Upos d)
  have pn (i : I) : ¬ (p i)^2 ∣ u i := by
    fin_cases i
    · intro h
      change p0^2 ∣ p0 at h
      exact ((Nat.pow_dvd_pow_iff_le_right p0prime.one_lt).mp
        (show p0^2 ∣ p0^1 by simpa only [pow_one] using h)).not_gt (by decide)
    · intro h
      change p1^2 ∣ p1 at h
      exact ((Nat.pow_dvd_pow_iff_le_right p1prime.one_lt).mp
        (show p1^2 ∣ p1^1 by simpa only [pow_one] using h)).not_gt (by decide)
    · intro h
      change p2^2 ∣ p2*U at h
      rw [pow_two] at h
      exact noU 2 (Nat.dvd_of_mul_dvd_mul_left p2prime.pos h)
  have offp (i k : I) (h : k≠i) : ¬ p i ∣ u k := by
    have nd : ¬ p i ∣ p k :=
      fun d => h (po.injective ((Nat.prime_dvd_prime_iff_eq (pp i) (pp k)).mp d)).symm
    fin_cases k
    · exact nd
    · exact nd
    · exact fun d => ((pp i).dvd_mul.mp d).elim nd (noU i)
  let H := 2^13*B^6
  obtain ⟨q0,q0prime,q0lo,q0hi⟩ := Nat.exists_prime_lt_and_le_two_mul H (by dsimp [H]; positivity)
  obtain ⟨q1,q1prime,q1lo,q1hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*H) (by dsimp [H]; positivity)
  obtain ⟨q2,q2prime,q2lo,q2hi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*H) (by dsimp [H]; positivity)
  let q : I → ℕ := ![q0,q1,q2]
  have qo : StrictMono q := ordered_three (q0hi.trans_lt q1lo) (q1hi.trans_lt (by omega))
  have qp (j : I) : (q j).Prime := by fin_cases j <;> assumption
  have vhi (j : I) : q j≤2^16*B^6 := calc
    _ ≤ q2 := qo.monotone (Fin.le_last j)
    _ ≤ 2*(4*H) := q2hi
    _ = _ := by dsimp [H]; ring
  have uq (i j : I) : u i<q j := (uo.monotone (Fin.le_last i)).trans_lt
    (u2hi.trans_lt (q0lo.trans_le (qo.monotone (Fin.zero_le j))))
  have pq (i j : I) : p i<q j := (Nat.le_of_dvd (up i) (pu i)).trans_lt (uq i j)
  have fq (j : I) : B<q j := (fp 0).trans (pq 0 j)
  let C := (u 0*u 1*u 2)^2
  let M := testMultiplier B C*(C*q 2+1)
  let R := M*(q 0*q 1*q 2)^2
  have cp : 0<C := pow_pos (mul_pos (mul_pos (up 0) (up 1)) (up 2)) 2
  have mpos : 0<M := Nat.mul_pos (test_pos B C) (by omega)
  have qprod : 0 < (q 0*q 1*q 2)^2 :=
    pow_pos (mul_pos (mul_pos q0prime.pos q1prime.pos) q2prime.pos) 2
  have rp : 0<R := Nat.mul_pos mpos qprod
  have uc (i : I) : (u i)^2 ∣ C := by
    apply pow_dvd_pow_of_dvd _ 2
    fin_cases i
    · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have qr (j : I) : (q j)^2 ∣ R := by
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow_of_dvd _ 2
    fin_cases j
    · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have qc (j : I) : ¬ q j ∣ C := by
    intro d
    have e := (qp j).dvd_of_dvd_pow d
    have nd (i : I) : ¬ q j ∣ u i := fun h => (uq i j).not_ge (Nat.le_of_dvd (up i) h)
    rcases (qp j).dvd_mul.mp e with d|d
    · exact ((qp j).dvd_mul.mp d).elim (nd 0) (nd 1)
    · exact nd 2 d
  have sp (t : ℕ) (h : t.Prime) (d : t ∣ C) : ¬ t ∣ R := by
    intro e
    have nt : ¬ t ∣ testMultiplier B C :=
      fun h' => h.not_dvd_one ((test_coprime B C).gcd_eq_one ▸ Nat.dvd_gcd h' d)
    have nm : ¬ t ∣ C*q 2+1 := fun e =>
      h.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d _)).mpr e)
    have nv (j : I) : ¬ t ∣ q j := fun e =>
      qc j (((Nat.prime_dvd_prime_iff_eq h (qp j)).mp e) ▸ d)
    rcases h.dvd_mul.mp e with e|e
    · exact (h.dvd_mul.mp e).elim nt nm
    · rcases h.dvd_mul.mp (h.dvd_of_dvd_pow e) with e|e
      · exact (h.dvd_mul.mp e).elim (nv 0) (nv 1)
      · exact nv 2 e
  have co : R.Coprime C := Nat.coprime_of_dvd (fun t h e d => sp t h d e)
  have sep : C*q 2<R := by
    have m : C*q 2+1 ≤ M := Nat.le_mul_of_pos_left _ (test_pos B C)
    exact (Nat.lt_succ_self _).trans_le (m.trans (Nat.le_mul_of_pos_right M qprod))
  let W := value u q R C
  have pos (i j : I) : 0 < W i j :=
    (pow_pos (mul_pos rp (up i)) 3).trans_le (Nat.le_add_right _ _)
  have add := add_values u q R C
  have prim : Primitive W := values_primitive co uo q0prime q1prime (fun e => (by decide : (0:I)≠1) (qo.injective e))
    (fun t ht a b => no_common_gap_prime p0prime p1prime p01 (dvd_mul_left U p2) ht a b
      (uo.monotone (by decide : (0:I)≤2)))
  have rows (i : I) :
      @LocalCubes (p i) ⟨pp i⟩ W ∧ Marked (p i) W i := by
    let : Fact (p i).Prime := ⟨pp i⟩
    have d : p i ∣ C := (pu i).trans ((dvd_pow_self _ (by decide)).trans (uc i))
    exact marked_row up (fun j => (qp j).pos) rp cp (sp _ (pp i) d) d uc (pu i) (pn i) (offp i)
  have cols (j : I) :
      @LocalCubes (q j) ⟨qp j⟩ W ∧ Marked (q j) (fun k i => W i k) j := by
    let : Fact (q j).Prime := ⟨qp j⟩
    have d : q j ∣ R := (dvd_pow_self _ (by decide)).trans (qr j)
    have nd : ¬ (q j)^2 ∣ q j := fun e => (Nat.pow_dvd_pow_iff_le_right (qp j).one_lt |>.mp
      (show (q j)^2 ∣ (q j)^1 by simpa only [pow_one] using e)).not_gt (by decide)
    have off (k : I) (h : k≠j) : ¬ q j ∣ q k := fun e =>
      h (qo.injective ((Nat.prime_dvd_prime_iff_eq (qp j) (qp k)).mp e)).symm
    have a := marked_row (u:=q) (v:=u) (i:=j) (fun k => (qp k).pos) up cp rp (qc j) d qr dvd_rfl nd off
    have eq (k i : I) : value q u C R k i=W i k := by unfold W value; ac_rfl
    obtain ⟨⟨g,hg⟩,hm⟩ := a
    refine ⟨⟨fun i k => g k i, fun i k => by rw [← eq]; exact hg k i⟩,?_⟩
    have transposed : value q u C R = (fun k i => W i k) := funext fun k => funext (eq k)
    rwa [transposed] at hm
  have small (t : ℕ) (h : t.Prime) (tb : t≤B) : @LocalCubes t ⟨h⟩ W := by
    let : Fact t.Prime := ⟨h⟩
    suffices ex : ∀ i j, ∃ x : ℤ_[t], x^3 = (W i j : ℤ_[t]) by
      choose g hg using ex
      exact ⟨g,hg⟩
    intro i j
    by_cases tc : t∣C
    · exact (local_sum (mul_pos cp (qp j).pos) (dominates (sp t h tc) tc (uc i) (up i))).1
    · have tr : t∣R := (test_dvd h tb tc).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have tv : ¬ t∣q j := fun e => (tb.trans_lt (fq j)).ne ((Nat.prime_dvd_prime_iff_eq h (qp j)).mp e)
      obtain ⟨x,hx⟩ := (local_sum (mul_pos rp (up i)) (unit_dominates (u:=u i) tr tc tv)).1
      exact ⟨x,by simpa only [W,value,add_comm] using hx⟩
  refine ⟨W,p,q,⟨⟨u,q,R,C,fun i => ⟨up i,(qp i).pos⟩,rp,cp,rfl⟩, pp,qp,po,qo,fp,fq,pq,pos,add,value_injective cp uo qo sep,prim,
    cross_coprime pos add prim,(fun i => (rows i).2),(fun j => (cols j).2),?_,?_,?_,?_⟩⟩
  · intro t h e
    rcases e with bt|⟨i,rfl⟩|⟨j,rfl⟩
    · exact small t h bt
    · exact (rows i).1
    · exact (cols j).1
  · intro i j a e
    have ap : a≠0 := by
      intro z
      have h := pos i j
      rw [e,z] at h
      norm_num at h
    exact fermatLastTheoremThree (R*u i) (C*q j) a (mul_pos rp (up i)).ne'
      (mul_pos cp (qp j).pos).ne' ap e
  · intro i j
    apply Nat.add_le_add <;> apply Nat.pow_le_pow_left _ 3 <;> apply Nat.mul_le_mul_left
    · exact uo.monotone (Fin.le_last i)
    · exact qo.monotone (Fin.le_last j)
  · refine ⟨?_,height_bound hb p0hi (show p1 ≤ 4*B by omega) u2hi (up 2) vhi rfl rfl sep⟩
    have a : B<u 2 := (fp 2).trans_le up2
    have b : u 2 ≤ (R*u 2)^3 := calc
      _ ≤ R*u 2 := Nat.le_mul_of_pos_left _ rp
      _ ≤ _ := by simpa using Nat.pow_le_pow_right (mul_pos rp (up 2)) (show 1≤3 by decide)
    exact a.trans_le (b.trans (Nat.le_add_right _ _))

/-- The integer cutoff is floor(log₂(maximum value) / 440). -/
theorem Control.logarithmic {B : ℕ} {W : Table} {p q : I → ℕ} (H : Control B W p q)
    (t : ℕ) (h : t.Prime) (ht : t ≤ Nat.log 2 (W 2 2) / 440) : @LocalCubes t ⟨h⟩ W := by
  have e : Nat.log 2 (W 2 2) < 440*B+1 := by
    apply (Nat.log_lt_iff_lt_pow (by decide) (H.positive 2 2).ne').mpr
    exact H.height.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have b : Nat.log 2 (W 2 2) / 440 ≤ B := by omega
  exact H.localRoots t h (Or.inl (ht.trans b))

/-- The finite tested primes and the finite proposed support are
independently quantified. Every mark is outside both. -/
theorem finite_test_and_support (tested support : Finset ℕ) (lower : ℕ) :
    ∃ (B : ℕ) (W : Table) (p q : I → ℕ), lower ≤ B ∧ Control B W p q ∧
      (∀ i, p i ∉ tested ∧ p i ∉ support) ∧ (∀ j, q j ∉ tested ∧ q j ∉ support) ∧
      ∀ t : ℕ, ∀ h : t.Prime, t ∈ tested → @LocalCubes t ⟨h⟩ W := by
  let B := max 2 (max lower ((tested ∪ support).sup id))
  have bound (t : ℕ) (h : t ∈ tested ∪ support) : t≤B :=
    (Finset.le_sup (f:=id) h).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨W,p,q,H⟩ := bounded_control B (le_max_left _ _)
  have fresh (t : ℕ) (ht : B<t) : t ∉ tested ∧ t ∉ support := by
    constructor
    · intro e
      exact ht.not_ge (bound t (Finset.mem_union.mpr (Or.inl e)))
    · intro e
      exact ht.not_ge (bound t (Finset.mem_union.mpr (Or.inr e)))
  exact ⟨B,W,p,q,(le_max_left _ _).trans (le_max_right _ _),H,
    (fun i => fresh _ (H.freshRows i)),(fun j => fresh _ (H.freshCols j)),
    fun t h ht => H.localRoots t h (Or.inl (bound t (Finset.mem_union.mpr (Or.inl ht))))⟩

#print axioms cubeContent_dvd
#print axioms cross_coprime
#print axioms bounded_control
#print axioms Control.logarithmic
#print axioms finite_test_and_support

end OMA.SemiMagicCubes.WholeSquareAdaptivePrimeControl
