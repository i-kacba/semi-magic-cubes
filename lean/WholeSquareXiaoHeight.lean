import WholeSquareXiaoMatching
import WholeSquareTransverseCofactor

/-! A height bound from the nine residues after removing transversal contents. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHeight

open ResearchClaims WholeSquareXiaoMatching
open scoped BigOperators

def total (r : Grid ℤ) := ∏ i, ∏ j, r i j
def line (r : Grid ℤ) (i : I) := ∏ j, r i j
def column (r : Grid ℤ) (j : I) := ∏ i, r i j
def minor (r : Grid ℤ) (i j : I) :=
  (r (i+1) (j+1)*r (i+2) (j+2))^3-(r (i+1) (j+2)*r (i+2) (j+1))^3
def block (r : Grid ℤ) (i j : I) :=
  r (i+1) (j+1)*r (i+1) (j+2)*r (i+2) (j+1)*r (i+2) (j+2)
def card (r : Grid ℤ) (i j : I) : ℕ := if minor r i j=0 then 1 else (minor r i j).natAbs
def charge (r : Grid ℤ) : ℕ := ∏ i, ∏ j, card r i j

structure Data where
  root : Grid ℤ
  r : Grid ℤ
  u : I → ℕ
  v : I → ℕ
  S : ℕ
  rpos : ∀ i j, 0<r i j
  up : ∀ i, 0<u i
  vp : ∀ j, 0<v j
  sp : 0<S
  factor : ∀ i j, root i j=(u i:ℤ)*r i j*v j
  rows : ∀ i, (∑ j, (root i j)^3)=(S:ℤ)
  cols : ∀ j, (∑ i, (root i j)^3)=(S:ℤ)
  primitive : ∀ (p : ℕ), p.Prime → ¬ ∀ i j, (p:ℤ)∣root i j

namespace Data

variable (X : Data)

def P : ℕ := (∏ i, X.u i)*(∏ j, X.v j)

theorem root_pos (i j : I) : 0<X.root i j := by
  rw [X.factor]
  exact mul_pos (mul_pos (by exact_mod_cast X.up i) (X.rpos i j))
    (by exact_mod_cast X.vp j)

private theorem cubes (i j : I) :
    (X.root i j)^3=(X.u i:ℤ)^3*(X.r i j)^3*(X.v j:ℤ)^3 := by
  rw [X.factor,mul_pow,mul_pow]

private theorem left_dvd (i j : I) : (X.u i:ℤ)^3∣(X.root i j)^3 := by
  rw [X.cubes i j, mul_assoc]
  exact dvd_mul_right _ _

private theorem right_dvd (i j : I) : (X.v j:ℤ)^3∣(X.root i j)^3 := by
  rw [X.cubes i j]
  exact dvd_mul_left _ _

theorem scale_dvd_left (i : I) : (X.u i)^3∣X.S := by
  apply Int.natCast_dvd_natCast.mp
  push_cast
  rw [←X.rows i]
  exact Finset.dvd_sum fun j _ => X.left_dvd i j

theorem scale_dvd_right (j : I) : (X.v j)^3∣X.S := by
  apply Int.natCast_dvd_natCast.mp
  push_cast
  rw [←X.cols j]
  exact Finset.dvd_sum fun i _ => X.right_dvd i j

private theorem cycle_sum (f : I → ℤ) (i : I) :
    f i+f (i+1)+f (i+2)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1+f 2+f 0=f 0+f 1+f 2; ring
  · change f 2+f 0+f 1=f 0+f 1+f 2; ring

private theorem close_sum {p a b c S : ℤ} (s : p∣S) (da : p∣a) (db : p∣b)
    (e : a+b+c=S) : p∣c := by
  have f : S-a-b=c := by omega
  rw [←f]
  exact dvd_sub (dvd_sub s da) db

private theorem close_any {p S : ℤ} (f : I → ℤ) (sum : (∑ i, f i)=S)
    {i j : I} (ne : i≠j) (di : p∣f i) (dj : p∣f j) (sp : p∣S) :
    ∀ k, p∣f k := by
  rw [Fin.sum_univ_three] at sum
  intro k
  by_cases a : k=i
  · simpa only [a] using di
  by_cases b : k=j
  · simpa only [b] using dj
  have orders : ∀ i j k : I, i≠j → k≠i → k≠j →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by decide
  rcases orders i j k ne a b with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals exact close_sum sp di dj (by omega)

theorem unique_left {p : ℕ} (hp : p.Prime) {i j : I}
    (di : p∣X.u i) (dj : p∣X.u j) : i=j := by
  by_contra ne
  have lift (k c : I) (h : p∣X.u k) : (p:ℤ)∣(X.root k c)^3 :=
    (Int.natCast_dvd_natCast.mpr h).trans ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans
      (X.left_dvd k c))
  have s : (p:ℤ)∣(X.S:ℤ) := by
    rw [←X.rows i]
    exact Finset.dvd_sum fun c _ => lift i c di
  exact X.primitive p hp fun k c => (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (close_any (fun l => (X.root l c)^3) (X.cols c) ne (lift i c di) (lift j c dj) s k)

theorem unique_right {p : ℕ} (hp : p.Prime) {i j : I}
    (di : p∣X.v i) (dj : p∣X.v j) : i=j := by
  by_contra ne
  have lift (k c : I) (h : p∣X.v k) : (p:ℤ)∣(X.root c k)^3 :=
    (Int.natCast_dvd_natCast.mpr h).trans ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans
      (X.right_dvd c k))
  have s : (p:ℤ)∣(X.S:ℤ) := by
    rw [←X.cols i]
    exact Finset.dvd_sum fun c _ => lift i c di
  exact X.primitive p hp fun c k => (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (close_any (fun l => (X.root c l)^3) (X.rows c) ne (lift i c di) (lift j c dj) s k)

/-- At a prime shared by two crossing scales all four complementary entries
are units. If one vanished, the row and column sums would force all to vanish. -/
theorem complementary_unit {p : ℕ} (hp : p.Prime) {i j k l : I}
    (di : p∣X.u i) (dj : p∣X.v j) (ki : k≠i) (lj : l≠j) :
    ¬ (p:ℤ) ∣ X.root k l := by
  intro d
  have hi (c : I) : (p:ℤ)∣(X.root i c)^3 :=
    (Int.natCast_dvd_natCast.mpr di).trans ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans
      (X.left_dvd i c))
  have hj (c : I) : (p:ℤ)∣(X.root c j)^3 :=
    (Int.natCast_dvd_natCast.mpr dj).trans ((dvd_pow_self _ (by decide : (3:ℕ)≠0)).trans
      (X.right_dvd c j))
  have s : (p:ℤ)∣(X.S:ℤ) := by
    rw [←X.rows i]
    exact Finset.dvd_sum fun c _ => hi c
  have cube : (p:ℤ)∣(X.root k l)^3 := d.trans (dvd_pow_self _ (by decide : (3:ℕ)≠0))
  have allK := close_any (fun c => (X.root k c)^3) (X.rows k) lj cube (hj k) s
  exact X.primitive p hp fun r c => (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (close_any (fun t => (X.root t c)^3) (X.cols c) ki (allK c) (hi c) s r)

private theorem comp_ne (i : I) : i+1≠i ∧ i+2≠i := by fin_cases i <;> decide

private theorem pow_dvd_of_unit {p n : ℕ} (hp : p.Prime) {a b : ℤ}
    (unit : ¬ (p:ℤ)∣a) (h : (p:ℤ)^n∣a*b) :
    (p:ℤ)^n∣b := by
  have cp : IsCoprime (p:ℤ) a := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr unit
  exact (cp.pow_left).dvd_of_dvd_mul_left h

private theorem row_two {k j : I} (p : ℕ) (hp : p.Prime)
    (uk : ¬ p∣X.u k) {n : ℕ} (vv : p^n∣X.v j) :
    (p:ℤ)^(3*n)∣(X.r k (j+1))^3*(X.v (j+1):ℤ)^3+
                 (X.r k (j+2))^3*(X.v (j+2):ℤ)^3 := by
  have dv : (p:ℤ)^(3*n)∣(X.v j:ℤ)^3 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast vv) 3
  have ds : (p:ℤ)^(3*n)∣(X.S:ℤ) := dv.trans (by exact_mod_cast X.scale_dvd_right j)
  have h := (cycle_sum (fun c => (X.root k c)^3) j).trans (X.rows k)
  have two : (p:ℤ)^(3*n)∣(X.root k (j+1))^3+(X.root k (j+2))^3 := by
    have eq : (X.root k (j+1))^3+(X.root k (j+2))^3=(X.S:ℤ)-(X.root k j)^3 := by omega
    rw [eq]
    exact dvd_sub ds (dv.trans (X.right_dvd k j))
  rw [X.cubes k (j+1),X.cubes k (j+2)] at two
  have factor : (p:ℤ)^(3*n)∣(X.u k:ℤ)^3*
      ((X.r k (j+1))^3*(X.v (j+1):ℤ)^3+(X.r k (j+2))^3*(X.v (j+2):ℤ)^3) := by
    simpa only [mul_add,mul_assoc] using two
  exact pow_dvd_of_unit hp (fun div => uk (Int.natCast_dvd_natCast.mp
    ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow div))) factor

theorem shared_minor {p : ℕ} (hp : p.Prime) {i j : I}
    (ui : p∣X.u i) (vj : p∣X.v j) {n : ℕ} (deep : p^n∣X.v j) :
    (p:ℤ)^(3*n)∣minor X.r i j := by
  have a := X.row_two (j:=j) p hp
    (fun h => (comp_ne i).1 (X.unique_left hp h ui)) deep
  have b := X.row_two (j:=j) p hp
    (fun h => (comp_ne i).2 (X.unique_left hp h ui)) deep
  have e : (X.v (j+1):ℤ)^3*minor X.r i j =
      (X.r (i+2) (j+2))^3*((X.r (i+1) (j+1))^3*(X.v (j+1):ℤ)^3+
                            (X.r (i+1) (j+2))^3*(X.v (j+2):ℤ)^3) -
      (X.r (i+1) (j+2))^3*((X.r (i+2) (j+1))^3*(X.v (j+1):ℤ)^3+
                            (X.r (i+2) (j+2))^3*(X.v (j+2):ℤ)^3) := by
    dsimp [minor]
    ring
  apply pow_dvd_of_unit hp (a:=(X.v (j+1):ℤ)^3)
  · intro h
    exact (comp_ne j).1 (X.unique_right hp
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)) vj)
  · rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

private theorem corner_zero_minor {i j : I} (zero : minor X.r i j=0) :
    (X.root (i+1) (j+1))^3*((X.S:ℤ)+(X.root i j)^3) =
      ((X.S:ℤ)-(X.root (i+1) j)^3)*((X.S:ℤ)-(X.root i (j+1))^3) := by
  have rank : (X.root (i+1) (j+1))^3*(X.root (i+2) (j+2))^3 =
      (X.root (i+1) (j+2))^3*(X.root (i+2) (j+1))^3 := by
    rw [X.cubes (i+1) (j+1),X.cubes (i+2) (j+2),X.cubes (i+1) (j+2),X.cubes (i+2) (j+1)]
    dsimp [minor] at zero
    linear_combination
      ((X.u (i+1):ℤ)^3*(X.u (i+2):ℤ)^3*(X.v (j+1):ℤ)^3*(X.v (j+2):ℤ)^3)*zero
  have left := (cycle_sum (fun k => (X.root k j)^3) i).trans (X.cols j)
  have upper := (cycle_sum (fun k => (X.root k (j+1))^3) i).trans (X.cols (j+1))
  have near := (cycle_sum (fun l => (X.root (i+1) l)^3) j).trans (X.rows (i+1))
  have far := (cycle_sum (fun l => (X.root (i+2) l)^3) j).trans (X.rows (i+2))
  have se : (X.S:ℤ)+(X.root i j)^3 =
      (X.root (i+1) (j+1))^3+(X.root (i+1) (j+2))^3+
      (X.root (i+2) (j+1))^3+(X.root (i+2) (j+2))^3 := by
    linear_combination left-near-far
  have su : (X.S:ℤ)-(X.root i (j+1))^3 =
      (X.root (i+1) (j+1))^3+(X.root (i+2) (j+1))^3 := by omega
  have sn : (X.S:ℤ)-(X.root (i+1) j)^3 =
      (X.root (i+1) (j+1))^3+(X.root (i+1) (j+2))^3 := by omega
  rw [se,su,sn]
  linear_combination rank

theorem shared_zero {p : ℕ} (hp : p.Prime) {i j : I}
    (ui : p∣X.u i) (vj : p∣X.v j) {m n : ℕ} (ul : p^m∣X.u i)
    (vr : p^n∣X.v j) (zero : minor X.r i j=0) :
    p^(3*(m+n))∣X.S := by
  have pow_cast {s t : ℕ} (d : p^s∣t) : (p:ℤ)^(3*s)∣(t:ℤ)^3 := by
    rw [mul_comm,pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast d) 3
  have du := pow_cast ul
  have dv := pow_cast vr
  have us : (p:ℤ)^(3*m)∣(X.S:ℤ) := du.trans (by exact_mod_cast X.scale_dvd_left i)
  have vs : (p:ℤ)^(3*n)∣(X.S:ℤ) := dv.trans (by exact_mod_cast X.scale_dvd_right j)
  have product := mul_dvd_mul (dvd_sub vs (dv.trans (X.right_dvd (i+1) j)))
    (dvd_sub us (du.trans (X.left_dvd i (j+1))))
  rw [←X.corner_zero_minor zero,←pow_add] at product
  have inner : (p:ℤ)^(3*(m+n))∣(X.S:ℤ)+(X.root i j)^3 := by
    apply pow_dvd_of_unit hp (a:=(X.root (i+1) (j+1))^3)
    · exact fun h => X.complementary_unit hp ui vj (comp_ne i).1 (comp_ne j).1
        ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
    · simpa only [Nat.mul_add,add_comm] using product
  have center : (p:ℤ)^(3*(m+n))∣(X.root i j)^3 := by
    rw [mul_add,pow_add,X.cubes i j]
    have d := mul_dvd_mul du dv
    rw [show (X.u i:ℤ)^3*(X.r i j)^3*(X.v j:ℤ)^3 =
      ((X.u i:ℤ)^3*(X.v j:ℤ)^3)*(X.r i j)^3 by ring]
    exact dvd_mul_of_dvd_left d _
  apply Int.natCast_dvd_natCast.mp
  push_cast
  simpa only [add_sub_cancel_right] using dvd_sub inner center

private theorem base_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (nz : n≠0)
    (pos : 0<n.factorization p) : p∣n := by
  have h := (hp.pow_dvd_iff_le_factorization nz).mpr (show 1≤n.factorization p from pos)
  simpa only [pow_one] using h

private theorem single_order (f : I → ℕ) (fp : ∀ i, 0<f i) (p : ℕ)
    (unique : ∀ {i j}, p∣f i → p∣f j → i=j) :
    ∃ i, (∏ j, f j).factorization p=(f i).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => (fp i).ne')]
  by_cases occ : ∃ i, p∣f i
  · obtain ⟨i,hi⟩ := occ
    refine ⟨i,Finset.sum_eq_single i (fun j _ ne => ?_) (by simp)⟩
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => ne (unique h hi))
  · refine ⟨0,?_⟩
    have all (i : I) := Nat.factorization_eq_zero_of_not_dvd (fun h => occ ⟨i,h⟩)
    simp only [all,Finset.sum_const_zero]

private theorem card_pos (r : Grid ℤ) (i j : I) : 0<card r i j := by
  by_cases z : minor r i j=0
  · simp [card,z]
  · simpa only [card,if_neg z] using Int.natAbs_pos.mpr z

theorem charge_pos (r : Grid ℤ) : 0<charge r :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => card_pos r i j

/-- Every overlap is paid by a nonzero minor or by the full combined order
in the common sum. The prime split is valid at 2 and 3. -/
theorem scale_cube_dvd : X.P^3 ∣ X.S*charge X.r := by
  have up : 0 < ∏ i, X.u i := Finset.prod_pos fun i _ => X.up i
  have vp : 0 < ∏ i, X.v i := Finset.prod_pos fun i _ => X.vp i
  have cp := charge_pos X.r
  have pp : 0<X.P := mul_pos up vp
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ pp.ne') (mul_ne_zero X.sp.ne' cp.ne')).mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨i,mi⟩ := single_order X.u X.up p (fun di dj => X.unique_left hp di dj)
    obtain ⟨j,mj⟩ := single_order X.v X.vp p (fun di dj => X.unique_right hp di dj)
    let m := (X.u i).factorization p
    let n := (X.v j).factorization p
    have u : p^m∣X.u i := (hp.pow_dvd_iff_le_factorization (X.up i).ne').mpr le_rfl
    have v : p^n∣X.v j := (hp.pow_dvd_iff_le_factorization (X.vp j).ne').mpr le_rfl
    have lm : 3*m≤X.S.factorization p := by
      apply (hp.pow_dvd_iff_le_factorization X.sp.ne').mp
      rw [mul_comm,pow_mul]
      exact (pow_dvd_pow_of_dvd u 3).trans (X.scale_dvd_left i)
    have ln : 3*n≤X.S.factorization p := by
      apply (hp.pow_dvd_iff_le_factorization X.sp.ne').mp
      rw [mul_comm,pow_mul]
      exact (pow_dvd_pow_of_dvd v 3).trans (X.scale_dvd_right j)
    simp only [P,Nat.factorization_pow,Nat.factorization_mul up.ne' vp.ne',
      Nat.factorization_mul X.sp.ne' cp.ne',Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,mi,mj]
    change 3*(m+n)≤X.S.factorization p+(charge X.r).factorization p
    by_cases mp : m=0
    · omega
    by_cases np : n=0
    · omega
    have ui := base_dvd hp (X.up i).ne' (Nat.pos_of_ne_zero mp)
    have vj := base_dvd hp (X.vp j).ne' (Nat.pos_of_ne_zero np)
    by_cases z : minor X.r i j=0
    · exact ((hp.pow_dvd_iff_le_factorization X.sp.ne').mp
        (X.shared_zero hp ui vj u v z)).trans (Nat.le_add_right _ _)
    · have ncharge : 3*n≤(charge X.r).factorization p := by
        apply (hp.pow_dvd_iff_le_factorization cp.ne').mp
        have h : p^(3*n)∣card X.r i j := by
          simpa only [card,if_neg z,Int.natAbs_pow,Int.natAbs_natCast] using
            Int.natAbs_dvd_natAbs.mpr (X.shared_minor hp ui vj v)
        exact h.trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem row_dvd (r : Grid ℤ) (i j : I) : r i j∣line r i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

private theorem line_pos (i : I) : 0<line X.r i :=
  Finset.prod_pos fun j _ => X.rpos i j

private theorem row_lower (i : I) :
    (X.u i:ℤ)^3*(∑ j, (X.v j:ℤ)^3) ≤ (X.S:ℤ) := by
  rw [←X.rows i,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [X.cubes i j]
  have rp : (1:ℤ) ≤ (X.r i j)^3 := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤1) (show (1:ℤ)≤X.r i j from X.rpos i j) 3
    simpa only [one_pow] using h
  have u : (0:ℤ)≤(X.u i:ℤ)^3 := by positivity
  have v : (0:ℤ)≤(X.v j:ℤ)^3 := by positivity
  calc
    _ = (X.u i:ℤ)^3*1*(X.v j:ℤ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rp u) v

private theorem row_upper (i : I) :
    (X.S:ℤ) ≤ ((X.u i:ℤ)*line X.r i)^3*(∑ j, (X.v j:ℤ)^3) := by
  rw [←X.rows i,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [X.cubes i j,mul_pow]
  have rr := Int.le_of_dvd (X.line_pos i) (row_dvd X.r i j)
  have u : (0:ℤ)≤(X.u i:ℤ)^3 := by positivity
  have v : (0:ℤ)≤(X.v j:ℤ)^3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (X.rpos i j).le rr 3) u) v

theorem row_compare (i k : I) : (X.u i:ℤ) ≤ (X.u k:ℤ)*line X.r k := by
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
  have sumpos : 0 < (∑ j, (X.v j:ℤ)^3) :=
    Finset.sum_pos (fun j _ => pow_pos (by exact_mod_cast X.vp j) 3) Finset.univ_nonempty
  exact le_of_mul_le_mul_right ((X.row_lower i).trans (X.row_upper k)) sumpos

private def transpose : Data where
  root i j := X.root j i
  r i j := X.r j i
  u := X.v
  v := X.u
  S := X.S
  rpos i j := X.rpos j i
  up := X.vp
  vp := X.up
  sp := X.sp
  factor i j := by rw [X.factor]; ring
  rows := X.cols
  cols := X.rows
  primitive p hp h := X.primitive p hp (fun i j => h j i)

theorem col_compare (j l : I) : (X.v j:ℤ) ≤ (X.v l:ℤ)*column X.r l :=
  X.transpose.row_compare j l

private def rowOther (r : Grid ℤ) (i : I) := line r (i+1)*line r (i+2)
private def colOther (r : Grid ℤ) (j : I) := column r (j+1)*column r (j+2)

private theorem cycle_prod (f : I → ℤ) (i : I) :
    f i*(f (i+1)*f (i+2))=∏ k, f k := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · change f 0*(f 1*f 2)=f 0*f 1*f 2; ring
  · change f 1*(f 2*f 0)=f 0*f 1*f 2; ring
  · change f 2*(f 0*f 1)=f 0*f 1*f 2; ring

private theorem split_line (r : Grid ℤ) (i : I) : line r i*rowOther r i=total r := by
  exact cycle_prod (line r) i

private theorem split_col (r : Grid ℤ) (j : I) : column r j*colOther r j=total r := by
  unfold colOther total
  rw [cycle_prod (column r)]
  exact Finset.prod_comm

private theorem residue_dvd (r : Grid ℤ) (i j : I) :
    r i j^3*rowOther r i*colOther r j∣(total r)^3 := by
  have a : r i j*rowOther r i∣total r := by
    rw [←split_line r i]
    exact mul_dvd_mul (row_dvd r i j) (dvd_refl _)
  have b : r i j*colOther r j∣total r := by
    rw [←split_col r j]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) (dvd_refl _)
  have c : r i j∣total r := (row_dvd r i j).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [show r i j^3*rowOther r i*colOther r j =
    (r i j*rowOther r i)*(r i j*colOther r j)*r i j by ring,
    show (total r)^3=total r*total r*total r by ring]
  exact mul_dvd_mul (mul_dvd_mul a b) c

private def scalesOther (i j : I) : ℤ :=
  (X.u (i+1):ℤ)*X.u (i+2)*X.v (j+1)*X.v (j+2)

private theorem split_scales (i j : I) :
    (X.P:ℤ)=((X.u i:ℤ)*X.v j)*X.scalesOther i j := by
  unfold P scalesOther
  simp only [Nat.cast_mul,Nat.cast_prod]
  rw [←cycle_prod (fun k => (X.u k:ℤ)) i,←cycle_prod (fun k => (X.v k:ℤ)) j]
  ring

theorem height_with_scale_bound (i j : I) (k : ℕ) (kpos : 0<k)
    (scale : X.P^3 ∣ X.S*k) (cap : (X.S:ℤ)≤3*(X.root i j)^3) :
    (X.root i j)^6 ≤ 3*(k:ℤ)*(total X.r)^9 := by
  let a : ℤ := X.u i
  let b : ℤ := X.v j
  let t := X.r i j
  let L := rowOther X.r i
  let R := colOther X.r j
  let W := X.scalesOther i j
  let K : ℤ := k
  have up (k : I) : 0<(X.u k:ℤ) := by exact_mod_cast X.up k
  have vp (k : I) : 0<(X.v k:ℤ) := by exact_mod_cast X.vp k
  have ap : 0<a := up i
  have bp : 0<b := vp j
  have tp : 0<t := X.rpos i j
  have lp : 0<L := mul_pos (X.line_pos _) (X.line_pos _)
  have colp (k : I) : 0<column X.r k := Finset.prod_pos fun r _ => X.rpos r k
  have rp : 0<R := mul_pos (colp _) (colp _)
  have wp : 0<W := mul_pos (mul_pos (mul_pos (up _) (up _)) (vp _)) (vp _)
  have kp : 0<K := by dsimp only [K]; exact_mod_cast kpos
  have fact : X.root i j=a*b*t := by rw [X.factor]; dsimp [a,b,t]; ring
  have scale_le : ((X.P:ℤ)^3)≤(X.S:ℤ)*K := by
    dsimp only [K]
    exact_mod_cast Nat.le_of_dvd (mul_pos X.sp kpos) scale
  have W3 : W^3≤3*K*t^3 := by
    have h := scale_le.trans (mul_le_mul_of_nonneg_right cap kp.le)
    rw [X.split_scales i j,fact,mul_pow,mul_pow] at h
    apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ap bp) 3)
    convert h using 1 <;> ring
  have ai : a*a≤((X.u (i+1):ℤ)*line X.r (i+1))*((X.u (i+2):ℤ)*line X.r (i+2)) :=
    mul_le_mul (X.row_compare i (i+1)) (X.row_compare i (i+2)) ap.le
      (mul_nonneg (up _).le (X.line_pos _).le)
  have bj : b*b≤((X.v (j+1):ℤ)*column X.r (j+1))*((X.v (j+2):ℤ)*column X.r (j+2)) :=
    mul_le_mul (X.col_compare j (j+1)) (X.col_compare j (j+2)) bp.le
      (mul_nonneg (vp _).le (colp _).le)
  have ab : (a*b)^2≤W*L*R := by
    have nonneg : 0≤((X.u (i+1):ℤ)*line X.r (i+1))*((X.u (i+2):ℤ)*line X.r (i+2)) :=
      (mul_pos (mul_pos (up _) (X.line_pos _)) (mul_pos (up _) (X.line_pos _))).le
    calc
      _ = (a*a)*(b*b) := by ring
      _ ≤ _ := mul_le_mul ai bj (mul_nonneg bp.le bp.le) nonneg
      _ = _ := by dsimp only [W,L,R,scalesOther,rowOther,colOther]; ring
  have Bp : 0<total X.r :=
    Finset.prod_pos fun k _ => Finset.prod_pos fun l _ => X.rpos k l
  have res : t^3*L*R≤(total X.r)^3 :=
    Int.le_of_dvd (pow_pos Bp _) (residue_dvd X.r i j)
  calc
    _ = ((a*b)^2*t^2)^3 := by rw [fact]; ring
    _ ≤ ((W*L*R)*t^2)^3 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ab (sq_nonneg t)) 3
    _ = W^3*(L*R*t^2)^3 := by ring
    _ ≤ (3*K*t^3)*(L*R*t^2)^3 :=
      mul_le_mul_of_nonneg_right W3 (by positivity)
    _ = 3*K*(t^3*L*R)^3 := by ring
    _ ≤ 3*K*((total X.r)^3)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) res 3) (by positivity)
    _ = _ := by ring

theorem height_with_charge (i j : I) (cap : (X.S:ℤ)≤3*(X.root i j)^3) :
    (X.root i j)^6 ≤ 3*(charge X.r:ℤ)*(total X.r)^9 :=
  X.height_with_scale_bound i j _ (charge_pos X.r) X.scale_cube_dvd cap

end Data

private theorem block_pos {r : Grid ℤ} (rp : ∀ i j, 0<r i j) (i j : I) :
    0<block r i j := mul_pos (mul_pos (mul_pos (rp _ _) (rp _ _)) (rp _ _)) (rp _ _)

theorem local_charge_le {r : Grid ℤ} (rp : ∀ i j, 0<r i j) (i j : I) :
    (card r i j:ℤ)≤(block r i j)^3 := by
  by_cases z : minor r i j=0
  · have h := pow_pos (block_pos rp i j) 3
    simp only [card,if_pos z,Nat.cast_one]
    omega
  · rw [card,if_neg z,Int.natCast_natAbs]
    let d := r (i+1) (j+1)*r (i+2) (j+2)
    let e := r (i+1) (j+2)*r (i+2) (j+1)
    have dp : 0<d := mul_pos (rp _ _) (rp _ _)
    have ep : 0<e := mul_pos (rp _ _) (rp _ _)
    have factor : block r i j=d*e := by unfold block d e; ring
    have du : d≤block r i j := by
      rw [factor]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤e from ep) dp.le
    have eu : e≤block r i j := by
      rw [factor]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤d from dp) ep.le
    change |d^3-e^3|≤(block r i j)^3
    exact abs_le.mpr ⟨by linarith only [pow_le_pow_left₀ ep.le eu 3,pow_nonneg dp.le 3],
      by linarith only [pow_le_pow_left₀ dp.le du 3,pow_nonneg ep.le 3]⟩

theorem charge_le {r : Grid ℤ} (rp : ∀ i j, 0<r i j) :
    (charge r:ℤ)≤(total r)^12 := by
  simp only [charge,Nat.cast_prod]
  calc
    _ ≤ ∏ i, ∏ j, (block r i j)^3 :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
        Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => local_charge_le rp i j
    _ = _ := by
      simp only [total,Fin.prod_univ_three]
      simp only [block,show (0:I)+1=1 by decide,show (0:I)+2=2 by decide,
        show (1:I)+1=2 by decide,show (1:I)+2=0 by decide,
        show (2:I)+1=0 by decide,show (2:I)+2=1 by decide]
      ring

open WholeSquarePrimitiveFiniteness (candidates)

def gridData {g : Grid ℤ} (hg : g∈candidates) : Data := by
  let a := crossNat g
  let s : ℕ := ∑ j, (a 0 j)^3
  have gp (i j : I) : 0<cross g i j := hg.1.2.1 _ _
  have lift (i j : I) : (a i j:ℤ)=cross g i j := Int.toNat_of_nonneg (gp i j).le
  have ap (i j : I) : 0<a i j := by
    exact_mod_cast (show (0:ℤ)<(a i j:ℤ) by rw [lift]; exact gp i j)
  have pp (i j : I) : 0<rowFactor a i*remainder a i j*colFactor a j := by
    rw [←removal_factor]; exact ap i j
  let cubes : Grid ℚ := fun i j => (g i j:ℚ)^3
  have cs := cross_sums (a:=cubes) (fun i j => by
    dsimp only [cubes]; exact_mod_cast hg.1.2.2.2.2 i j)
  have cv (i j : I) : cross cubes i j=((cross g i j:ℤ):ℚ)^3 := rfl
  simp only [cv] at cs
  have sum_cast : (s:ℤ)=∑ j, (cross g 0 j)^3 := by
    simp only [s,Nat.cast_sum,Nat.cast_pow,lift]
  refine ⟨cross g, (fun i j => (remainder a i j:ℤ)), rowFactor a,colFactor a,s,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have hp : 0<remainder a i j := by
      apply Nat.pos_of_ne_zero
      intro z
      simpa [z] using pp i j
    exact_mod_cast hp
  · intro i
    apply Nat.pos_of_ne_zero
    intro z
    simpa [z] using pp i 0
  · intro j
    apply Nat.pos_of_ne_zero
    intro z
    simpa [z] using pp 0 j
  · exact Finset.sum_pos (fun j _ => pow_pos (ap 0 j) 3) Finset.univ_nonempty
  · intro i j
    have eq := congrArg (fun n : ℕ => (n:ℤ)) (removal_factor a i j)
    rw [lift i j] at eq
    exact_mod_cast eq
  · intro i
    rw [sum_cast]
    exact_mod_cast (cs.1 i).trans (cs.1 0).symm
  · intro j
    rw [sum_cast]
    exact_mod_cast (cs.2 j).trans (cs.1 0).symm
  · intro p hp all
    exact hg.2 p hp fun i j => by simpa only [cross_back] using all (j-i) (j+i)

theorem grid_with_scale_bound {g : Grid ℤ} (hg : g∈candidates) (k : ℕ) (kp : 0<k)
    (scale : (gridData hg).P^3 ∣ (gridData hg).S*k) :
    g 2 2^6 ≤ 3*(k:ℤ)*(budget g:ℤ)^9 := by
  let X := gridData hg
  have each (i j : I) : X.root i j≤g 2 2 := by
    change cross g i j≤g 2 2
    unfold cross
    exact ((hg.1.2.2.1 _).monotone (by omega)).trans
      ((hg.1.2.2.2.1 2).monotone (by omega))
  have s : (X.S:ℤ)≤3*(g 2 2)^3 := by
    rw [←X.rows 0,Fin.sum_univ_three]
    have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
    linarith only [cube (each 0 0),cube (each 0 1),cube (each 0 2)]
  have eq : X.root 0 1=g 2 2 := rfl
  have B : total X.r=(budget g:ℤ) := by
    simp only [total,budget,Nat.cast_prod,X,gridData]
  have h := X.height_with_scale_bound 0 1 k kp scale (by rwa [eq])
  rwa [eq,B] at h

theorem grid_with_charge {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^6 ≤ 3*(charge (gridData hg).r:ℤ)*(budget g:ℤ)^9 :=
  grid_with_scale_bound hg _ (Data.charge_pos (gridData hg).r) (gridData hg).scale_cube_dvd

theorem grid_height {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^6 ≤ 3*(budget g:ℤ)^21 := by
  let X := gridData hg
  have E := charge_le X.rpos
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  rw [B] at E
  calc
    _ ≤ 3*(charge X.r:ℤ)*(budget g:ℤ)^9 := grid_with_charge hg
    _ ≤ 3*(budget g:ℤ)^12*(budget g:ℤ)^9 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (by decide)) (by positivity)
    _ = _ := by ring

/-- A subcritical growth bound for the residue product gives an absolute
height bound. Exponents are kept integral to include the endpoint test. -/
theorem power_budget_cutoff {g : Grid ℤ} (hg : g∈candidates) {C : ℤ}
    {m n : ℕ} (margin : 21*m≤6*n) (small : (budget g:ℤ)^n≤C*g 2 2^m) :
    (g 2 2)^(6*n-21*m)≤3^n*C^21 := by
  let Z := g 2 2
  let B : ℤ := budget g
  have zp : 0<Z := hg.1.2.1 2 2
  have split : (6*n-21*m)+21*m=6*n := Nat.sub_add_cancel margin
  apply le_of_mul_le_mul_right _ (pow_pos zp (21*m))
  calc
    Z^(6*n-21*m)*Z^(21*m) = (Z^6)^n := by rw [←pow_add,split,pow_mul]
    _ ≤ (3*B^21)^n := pow_le_pow_left₀ (by positivity) (grid_height hg) n
    _ = 3^n*(B^n)^21 := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 21 n]
    _ ≤ 3^n*(C*Z^m)^21 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 21) (by positivity)
    _ = (3^n*C^21)*Z^(21*m) := by rw [mul_pow,←pow_mul,mul_comm 21 m,mul_assoc]

theorem quarter_budget_cutoff {g : Grid ℤ} (hg : g∈candidates) {C : ℤ}
    (small : (budget g:ℤ)^4≤C*g 2 2) : (g 2 2)^3≤81*C^21 := by
  have h := power_budget_cutoff hg (m:=1) (n:=4) (by decide) (by simpa only [pow_one] using small)
  exact h

/-- A comparison with the cofactor can transfer a power upper bound to
the residual product. The required exponent relation is explicit. -/
theorem cofactor_budget_cutoff {g : Grid ℤ} (hg : g∈candidates) {S : Finset ℕ}
    {C D : ℤ} (cp : 0≤C) {m n k : ℕ} (margin : 21*m≤6*(n*k))
    (bridge : (budget g:ℤ)^n≤C*WholeSquareDoubleLineCofactorAspect.afterInert g S)
    (cap : (WholeSquareDoubleLineCofactorAspect.afterInert g S)^k≤D*g 2 2^m) :
    (g 2 2)^(6*(n*k)-21*m)≤3^(n*k)*(C^k*D)^21 := by
  let Q := WholeSquareDoubleLineCofactorAspect.afterInert g S
  apply power_budget_cutoff hg margin
  calc
    (budget g:ℤ)^(n*k) = ((budget g:ℤ)^n)^k := by rw [pow_mul]
    _ ≤ (C*Q)^k := pow_le_pow_left₀ (by positivity) bridge k
    _ = C^k*Q^k := mul_pow C Q k
    _ ≤ C^k*(D*g 2 2^m) := mul_le_mul_of_nonneg_left cap (pow_nonneg cp k)
    _ = _ := by ring

#print axioms Data.unique_left
#print axioms Data.unique_right
#print axioms Data.complementary_unit
#print axioms Data.shared_minor
#print axioms Data.shared_zero
#print axioms Data.scale_cube_dvd
#print axioms Data.row_compare
#print axioms Data.col_compare
#print axioms Data.height_with_scale_bound
#print axioms Data.height_with_charge
#print axioms charge_le
#print axioms grid_with_scale_bound
#print axioms grid_with_charge
#print axioms grid_height
#print axioms quarter_budget_cutoff
#print axioms power_budget_cutoff
#print axioms cofactor_budget_cutoff
end OMA.SemiMagicCubes.WholeSquareXiaoHeight
