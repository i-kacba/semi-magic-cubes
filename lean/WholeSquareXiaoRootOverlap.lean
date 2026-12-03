import WholeSquareXiaoHesseCharge
import RationalGapDenominator

/-! Root congruences and a smaller integral charge at crossed scale overlaps. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap

open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight
open RationalGapDenominator (Q root_congr root_congr_three Q_not_dvd Q_three)
open WholeSquareXiaoHesseDenominator.Data (excess_depth excess_pos excess_eq)
open scoped BigOperators

local notation "denominatorExcess" => WholeSquareXiaoHesseDenominator.Data.excess

private theorem cancel_unit {p n : ℕ} (hp : p.Prime) {a b : ℤ}
    (unit : ¬ (p:ℤ) ∣ a) (h : (p:ℤ)^n ∣ a*b) : (p:ℤ)^n ∣ b :=
  (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr unit).pow_left).dvd_of_dvd_mul_left h

private theorem cube_sub (x y : ℤ) : x^3-y^3=(x-y)*Q x y := by unfold Q; ring

/-- No loss of depth, including at the prime 2. -/
theorem inert_cube_depth {p n : ℕ} (hp : p.Prime) (hi : p%3=2) {x y : ℤ}
    (xu : ¬ (p:ℤ)∣x) (yu : ¬ (p:ℤ)∣y) :
    (p:ℤ)^n∣x^3-y^3 ↔ (p:ℤ)^n∣x-y := by
  cases n with
  | zero => simp
  | succ n =>
    constructor
    · intro h
      have base : (p:ℤ)∣x^3-y^3 := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
      have h3 : p≠3 := by rintro rfl; norm_num at hi
      have unit := Q_not_dvd hp h3 xu (root_congr hp hi yu base)
      rw [cube_sub,mul_comm] at h
      exact cancel_unit hp unit h
    · rw [cube_sub]
      exact fun h => dvd_mul_of_dvd_left h _

/-- At 3 the lifting cost is one power as soon as the roots agree modulo 3. -/
theorem three_cube_depth {n : ℕ} (hn : 0 < n) {x y : ℤ} (xu : ¬ (3:ℤ)∣x) :
    (3:ℤ)^(n+1)∣x^3-y^3 ↔ (3:ℤ)^n∣x-y := by
  have cost (h : (3:ℤ)∣x-y) :
      (3:ℤ)^(n+1)∣x^3-y^3 ↔ (3:ℤ)^n∣x-y := by
    obtain ⟨k,hk,ku⟩ := Q_three xu h
    rw [cube_sub,hk,pow_succ,show (x-y)*(3*k)=((x-y)*k)*3 by ring]
    rw [mul_dvd_mul_iff_right (by norm_num : (3:ℤ)≠0)]
    exact ⟨fun div => cancel_unit Nat.prime_three ku (mul_comm (x-y) k ▸ div),
      fun div => dvd_mul_of_dvd_left div _⟩
  have next : (3:ℤ)∣(3:ℤ)^n := dvd_pow_self _ hn.ne'
  exact ⟨fun h => (cost (root_congr_three
    ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans h))).mp h,
    fun h => (cost (next.trans h)).mpr h⟩

/-- The nontrivial phase pays through the quadratic norm. -/
theorem split_cube_depth {p n : ℕ} (hp : p.Prime) (h3 : p≠3) {x y : ℤ}
    (xu : ¬ (p:ℤ)∣x) :
    (p:ℤ)^n∣x^3-y^3 ↔
      if (p:ℤ)∣x-y then (p:ℤ)^n∣x-y else (p:ℤ)^n∣Q x y := by
  classical
  by_cases h : (p:ℤ)∣x-y
  · rw [if_pos h,cube_sub]
    exact ⟨fun hd => cancel_unit hp (Q_not_dvd hp h3 xu h) (mul_comm (x-y) (Q x y) ▸ hd),
      fun hd => dvd_mul_of_dvd_left hd _⟩
  · rw [if_neg h,cube_sub]
    exact ⟨cancel_unit hp h, fun hd => dvd_mul_of_dvd_right hd _⟩

/-- A phase on each edge is the negative ratio of the two units. -/
theorem edge_phase {R : Type*} [CommRing R] (a b : Rˣ)
    (h : (a:R)^3+(b:R)^3=0) : (-(b/a))^3=1 := by
  apply mul_right_cancel (b:=a^3)
  have negone : (-1:Rˣ)^3=-1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    ring
  rw [neg_pow,negone,div_pow,mul_assoc,div_mul_cancel,one_mul]
  apply Units.ext
  simp only [Units.val_mul,Units.val_neg,Units.val_one,Units.val_pow_eq_pow_val]
  linear_combination -h

/-- Both edge quotients give the same diagonal phase in a common quotient. -/
theorem diagonal_phase {R : Type*} [CommRing R] (a b c d : Rˣ) :
    (-(d/c))/(-(b/a))=(d*a)/(b*c) ∧ (-(d/b))/(-(c/a))=(d*a)/(b*c) := by
  constructor <;> simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

private theorem sums_to_relations {p m n : ℕ} {a b c d : ℤ}
    (ac : (p:ℤ)^m∣a+c) (bd : (p:ℤ)^m∣b+d)
    (ab : (p:ℤ)^n∣a+b) (cd : (p:ℤ)^n∣c+d) :
    (p:ℤ)^(min m n)∣a-d ∧ (p:ℤ)^(min m n)∣b-c ∧
    (p:ℤ)^(max m n)∣a+b+c+d ∧ (p:ℤ)^(max m n)∣a*d-b*c := by
  have left : (p:ℤ)^(min m n)∣(p:ℤ)^m := pow_dvd_pow _ (min_le_left _ _)
  have right : (p:ℤ)^(min m n)∣(p:ℤ)^n := pow_dvd_pow _ (min_le_right _ _)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show a-d=(a+c)-(c+d) by ring]
    exact dvd_sub (left.trans ac) (right.trans cd)
  · rw [show b-c=(a+b)-(a+c) by ring]
    exact dvd_sub (right.trans ab) (left.trans ac)
  · rcases le_total m n with h|h
    · rw [max_eq_right h,show a+b+c+d=(a+b)+(c+d) by ring]
      exact dvd_add ab cd
    · rw [max_eq_left h,show a+b+c+d=(a+c)+(b+d) by ring]
      exact dvd_add ac bd
  · rcases le_total m n with h|h
    · rw [max_eq_right h,show a*d-b*c=a*(c+d)-c*(a+b) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right cd _) (dvd_mul_of_dvd_right ab _)
    · rw [max_eq_left h,show a*d-b*c=a*(b+d)-b*(a+c) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right bd _) (dvd_mul_of_dvd_right ac _)

private theorem cube_sum_depth {p n : ℕ} (hp : p.Prime) (hi : p%3=2) {x y : ℤ}
    (xu : ¬ (p:ℤ)∣x) (yu : ¬ (p:ℤ)∣y) (h : (p:ℤ)^n∣x^3+y^3) :
    (p:ℤ)^n∣x+y := by
  have hy : ¬ (p:ℤ)∣-y := by simpa using yu
  rw [show x+y=x-(-y) by ring]
  apply (inert_cube_depth hp hi xu hy).mp
  convert h using 1
  ring

private theorem three_sum_depth {n : ℕ} (hn : 0 < n) {x y : ℤ}
    (xu : ¬ (3:ℤ)∣x) (h : (3:ℤ)^(n+1)∣x^3+y^3) : (3:ℤ)^n∣x+y := by
  rw [show x+y=x-(-y) by ring]
  apply (three_cube_depth (y := -y) hn xu).mp
  convert h using 1
  ring

/-- The four edge congruences and the two levels of diagonal relations. -/
theorem inert_block {p m n : ℕ} (hp : p.Prime) (hi : p%3=2) {a b c d : ℤ}
    (ua : ¬ (p:ℤ)∣a) (ub : ¬ (p:ℤ)∣b) (uc : ¬ (p:ℤ)∣c) (ud : ¬ (p:ℤ)∣d)
    (ac : (p:ℤ)^m∣a^3+c^3) (bd : (p:ℤ)^m∣b^3+d^3)
    (ab : (p:ℤ)^n∣a^3+b^3) (cd : (p:ℤ)^n∣c^3+d^3) :
    (p:ℤ)^m∣a+c ∧ (p:ℤ)^m∣b+d ∧ (p:ℤ)^n∣a+b ∧ (p:ℤ)^n∣c+d ∧
    (p:ℤ)^(min m n)∣a-d ∧ (p:ℤ)^(min m n)∣b-c ∧
    (p:ℤ)^(max m n)∣a+b+c+d ∧ (p:ℤ)^(max m n)∣a*d-b*c := by
  have hac := cube_sum_depth hp hi ua uc ac
  have hbd := cube_sum_depth hp hi ub ud bd
  have hab := cube_sum_depth hp hi ua ub ab
  have hcd := cube_sum_depth hp hi uc ud cd
  exact ⟨hac,hbd,hab,hcd,sums_to_relations hac hbd hab hcd⟩

theorem three_block {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a b c d : ℤ}
    (ua : ¬ (3:ℤ)∣a) (ub : ¬ (3:ℤ)∣b) (uc : ¬ (3:ℤ)∣c)
    (ac : (3:ℤ)^(m+1)∣a^3+c^3) (bd : (3:ℤ)^(m+1)∣b^3+d^3)
    (ab : (3:ℤ)^(n+1)∣a^3+b^3) (cd : (3:ℤ)^(n+1)∣c^3+d^3) :
    (3:ℤ)^m∣a+c ∧ (3:ℤ)^m∣b+d ∧ (3:ℤ)^n∣a+b ∧ (3:ℤ)^n∣c+d ∧
    (3:ℤ)^(min m n)∣a-d ∧ (3:ℤ)^(min m n)∣b-c ∧
    (3:ℤ)^(max m n)∣a+b+c+d ∧ (3:ℤ)^(max m n)∣a*d-b*c := by
  have hac := three_sum_depth hm ua ac
  have hbd := three_sum_depth hm ub bd
  have hab := three_sum_depth hn ua ab
  have hcd := three_sum_depth hn uc cd
  exact ⟨hac,hbd,hab,hcd,sums_to_relations hac hbd hab hcd⟩

def rootMinor (r : Grid ℤ) (i j : I) :=
  r (i+1) (j+1)*r (i+2) (j+2)-r (i+1) (j+2)*r (i+2) (j+1)

def rootCard (r : Grid ℤ) (i j : I) : ℕ :=
  if rootMinor r i j=0 then 1 else (rootMinor r i j).natAbs

def rootCharge (r : Grid ℤ) : ℕ := ∏ i, ∏ j, rootCard r i j

private theorem rootCard_pos (r : Grid ℤ) (i j : I) : 0 < rootCard r i j := by
  by_cases z : rootMinor r i j=0 <;> simp [rootCard,z,Int.natAbs_pos]

private theorem rootCharge_pos (r : Grid ℤ) : 0 < rootCharge r :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => rootCard_pos r i j

theorem rootCharge_le {r : Grid ℤ} (rp : ∀ i j, 0 < r i j) :
    (rootCharge r:ℤ)≤(total r)^4 := by
  have within (i j : I) : (rootCard r i j:ℤ) ≤ block r i j := by
    let x := r (i+1) (j+1)*r (i+2) (j+2)
    let y := r (i+1) (j+2)*r (i+2) (j+1)
    have xp : 0 < x := mul_pos (rp _ _) (rp _ _)
    have yp : 0 < y := mul_pos (rp _ _) (rp _ _)
    have eq : block r i j=x*y := by unfold block x y; ring
    rw [eq,rootCard]
    change (↑(if x-y=0 then 1 else (x-y).natAbs):ℤ) ≤ x*y
    have xle : x ≤ x*y := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) xp.le
    have yle : y ≤ x*y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) yp.le
    split_ifs with h
    · simp only [Nat.cast_one]; omega
    · rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨by omega,by omega⟩
  simp only [rootCharge,Nat.cast_prod]
  calc
    _ ≤ ∏ i, ∏ j, block r i j :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => within i j
    _ = _ := by
      simp only [total,Fin.prod_univ_three]
      simp only [block,show (0:I)+1=1 by decide,show (0:I)+2=2 by decide,
        show (1:I)+1=2 by decide,show (1:I)+2=0 by decide,
        show (2:I)+1=0 by decide,show (2:I)+2=1 by decide]
      ring

namespace Data

variable (X : WholeSquareXiaoHeight.Data)

private theorem cycle_sum (f : I → ℤ) (i : I) :
    f i+f (i+1)+f (i+2)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1+f 2+f 0=f 0+f 1+f 2; ring
  · change f 2+f 0+f 1=f 0+f 1+f 2; ring

private theorem comp_ne (i : I) : i+1≠i ∧ i+2≠i := by fin_cases i <;> decide

private theorem cube_scale {p n w : ℕ} (d : p^n∣w) : (p:ℤ)^(3*n)∣(w:ℤ)^3 := by
  rw [mul_comm,pow_mul]
  exact pow_dvd_pow_of_dvd (by exact_mod_cast d) 3

private theorem left_cube {p m : ℕ} {i : I} (du : p^m∣X.u i) (j : I) :
    (p:ℤ)^(3*m)∣(X.root i j)^3 := by
  rw [X.factor,mul_pow,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (cube_scale du) _) _

private theorem right_cube {p n : ℕ} {j : I} (dv : p^n∣X.v j) (i : I) :
    (p:ℤ)^(3*n)∣(X.root i j)^3 := by
  rw [X.factor,mul_pow,mul_pow]
  exact dvd_mul_of_dvd_right (cube_scale dv) _

/-- The four cubic congruences to which the root relations apply. -/
theorem opposite_pairs {p m n : ℕ} {i j : I} (du : p^m∣X.u i) (dv : p^n∣X.v j) :
    (∀ l, (p:ℤ)^(3*m)∣(X.root (i+1) l)^3+(X.root (i+2) l)^3) ∧
    (∀ k, (p:ℤ)^(3*n)∣(X.root k (j+1))^3+(X.root k (j+2))^3) := by
  have uS : (p:ℤ)^(3*m)∣(X.S:ℤ) :=
    (cube_scale du).trans (by exact_mod_cast X.scale_dvd_left i)
  have vS : (p:ℤ)^(3*n)∣(X.S:ℤ) :=
    (cube_scale dv).trans (by exact_mod_cast X.scale_dvd_right j)
  constructor
  · intro l
    have e := (cycle_sum (fun k => (X.root k l)^3) i).trans (X.cols l)
    rw [show (X.root (i+1) l)^3+(X.root (i+2) l)^3=(X.S:ℤ)-(X.root i l)^3 by omega]
    exact dvd_sub uS (left_cube X du l)
  · intro k
    have e := (cycle_sum (fun l => (X.root k l)^3) j).trans (X.rows k)
    rw [show (X.root k (j+1))^3+(X.root k (j+2))^3=(X.S:ℤ)-(X.root k j)^3 by omega]
    exact dvd_sub vS (right_cube X dv k)

private theorem anti_units {p : ℕ} (hp : p.Prime) {i j : I}
    (ui : p∣X.u i) (vj : p∣X.v j) :
    ∀ k l, k≠i → l≠j → ¬ (p:ℤ)∣X.r k l := by
  intro k l ki lj div
  apply X.complementary_unit hp ui vj ki lj
  rw [X.factor]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _

/-- Up to the combined scale depth, the complementary cubed minor has
exactly the same divisibility as the common sum. -/
theorem cube_minor_truncated {p m n k : ℕ} (hp : p.Prime) {i j : I}
    (ui : p∣X.u i) (vj : p∣X.v j) (du : p^m∣X.u i) (dv : p^n∣X.v j)
    (hk : k ≤ 3*(m+n)) :
    (p:ℤ)^k∣minor X.r i j ↔ p^k∣X.S := by
  let a := (X.root (i+1) (j+1))^3
  let b := (X.root (i+1) (j+2))^3
  let c := (X.root (i+2) (j+1))^3
  let d := (X.root (i+2) (j+2))^3
  let w := (X.root i j)^3
  let F : ℤ := (X.u (i+1):ℤ)*X.u (i+2)*X.v (j+1)*X.v (j+2)
  have t := (cycle_sum (fun k => (X.root k j)^3) i).trans (X.cols j)
  have r₁ := (cycle_sum (fun l => (X.root (i+1) l)^3) j).trans (X.rows (i+1))
  have r₂ := (cycle_sum (fun l => (X.root (i+2) l)^3) j).trans (X.rows (i+2))
  have eq : a+b+c+d=(X.S:ℤ)+w := by
    dsimp [a,b,c,d,w]
    linear_combination r₁+r₂-t
  have fact : F^3*minor X.r i j=a*d-b*c := by
    dsimp [a,b,c,d,F,minor]
    rw [X.factor (i+1) (j+1),X.factor (i+1) (j+2),
      X.factor (i+2) (j+1),X.factor (i+2) (j+2)]
    ring
  have id : F^3*minor X.r i j-a*(X.S:ℤ)=a*w-(a+b)*(a+c) := by
    rw [fact]
    linear_combination a*eq
  obtain ⟨cols,rows⟩ := opposite_pairs X du dv
  have wdiv : (p:ℤ)^(3*(m+n))∣w := by
    unfold w
    rw [X.factor,mul_pow,mul_pow,Nat.mul_add,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (cube_scale du) _) (cube_scale dv)
  have sdiv : (p:ℤ)^(3*(m+n))∣(a+b)*(a+c) := by
    rw [add_comm m n,Nat.mul_add,pow_add]
    exact mul_dvd_mul (rows (i+1)) (cols (j+1))
  have congr : (p:ℤ)^k∣F^3*minor X.r i j-a*(X.S:ℤ) := by
    rw [id]
    exact (pow_dvd_pow _ hk).trans (dvd_sub (dvd_mul_of_dvd_right wdiv _) sdiv)
  let prime := Nat.prime_iff_prime_int.mp hp
  have au : ¬ (p:ℤ)∣a := fun h =>
    X.complementary_unit hp ui vj (comp_ne i).1 (comp_ne j).1 (prime.dvd_of_dvd_pow h)
  have uunit {s : I} (hs : s≠i) : ¬ (p:ℤ)∣(X.u s:ℤ) := fun h =>
    hs (X.unique_left hp (by exact_mod_cast h) ui)
  have vunit {s : I} (hs : s≠j) : ¬ (p:ℤ)∣(X.v s:ℤ) := fun h =>
    hs (X.unique_right hp (by exact_mod_cast h) vj)
  have fu : ¬ (p:ℤ)∣F^3 := by
    intro h
    rcases prime.dvd_or_dvd (prime.dvd_of_dvd_pow h) with h|h
    · rcases prime.dvd_or_dvd h with h|h
      · exact (prime.dvd_or_dvd h).elim (uunit (comp_ne i).1) (uunit (comp_ne i).2)
      · exact vunit (comp_ne j).1 h
    · exact vunit (comp_ne j).2 h
  rw [←Int.natCast_dvd_natCast (m:=p^k)]
  push_cast
  constructor
  · intro h
    apply cancel_unit hp au
    have d := dvd_sub (dvd_mul_of_dvd_right h (F^3)) congr
    rwa [show F^3*minor X.r i j-(F^3*minor X.r i j-a*(X.S:ℤ))=a*(X.S:ℤ) by ring] at d
  · intro h
    apply cancel_unit hp fu
    simpa only [sub_add_cancel] using dvd_add congr (dvd_mul_of_dvd_right h a)

private theorem prod_order (f : I → ℕ) (fp : ∀ i, 0 < f i) {p : ℕ} (i : I)
    (unique : ∀ j, p∣f j → j=i) :
    (∏ j, f j).factorization p=(f i).factorization p := by
  rw [Nat.factorization_prod_apply (fun j _ => (fp j).ne')]
  exact Finset.sum_eq_single i (fun j _ ne =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => ne (unique j h))) (by simp)

/-- An uncancelled prime is charged at its unique crossing. Its cube minor
has the exact depth of the common sum, even above both individual levels. -/
theorem prime_excess_witness {p : ℕ} (hp : p.Prime)
    (hq : 0 < (denominatorExcess X).factorization p) :
    ∃ i j : I,
      let s := X.S.factorization p
      let x := X.r (i+1) (j+1)*X.r (i+2) (j+2)
      let y := X.r (i+1) (j+2)*X.r (i+2) (j+1)
      p∣X.u i ∧ p∣X.v j ∧ (denominatorExcess X).factorization p ≤ s ∧
        3 ≤ s ∧ ¬ (p:ℤ)∣x ∧ ¬ (p:ℤ)∣y ∧
        (p:ℤ)^s∣x^3-y^3 ∧ ¬ (p:ℤ)^(s+1)∣x^3-y^3 := by
  obtain ⟨i,j,qi,qj,qs⟩ := excess_depth X hp
  let m := (X.u i).factorization p
  let n := (X.v j).factorization p
  let s := X.S.factorization p
  have du : p^m∣X.u i := (hp.pow_dvd_iff_le_factorization (X.up i).ne').mpr le_rfl
  have dv : p^n∣X.v j := (hp.pow_dvd_iff_le_factorization (X.vp j).ne').mpr le_rfl
  have mu : 3*m ≤ s := (hp.pow_dvd_iff_le_factorization X.sp.ne').mp
    (by rw [mul_comm,pow_mul]; exact (pow_dvd_pow_of_dvd du 3).trans (X.scale_dvd_left i))
  change (denominatorExcess X).factorization p ≤ 3*m at qi
  change (denominatorExcess X).factorization p ≤ 3*n at qj
  have ui : p∣X.u i := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (X.up i).ne').mpr
      (show 1 ≤ m by omega)
  have vj : p∣X.v j := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization (X.vp j).ne').mpr
      (show 1 ≤ n by omega)
  have hi := prod_order X.u X.up i (fun j d => X.unique_left hp d ui)
  have hj := prod_order X.v X.vp j (fun i d => X.unique_right hp d vj)
  have up : 0 < ∏ a, X.u a := Finset.prod_pos fun a _ => X.up a
  have vp : 0 < ∏ a, X.v a := Finset.prod_pos fun a _ => X.vp a
  have pp : X.P^3≠0 := pow_ne_zero _ (mul_pos up vp).ne'
  have e : (denominatorExcess X).factorization p=3*(m+n)-s := by
    rw [excess_eq, Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd pp X.sp.ne']
    simp only [WholeSquareXiaoHeight.Data.P,Nat.factorization_pow,Nat.factorization_mul up.ne' vp.ne',
      Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,hi,hj]
    change 3*(m+n)-min (3*(m+n)) s=3*(m+n)-s
    omega
  have units := anti_units X hp ui vj
  let prime := Nat.prime_iff_prime_int.mp hp
  refine ⟨i,j,ui,vj,qs,show 3 ≤ s by omega,?_,?_,?_,?_⟩
  · exact fun h => (prime.dvd_or_dvd h).elim
      (units _ _ (comp_ne i).1 (comp_ne j).1) (units _ _ (comp_ne i).2 (comp_ne j).2)
  · exact fun h => (prime.dvd_or_dvd h).elim
      (units _ _ (comp_ne i).1 (comp_ne j).2) (units _ _ (comp_ne i).2 (comp_ne j).1)
  · exact (cube_minor_truncated X hp ui vj du dv (by omega : s ≤ 3*(m+n))).mpr
      ((hp.pow_dvd_iff_le_factorization X.sp.ne').mpr le_rfl)
  · intro h
    have d := (cube_minor_truncated X hp ui vj du dv (by omega : s+1 ≤ 3*(m+n))).mp h
    have bad : s+1 ≤ s := (hp.pow_dvd_iff_le_factorization X.sp.ne').mp d
    omega

private theorem to_rootCharge {p k : ℕ} {i j : I} (nz : rootMinor X.r i j≠0)
    (h : (p:ℤ)^k∣rootMinor X.r i j) : p^k∣rootCharge X.r := by
  have localDvd : p^k∣rootCard X.r i j := by
    simpa only [rootCard,if_neg nz,Int.natAbs_pow,Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr h
  exact localDvd.trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

private theorem minor_ne_of_cube {r : Grid ℤ} {i j : I} {p k : ℕ}
    (h : ¬ (p:ℤ)^k∣minor r i j) : rootMinor r i j≠0 := by
  intro z
  apply h
  unfold minor
  rw [sub_eq_zero.mp z,sub_self]
  exact dvd_zero _

theorem inert_prime_charge {p : ℕ} (hp : p.Prime) (hi : p%3=2) :
    p^((denominatorExcess X).factorization p)∣rootCharge X.r := by
  by_cases q0 : (denominatorExcess X).factorization p=0
  · simp [q0]
  obtain ⟨i,j,_,_,le,_,xu,yu,hd,hn⟩ := prime_excess_witness X hp (Nat.pos_of_ne_zero q0)
  have d := (inert_cube_depth hp hi xu yu).mp hd
  have nz := minor_ne_of_cube (r:=X.r) (i:=i) (j:=j) hn
  exact to_rootCharge X nz ((pow_dvd_pow _ le).trans d)

theorem three_prime_charge :
    3^((denominatorExcess X).factorization 3)∣3*rootCharge X.r := by
  by_cases q0 : (denominatorExcess X).factorization 3=0
  · simp [q0]
  obtain ⟨i,j,_,_,le,deep,xu,_,hd,hn⟩ := prime_excess_witness X Nat.prime_three (Nat.pos_of_ne_zero q0)
  let s := X.S.factorization 3
  change 3 ≤ s at deep
  have hd' : (3:ℤ)^((s-1)+1) ∣
      (X.r (i+1) (j+1)*X.r (i+2) (j+2))^3-(X.r (i+1) (j+2)*X.r (i+2) (j+1))^3 := by
    rwa [show s-1+1=s by omega]
  have nz := minor_ne_of_cube (r:=X.r) (i:=i) (j:=j) hn
  have h := to_rootCharge X nz
    ((three_cube_depth (by omega : 0 < s-1) xu).mp hd')
  have d : 3^s ∣ 3*rootCharge X.r := by
    rw [show s=(s-1)+1 by omega, pow_succ, mul_comm 3]
    exact mul_dvd_mul_right h 3
  exact (pow_dvd_pow _ le).trans d

/-- All inert prime powers can be extracted at once from a single integer. -/
theorem inert_part_dvd {D : ℕ} (Dp : 0 < D) (Dq : D∣denominatorExcess X)
    (support : ∀ p : ℕ, p.Prime → p∣D → p%3=2) :
    D∣rootCharge X.r := by
  apply (Nat.factorization_le_iff_dvd Dp.ne' (rootCharge_pos _).ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases pd : p∣D
    · have h := (Nat.factorization_le_iff_dvd Dp.ne' (excess_pos X).ne').mpr Dq p
      exact h.trans ((hp.pow_dvd_iff_le_factorization (rootCharge_pos _).ne').mp
        (inert_prime_charge X hp (support p hp pd)))
    · rw [Nat.factorization_eq_zero_of_not_dvd pd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- If 3 is included in the extracted part, it costs at most one factor of 3
in the integral witness. -/
theorem inert_and_three_part_dvd {D : ℕ} (Dp : 0 < D) (Dq : D∣denominatorExcess X)
    (support : ∀ p : ℕ, p.Prime → p∣D → p%3=2 ∨ p=3) :
    D∣3*rootCharge X.r := by
  have pos : 0 < 3*rootCharge X.r := mul_pos (by decide) (rootCharge_pos _)
  apply (Nat.factorization_le_iff_dvd Dp.ne' pos.ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases pd : p∣D
    · have h := (Nat.factorization_le_iff_dvd Dp.ne' (excess_pos X).ne').mpr Dq p
      apply h.trans ((hp.pow_dvd_iff_le_factorization pos.ne').mp ?_)
      rcases support p hp pd with hi|rfl
      · exact (inert_prime_charge X hp hi).trans (dvd_mul_left _ _)
      · exact three_prime_charge X
    · rw [Nat.factorization_eq_zero_of_not_dvd pd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem height_after_replacement {D E : ℕ} {Z c : ℤ}
    (eq : denominatorExcess X=D*E) (h : (D:ℤ) ≤ c*(total X.r)^4)
    (height : Z^6 ≤ 3*(denominatorExcess X:ℤ)*(total X.r)^9) :
    Z^6 ≤ 3*c*(E:ℤ)*(total X.r)^13 := by
  rw [eq,Nat.cast_mul] at height
  have b : 0 < total X.r := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => X.rpos i j
  calc
    _ ≤ 3*((D:ℤ)*(E:ℤ))*(total X.r)^9 := height
    _ ≤ 3*((c*(total X.r)^4)*(E:ℤ))*(total X.r)^9 := by gcongr
    _ = _ := by ring

end Data

open WholeSquareXiaoHesseCharge (Full hesseExcess height_with_hesse_excess)

theorem grid_height_after_inert_extraction {g : Grid ℤ} (hg : Full g) {D E : ℕ}
    (Dp : 0 < D) (eq : hesseExcess hg=D*E)
    (support : ∀ p : ℕ, p.Prime → p∣D → p%3=2) :
    (g 2 2)^6 ≤ 3*(E:ℤ)*(budget g:ℤ)^13 := by
  let X := gridData hg
  have eq' : denominatorExcess X=D*E := eq
  have d := Data.inert_part_dvd X Dp (eq' ▸ dvd_mul_right D E) support
  have h : (D:ℤ) ≤ 1*(total X.r)^4 := by
    rw [one_mul]
    exact (by exact_mod_cast Nat.le_of_dvd (rootCharge_pos _) d :
      (D:ℤ)≤(rootCharge X.r:ℤ)).trans (rootCharge_le X.rpos)
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have height : (g 2 2)^6 ≤ 3*(denominatorExcess X:ℤ)*(total X.r)^9 := by
    rw [B]
    exact height_with_hesse_excess hg
  have bound := Data.height_after_replacement X eq' h height
  simpa only [B,mul_one] using bound

theorem grid_height_after_inert_and_three_extraction {g : Grid ℤ} (hg : Full g) {D E : ℕ}
    (Dp : 0 < D) (eq : hesseExcess hg=D*E)
    (support : ∀ p : ℕ, p.Prime → p∣D → p%3=2 ∨ p=3) :
    (g 2 2)^6 ≤ 9*(E:ℤ)*(budget g:ℤ)^13 := by
  let X := gridData hg
  have eq' : denominatorExcess X=D*E := eq
  have d := Data.inert_and_three_part_dvd X Dp (eq' ▸ dvd_mul_right D E) support
  have h : (D:ℤ) ≤ 3*(total X.r)^4 := by
    calc
      _ ≤ 3*(rootCharge X.r:ℤ) := by
        exact_mod_cast Nat.le_of_dvd (mul_pos (by decide : 0 < 3) (rootCharge_pos _)) d
      _ ≤ _ := mul_le_mul_of_nonneg_left (rootCharge_le X.rpos) (by decide)
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have height : (g 2 2)^6 ≤ 3*(denominatorExcess X:ℤ)*(total X.r)^9 := by
    rw [B]
    exact height_with_hesse_excess hg
  have bound := Data.height_after_replacement X eq' h height
  simpa only [B,show (3:ℤ)*3=9 by decide] using bound

theorem inert_height_cutoff {g : Grid ℤ} (hg : Full g) {C : ℤ}
    (support : ∀ p : ℕ, p.Prime → p∣hesseExcess hg → p%3=2)
    (reverse : (budget g:ℤ)^3 ≤ C*g 2 2) :
    (g 2 2)^5 ≤ 27*C^13 := by
  have h := grid_height_after_inert_extraction hg (excess_pos (gridData hg))
    (Eq.symm (mul_one (hesseExcess hg))) support
  simp only [Nat.cast_one,mul_one] at h
  have zp : 0 < g 2 2 := hg.1.2.1 2 2
  apply le_of_mul_le_mul_right _ (pow_pos zp 13)
  calc
    (g 2 2)^5*(g 2 2)^13 = ((g 2 2)^6)^3 := by ring
    _ ≤ (3*(budget g:ℤ)^13)^3 := pow_le_pow_left₀ (by positivity) h 3
    _ = 27*((budget g:ℤ)^3)^13 := by ring
    _ ≤ 27*(C*g 2 2)^13 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) reverse 13) (by decide)
    _ = (27*C^13)*(g 2 2)^13 := by ring

end OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap

#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.inert_cube_depth
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.three_cube_depth
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.split_cube_depth
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.edge_phase
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.diagonal_phase
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.inert_block
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.three_block
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.rootCharge_le
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.opposite_pairs
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.cube_minor_truncated
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.prime_excess_witness
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.inert_prime_charge
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.three_prime_charge
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.inert_part_dvd
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.Data.inert_and_three_part_dvd
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.grid_height_after_inert_extraction
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.grid_height_after_inert_and_three_extraction
#print axioms OMA.SemiMagicCubes.WholeSquareXiaoRootOverlap.inert_height_cutoff
