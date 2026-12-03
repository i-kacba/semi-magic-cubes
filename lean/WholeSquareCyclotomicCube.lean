import WholeSquareCyclotomicRectangleProduct
import WholeSquareMordellMinusOne

/-! The cube class of the cyclotomic value at every oriented rectangle pair. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicCube

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclotomicRectangleProduct (base phi integerValue integer_class)
open WholeSquareAnyRectangleProduct (Chart value rectangle_regular level_ne_one)
open WholeSquareCornerComplementProduct (level)

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)

theorem phi_cube_iff (k : ℕ) (q : ℚ) :
    (∃ w : ℚ, phi k q=w^3) ↔ q=0 ∨ q=1 ∨ q= -1 := by
  have hn : (3:ℕ)^k≠0 := by positivity
  constructor
  · rintro ⟨w,e⟩
    by_cases q0 : q=0
    · exact Or.inl q0
    let t := q^(3^k)
    have tn : t≠0 := pow_ne_zero _ q0
    change (t^2)^6-(t^2)^3+1=w^3 at e
    have e' : ((t^6-1)/t^3)^2=(w/t^2)^3-1 := by
      field_simp [tn]
      linear_combination e
    have yp := (WholeSquareMordellMinusOne.affine e').2
    have t6 : t^6=1 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp yp).resolve_right (pow_ne_zero _ tn))
    have t2 : t^2=(1:ℚ) := cube_mono.injective (by rw [←pow_mul]; simpa only [one_pow] using t6)
    have q2 : q^2=(1:ℚ) := (Odd.strictMono_pow (R:=ℚ)
      ((by decide : Odd (3:ℕ)).pow : Odd (3^k))).injective (by
        rw [pow_right_comm q 2 (3^k),one_pow]
        exact t2)
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using q2 : q^2=(1:ℚ)^2))
  · rintro (rfl|rfl|rfl)
    · exact ⟨1,by simp [phi,base,zero_pow hn]⟩
    · exact ⟨1,by simp [phi,base]⟩
    · exact ⟨1,by simp [phi,base,pow_right_comm (-1:ℚ) (3^k) 2]⟩

/-- The reduced homogeneous value has the same cube class as the rational value. -/
theorem integer_cube_iff (k : ℕ) (q : ℚ) :
    (∃ w : ℤ, integerValue k q=w^3) ↔ q=0 ∨ q=1 ∨ q= -1 := by
  constructor
  · rintro ⟨w,e⟩
    apply (phi_cube_iff k q).mp
    have h := (integer_class k q 1).mp
      ⟨(w:ℚ),by simp only [one_mul]; exact_mod_cast e⟩
    simpa only [one_mul] using h
  · intro h
    obtain ⟨w,e⟩ := (integer_class k q 1).mpr
      (by simpa only [one_mul] using (phi_cube_iff k q).mpr h)
    rw [one_mul] at e
    have den : w.den^3=1 := by rw [←Rat.den_pow,←e,Rat.den_intCast]
    have wd : w.den=1 := (Nat.pow_left_inj (by decide : 3≠0)).mp (den.trans (one_pow 3).symm)
    have wn : (w.num:ℚ)=w := by simpa [wd] using w.num_div_den
    exact ⟨w.num,by exact_mod_cast (e.trans (congrArg (fun z : ℚ => z^3) wn.symm))⟩

/-- The mixed-orientation exceptional value would give a Fermat triple
from the reduced denominator of the second ratio. -/
theorem level_ne_neg_one {u v : ℚ} (un : u≠0) : level u v≠ -1 := by
  intro e
  let A := u.num
  let B : ℤ := u.den
  let N := A^3-B^3
  let M := A^3-2*B^3
  have Bn : B≠0 := by dsimp [B]; exact_mod_cast u.den_ne_zero
  have Bq : (B:ℚ)≠0 := by exact_mod_cast Bn
  have U : (A:ℚ)=u*B := (div_eq_iff Bq).mp u.num_div_den
  have Nn : N≠0 := by
    intro z
    have zq : (N:ℚ)=0 := by exact_mod_cast z
    dsimp [N] at zq
    push_cast at zq
    rw [U] at zq
    have eq : u^3=1 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 Bq)
      linear_combination zq
    have u1 : u=1 := cube_mono.injective (by simpa only [one_pow] using eq)
    simp [level,u1] at e
  have Nq : (N:ℚ)≠0 := by exact_mod_cast Nn
  have v3 : v^3=(M:ℚ)/N := by
    apply (eq_div_iff Nq).mpr
    dsimp [M,N]; push_cast
    rw [U]
    unfold level at e
    linear_combination (B:ℚ)^3*e
  have cp0 : IsCoprime A B :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using u.reduced)
  have cp : IsCoprime M N := by
    obtain ⟨i,j,h⟩ := (cp0.pow : IsCoprime (A^3) (B^3))
    refine ⟨-i-j,2*i+j,?_⟩
    dsimp [M,N]
    linear_combination h
  have den : v.den^3=N.natAbs := by
    rw [←Rat.den_pow,v3,←Rat.divInt_eq_div,Rat.den_divInt,if_neg Nn,
      Int.gcd_comm,Int.isCoprime_iff_gcd_eq_one.mp cp,Nat.div_one]
  have Cn : (v.den:ℤ)≠0 := by exact_mod_cast v.den_ne_zero
  have An : A≠0 := Rat.num_ne_zero.mpr un
  have denCast : (v.den:ℤ)^3=(N.natAbs:ℤ) := by exact_mod_cast den
  rcases le_or_gt 0 N with Hp|Hm
  · have eq : (v.den:ℤ)^3=N := by
      exact denCast.trans (Int.natAbs_of_nonneg Hp)
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) B (v.den:ℤ) A Bn Cn An (by dsimp [N] at eq; linear_combination eq)
  · have eq : (v.den:ℤ)^3= -N := by
      exact denCast.trans (by simpa using Int.natAbs_of_nonneg (neg_nonneg.mpr Hm.le))
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) A (v.den:ℤ) B An Cn Bn (by dsimp [N] at eq; linear_combination eq)

theorem level_non_cube (k : ℕ) {u v : ℚ} (un : u≠0) (vn : v≠0) (uo : u≠1) (vo : v≠1) :
    ¬∃ w : ℚ, phi k (level u v)=w^3 := by
  intro h
  rcases (phi_cube_iff k _).mp h with q0|q1|qm
  · have nz (r : ℚ) (ro : r≠1) : 1-r^3≠0 := by
      intro e
      apply ro
      apply cube_mono.injective
      simpa only [one_pow] using (sub_eq_zero.mp e).symm
    exact (mul_ne_zero (nz u uo) (nz v vo)) q0
  · exact level_ne_one un vn q1
  · exact level_ne_neg_one un qm

/-- Every pair of oriented rectangle ratios in a physical grid avoids the
cube class at every index. The signs of the two complements may differ. -/
theorem grid_non_cube (k : ℕ) {g : Grid ℤ} (hg : g∈candidates) (o p : Chart) :
    ¬∃ w : ℤ, integerValue k (level (value g o) (value g p))=w^3 := by
  obtain ⟨up,uo⟩ := rectangle_regular hg o
  obtain ⟨vp,vo⟩ := rectangle_regular hg p
  intro h
  exact level_non_cube k up.ne' vp.ne' uo vo
    ((phi_cube_iff k _).mpr ((integer_cube_iff k _).mp h))

#print axioms phi_cube_iff
#print axioms integer_cube_iff
#print axioms level_ne_neg_one
#print axioms level_non_cube
#print axioms grid_non_cube

end OMA.SemiMagicCubes.WholeSquareCyclotomicCube
