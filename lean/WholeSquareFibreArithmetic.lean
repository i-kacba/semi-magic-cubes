import WholeSquareRectangleTorus
import CubeProgressions
import Mathlib.NumberTheory.FLT.Three

/-! Reconstruction and arithmetic of the four cube conditions on a fixed
rectangle-ratio fibre. -/
namespace OMA.SemiMagicCubes.WholeSquareFibreArithmetic

open ResearchClaims WholeSquareRectangleTorus

def fromAxes (r : Grid ℚ) (u v : Fin 3 → ℚ) : Grid ℚ :=
  ![![1,v 1,v 2], ![u 1,r 1 1*u 1*v 1,r 1 2*u 1*v 2],
    ![u 2,r 2 1*u 2*v 1,r 2 2*u 2*v 2]]

def AdditiveAtPivot (g : Grid ℚ) : Prop :=
  ∀ i j, g i j^3+1=g i 0^3+g 0 j^3

def SameRatios (g r : Grid ℚ) : Prop :=
  ∀ i j : Fin 2, quotient g i.succ j.succ = r i.succ j.succ

def deficit (r : Grid ℚ) (i j : Fin 3) : ℚ := 1-r i j^3

/-- All four cube equations and all four ratio equalities are recovered on
the nonzero pivot chart. The shape's determinant is included in both directions. -/
theorem fibre_iff {g r : Grid ℚ} (piv : g 0 0 = 1)
    (u0 : ∀ i, g i 0 ≠ 0) (v0 : ∀ j, g 0 j ≠ 0)
    {t : ℚ} (ht : t ≠ 0) (tp : complement (g 1 0) = t)
    (hL : deficit r 1 1 ≠ 0) :
    AdditiveAtPivot g ∧ SameRatios g r ↔
      deficit r 1 1 * deficit r 2 2 = deficit r 1 2 * deficit r 2 1 ∧
      complement (g 2 0) = (deficit r 2 1 / deficit r 1 1)*t ∧
      complement (g 0 1) = deficit r 1 1/t ∧
      complement (g 0 2) = deficit r 1 2/t ∧
      g = fromAxes r (fun i => g i 0) (g 0) := by
  constructor
  · rintro ⟨add, hr⟩
    have fac (i j : Fin 2) :
        deficit r i.succ j.succ =
          complement (g i.succ 0)*complement (g 0 j.succ) := by
      unfold deficit
      rw [←hr i j]
      exact (complement_iff (u0 _) (v0 _)).2 (add i.succ j.succ)
    obtain ⟨hu,hv,hw,det⟩ := fibre_factors ht hL
      (by simpa [tp] using fac 0 0) (by simpa [tp] using fac 0 1)
      (fac 1 0) (fac 1 1)
    refine ⟨det,hu,hv,hw,?_⟩
    have val (i j : Fin 2) : g i.succ j.succ = r i.succ j.succ*g i.succ 0*g 0 j.succ := by
      have q := (div_eq_iff (mul_ne_zero (u0 _) (v0 _))).1 (hr i j)
      simpa only [mul_assoc] using q
    funext i j
    fin_cases i <;> fin_cases j <;> simp [fromAxes,piv]
    · exact val 0 0
    · exact val 0 1
    · exact val 1 0
    · exact val 1 1
  · rintro ⟨det,hu,hv,hw,eg⟩
    obtain ⟨f₁,f₂,f₃,f₄⟩ := fibre_factorization ht hL det
    have vals (i j : Fin 2) : g i.succ j.succ = r i.succ j.succ*g i.succ 0*g 0 j.succ := by
      have e := congrFun (congrFun eg i.succ) j.succ
      fin_cases i <;> fin_cases j <;> simpa [fromAxes] using e
    have rat : SameRatios g r := by
      intro i j
      unfold quotient
      rw [vals]
      field_simp [u0 _,v0 _]
    have fac (i j : Fin 2) : deficit r i.succ j.succ =
        complement (g i.succ 0)*complement (g 0 j.succ) := by
      fin_cases i <;> fin_cases j
      · change deficit r 1 1 = complement (g 1 0)*complement (g 0 1)
        rw [tp,hv,f₁]
      · change deficit r 1 2 = complement (g 1 0)*complement (g 0 2)
        rw [tp,hw,f₂]
      · change deficit r 2 1 = complement (g 2 0)*complement (g 0 1)
        rw [hu,hv,f₃]
      · change deficit r 2 2 = complement (g 2 0)*complement (g 0 2)
        rw [hu,hw,f₄]
    have add (i j : Fin 2) : g i.succ j.succ^3+1=g i.succ 0^3+g 0 j.succ^3 := by
      apply (complement_iff (u0 _) (v0 _)).mp
      change 1-(quotient g i.succ j.succ)^3 = _
      rw [rat i j]
      exact fac i j
    refine ⟨?_,rat⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [piv,add_comm]
    · have h : g 1 1^3+1=g 1 0^3+g 0 1^3 := add 0 0
      linear_combination h
    · have h : g 1 2^3+1=g 1 0^3+g 0 2^3 := add 0 1
      linear_combination h
    · have h : g 2 1^3+1=g 2 0^3+g 0 1^3 := add 1 0
      linear_combination h
    · have h : g 2 2^3+1=g 2 0^3+g 0 2^3 := add 1 1
      linear_combination h

/-- Ordered rational axes satisfying the four compatibility conditions
reconstruct the entire positive distinct normalized grid. -/
theorem reconstruct {r : Grid ℚ} {u v : Fin 3 → ℚ}
    (u0 : u 0 = 1) (v0 : v 0 = 1) (um : StrictMono u) (vm : StrictMono v)
    {t : ℚ} (ht : t ≠ 0) (hL : deficit r 1 1 ≠ 0)
    (det : deficit r 1 1 * deficit r 2 2 = deficit r 1 2 * deficit r 2 1)
    (tu : complement (u 1) = t) (ku : complement (u 2) = (deficit r 2 1 / deficit r 1 1)*t)
    (lv : complement (v 1) = deficit r 1 1/t) (mv : complement (v 2) = deficit r 1 2/t) :
    (fromAxes r u v) ∈ WholeSquareProjectiveUniform.normalized ∧ SameRatios (fromAxes r u v) r := by
  let g := fromAxes r u v
  have gu (i : Fin 3) : g i 0 = u i := by
    fin_cases i <;> simp [g,fromAxes,u0]
  have gv (j : Fin 3) : g 0 j = v j := by
    fin_cases j <;> simp [g,fromAxes,v0]
  have piv : g 0 0 = 1 := (gu 0).trans u0
  have up (i : Fin 3) : 0 < u i := by
    have h := um.monotone (Fin.zero_le i)
    linarith only [h,u0]
  have vp (j : Fin 3) : 0 < v j := by
    have h := vm.monotone (Fin.zero_le j)
    linarith only [h,v0]
  have guF : (fun i => g i 0) = u := funext gu
  have gvF : g 0 = v := funext gv
  have ⟨add,rat⟩ := (fibre_iff (r := r) piv (fun i => by rw [gu]; exact (up i).ne')
    (fun j => by rw [gv]; exact (vp j).ne') ht (by rwa [gu]) hL).mpr
    ⟨det, by rwa [gu], by rwa [gv], by rwa [gv], by rw [guF,gvF]⟩
  have eq (i j : Fin 3) : g i j^3=u i^3+(v j^3-1) := by
    have a := add i j
    rw [gu,gv] at a
    linarith only [a]
  have cp := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3))
  have ou : StrictMono (fun i : Fin 3 => u i^3) := cp.comp um
  have ov : StrictMono (fun j : Fin 3 => v j^3-1) := fun i j h => sub_lt_sub_right (cp (vm h)) _
  have row (i : Fin 3) : StrictMono (g i) := by
    intro j l h
    apply cp.lt_iff_lt.mp
    rw [eq,eq]
    linarith only [ov h]
  have col (j : Fin 3) : StrictMono (fun i => g i j) := by
    intro i k h
    apply cp.lt_iff_lt.mp
    rw [eq,eq]
    linarith only [ou h]
  have pos (i j : Fin 3) : 0 < g i j :=
    (show 0 < g i 0 by rw [gu]; exact up i).trans_le ((row i).monotone (Fin.zero_le j))
  have inj := CubeProgressions.translated_cells_injective (fun i => u i^3) (fun j => v j^3-1)
    ou.injective ov.injective (fun i j => ⟨g i j, eq i j⟩)
    (fun i j => by rw [←eq]; exact pow_ne_zero 3 (pos i j).ne')
  refine ⟨⟨⟨?_,pos,row,col,?_⟩,piv⟩,rat⟩
  · intro i k j l e
    change g i j = g k l at e
    have h : u i^3+(v j^3-1)=u k^3+(v l^3-1) := by
      rw [←eq,←eq,e]
    exact Prod.mk_inj.mp (@inj (i,j) (k,l) h)
  · intro i j
    change g i j^3+g 0 0^3=g i 0^3+g 0 j^3
    rw [piv,one_pow]
    exact add i j

/-- Replacement of a complement by its cubed axis root. -/
theorem complement_eq_iff {x s : ℚ} :
    complement x = s ↔ x^3 = (1-s)⁻¹ := by
  unfold complement
  rw [one_div]
  constructor
  · intro h
    have eq : (x^3)⁻¹ = 1-s := by linarith only [h]
    rw [←eq, inv_inv]
  · intro h
    rw [h, inv_inv]
    ring

/-- The nonzero numerator and denominator of a reduced cube ratio have
the same entire gcd before cancellation. -/
theorem clear_cube {A B a b : ℕ} (a_lt : a < b) (cop : a.Coprime b)
    (eq : B*b^3 = A*(b^3-a^3)) :
    let G := Nat.gcd A B
    A=G*b^3 ∧ B=G*(b^3-a^3) ∧ A-B=G*a^3 := by
  dsimp only
  have ab : a^3 ≤ b^3 := by gcongr
  have cb : (b^3).Coprime (b^3-a^3) :=
    (Nat.coprime_self_sub_right ab).mpr (Nat.Coprime.pow 3 3 cop.symm)
  obtain ⟨g, hg⟩ : b^3 ∣ A := cb.dvd_of_dvd_mul_right ⟨B,by
    simpa [Nat.mul_comm B] using eq.symm⟩
  have hb : B=g*(b^3-a^3) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ((Nat.zero_le a).trans_lt a_lt) 3)
    calc
      b^3*B = B*b^3 := Nat.mul_comm ..
      _ = A*(b^3-a^3) := eq
      _ = b^3*(g*(b^3-a^3)) := by rw [hg]; ring
  have hgcd : Nat.gcd A B = g := by
    rw [hg,hb,mul_comm (b^3) g,Nat.gcd_mul_left,cb.gcd_eq_one,mul_one]
  rw [hgcd]
  refine ⟨by simpa [mul_comm] using hg, hb,?_⟩
  rw [hg,hb,mul_comm (b^3) g,← Nat.mul_sub]
  rw [show b^3-(b^3-a^3)=a^3 by omega]

/-- Every residual prime power of the split parameter's numerator survives
in the numerator of each quotient complement. -/
theorem residue_dvd_numerator {m n E f b G p : ℕ}
    (m0 : m ≠ 0) (n0 : n ≠ 0) (E0 : E ≠ 0) (f0 : f ≠ 0)
    (b0 : b ≠ 0) (G0 : G ≠ 0) (hp : p.Prime) (cop : m.Coprime n)
    (h : f^3*m=G*b^3) (hd : G ∣ E*n) :
    p^(m.factorization p % 3) ∣ E := by
  by_cases e0 : m.factorization p % 3 = 0
  · simp [e0]
  have pm : p ∣ m := by
    by_contra e
    simp [Nat.factorization_eq_zero_of_not_dvd e] at e0
  have pn : ¬p ∣ n := fun e => hp.not_dvd_one (by
    simpa [cop.gcd_eq_one] using Nat.dvd_gcd pm e)
  have v := congrArg (fun x : ℕ => x.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero _ f0) m0,
    Nat.factorization_mul G0 (pow_ne_zero _ b0),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at v
  have eqmod : m.factorization p % 3 = G.factorization p % 3 := by omega
  have lb : G.factorization p ≤ E.factorization p := by
    have f := (Nat.factorization_le_iff_dvd G0 (mul_ne_zero E0 n0)).2 hd p
    simpa only [Nat.factorization_mul E0 n0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd pn,add_zero] using f
  apply (hp.pow_dvd_iff_le_factorization E0).2
  rw [eqmod]
  exact (Nat.mod_le _ _).trans lb

/-- Coprimality of even one of the column fractions would make all three
parts of the first row split cubes, in contradiction with exponent-three FLT. -/
theorem coprime_column_impossible {m a b f d : ℕ}
    (b0 : b ≠ 0) (f0 : f ≠ 0) (d0 : d ≠ 0)
    (split : m+b^3=a^3) (cancel : f^3*m=d^3) : False := by
  have fd : f ∣ d := (Nat.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp ⟨m,cancel.symm⟩
  obtain ⟨c,hc⟩ := fd
  have c0 : c ≠ 0 := by intro e; simp [hc,e] at d0
  have mc : m=c^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero f0) 3)
    simpa [hc,mul_pow] using cancel
  have a0 : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : (3:ℕ) ≠ 0)] at split
    have bp : 0 < b^3 := pow_pos (Nat.pos_of_ne_zero b0) 3
    omega
  exact fermatLastTheoremThree c b a c0 b0 a0 (mc ▸ split)

/-- A pair of integral branch forms can share only divisors of their
determinant once the input pair is primitive. -/
theorem gcd_linear_forms {a b c d m n g : ℤ} (cp : IsCoprime m n)
    (h₁ : g ∣ a*m+b*n) (h₂ : g ∣ c*m+d*n) : g ∣ a*d-b*c := by
  have hd₁ : g ∣ (a*d-b*c)*m := by
    rw [show (a*d-b*c)*m=d*(a*m+b*n)-b*(c*m+d*n) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ d) (dvd_mul_of_dvd_right h₂ b)
  have hd₂ : g ∣ (a*d-b*c)*n := by
    rw [show (a*d-b*c)*n=a*(c*m+d*n)-c*(a*m+b*n) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₂ a) (dvd_mul_of_dvd_right h₁ c)
  obtain ⟨s,t,eq⟩ := cp
  have H := dvd_add (dvd_mul_of_dvd_right hd₁ s) (dvd_mul_of_dvd_right hd₂ t)
  rwa [show s*((a*d-b*c)*m)+t*((a*d-b*c)*n)=a*d-b*c by
    linear_combination (a*d-b*c)*eq] at H

theorem seed_cancellation :
    Nat.gcd (3375*728) (3367*729) = 91*3^3 ∧
      3375*728 = (91*3^3)*10^3 ∧ 3375*728-3367*729 = 91*3^3 := by
  decide +kernel

#print axioms fibre_iff
#print axioms reconstruct
#print axioms complement_eq_iff
#print axioms clear_cube
#print axioms residue_dvd_numerator
#print axioms coprime_column_impossible
#print axioms gcd_linear_forms
#print axioms seed_cancellation

end OMA.SemiMagicCubes.WholeSquareFibreArithmetic
