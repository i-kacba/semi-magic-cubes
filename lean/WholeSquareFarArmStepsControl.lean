import WholeSquareFarArmSteps

/-! A five-cube relaxation of the completely disjoint far arms. -/
namespace OMA.SemiMagicCubes.WholeSquareFarArmStepsControl

open ResearchClaims WholeSquareFarArmSteps

private theorem cubeMono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem cube_interval (n : ℕ) :
    ∃ W : ℤ, 0 ≤ W ∧ W^3 ≤ (n:ℤ) ∧ (n:ℤ) < (W+1)^3 := by
  have hs : ∃ k : ℕ, n < k^3 := ⟨n+1, (Nat.lt_succ_self n).trans_le
    (by simpa using pow_le_pow_right₀ (show 1 ≤ n+1 by omega) (show 1 ≤ 3 by decide))⟩
  let k := Nat.find hs
  have hi : n < k^3 := Nat.find_spec hs
  have kp : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [hz] at hi
  let w := k-1
  have hw : w+1=k := by dsimp [w]; omega
  have low : w^3 ≤ n := Nat.not_lt.mp (Nat.find_min hs (show w < Nat.find hs by omega))
  exact ⟨w, by positivity, by exact_mod_cast low, by exact_mod_cast (hw.symm ▸ hi)⟩

def A (t : ℤ) : ℤ := (3*t)^3-(3*t-1)^3
def B (t : ℤ) : ℤ := (4*t)^3-(4*t-1)^3
def D (t Z : ℤ) : ℤ := (3*t)^3+(4*t)^3-Z^3

def values (t Z : ℤ) : Grid ℤ :=
  ![![D t Z-A t-B t,D t Z-B t,(4*t-1)^3],
    ![D t Z-A t,D t Z,(4*t)^3],
    ![(3*t-1)^3,(3*t)^3,Z^3]]

/-- All five roots on the far arms are integral, with two disjoint steps
equal to one. The four northwest fields are positive integer
values with the required additivity. Their cube-root requirements are absent. -/
theorem disjoint_relaxation {t : ℤ} (ht : 40 ≤ t) :
    ∃ Z : ℤ, 4*t < Z ∧
      (values t Z).Injective2 ∧ (∀ i j, 0 < values t Z i j) ∧
      (∀ i, StrictMono (values t Z i)) ∧ (∀ j, StrictMono (fun i => values t Z i j)) ∧
      (∀ i j, values t Z i j + values t Z 0 0 = values t Z i 0 + values t Z 0 j) ∧
      values t Z 2 0=(3*t-1)^3 ∧ values t Z 2 1=(3*t)^3 ∧
      values t Z 0 2=(4*t-1)^3 ∧ values t Z 1 2=(4*t)^3 ∧ values t Z 2 2=Z^3 ∧
      A t+B t < D t Z ∧ D t Z < 225*t^2 ∧ A t ≤ 3*Z^2 ∧ B t ≤ 3*Z^2 ∧
      B t < Z^3-(3*t)^3 ∧ B t < Z^3-(4*t)^3 := by
  have tp : 0 < t := by omega
  have tn : ((91*t^3).toNat : ℤ) = 91*t^3 := Int.toNat_of_nonneg (by positivity)
  obtain ⟨W,Wn,low,hi⟩ := cube_interval (91*t^3).toNat
  rw [tn] at low hi
  have wup : W < 5*t := by
    by_contra! h
    have c := cubeMono.monotone h
    nlinarith only [c,low,pow_pos tp 3]
  have wlow : 4*t+2 < W := by
    by_contra! h
    have s : 4*(W+1) ≤ 17*t := by omega
    have c := cubeMono.monotone s
    nlinarith only [c,hi,pow_pos tp 3]
  let Z := W-2
  have zp : 4*t < Z := by dsimp [Z]; omega
  have dlow : A t+B t < D t Z := by
    dsimp [A,B,D,Z]
    have s : (4*t-1)^2 ≤ (W-1)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith only [s,low,mul_pos (show 0 < t-1 by omega) (show 0 < 7*t-2 by omega)]
  have dup : D t Z < 225*t^2 := by
    dsimp [D,Z]
    have s := pow_lt_pow_left₀ wup Wn (show 2 ≠ 0 by decide)
    nlinarith only [hi,s,(show 1 ≤ W by omega)]
  have aP : 0 < A t := sub_pos.mpr (cubeMono (by omega : 3*t-1 < 3*t))
  have aB : A t < B t := by
    dsimp [A,B]
    nlinarith only [mul_nonneg tp.le (show 0 ≤ t-1 by omega),tp]
  have da : D t Z < (3*t-1)^3 := by
    have lu := cubeMono.monotone (show 2*t ≤ 3*t-1 by omega)
    have tu := mul_lt_mul_of_pos_right (show (225:ℤ) < 8*t by omega) (pow_pos tp 2)
    nlinarith only [dup,lu,tu]
  have cube_pos : 0 < (3*t-1)^3 := pow_pos (by omega) _
  have ab : (3*t-1)^3 < (3*t)^3 := cubeMono (by omega)
  have bc : (3*t)^3 < (4*t-1)^3 := cubeMono (by omega)
  have cd : (4*t-1)^3 < (4*t)^3 := cubeMono (by omega)
  have dz : (4*t)^3 < Z^3 := cubeMono zp
  have Aup : A t ≤ 3*Z^2 := by
    have cap := (gap_bounds (show 0 < 3*t-1 by omega) (show 3*t-1 < 3*t by omega)).2
    have sq := pow_le_pow_left₀ (show 0 ≤ 3*t by omega) (show 3*t ≤ Z by omega) 2
    dsimp [A]
    nlinarith only [cap,sq]
  have Bup : B t ≤ 3*Z^2 := by
    have cap := (gap_bounds (show 0 < 4*t-1 by omega) (show 4*t-1 < 4*t by omega)).2
    have sq := pow_le_pow_left₀ (show 0 ≤ 4*t by omega) zp.le 2
    dsimp [B]
    nlinarith only [cap,sq]
  have unused : B t < Z^3-(3*t)^3 ∧ B t < Z^3-(4*t)^3 := by
    have h := mul_lt_mul_of_pos_right (show (273:ℤ) < 27*t by omega) (pow_pos tp 2)
    dsimp [D] at dup
    dsimp [B]
    constructor <;> nlinarith only [dup,h,pow_pos tp 3,tp]
  refine ⟨Z,zp,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,dlow,dup,Aup,Bup,unused⟩
  · intro i k j l he
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [values,Matrix.cons_val_two] at he ⊢ <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,Matrix.cons_val_two] <;> omega
  · intro i j l jl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num at jl <;>
      simp [values,Matrix.cons_val_two] <;> omega
  · intro j i k ik
    fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num at ik <;>
      simp [values,Matrix.cons_val_two] <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,Matrix.cons_val_two,A,B,D] <;> ring

#print axioms disjoint_relaxation
end OMA.SemiMagicCubes.WholeSquareFarArmStepsControl
