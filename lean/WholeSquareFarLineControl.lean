import WholeSquareLineRemainder
import RowPrimePatternControl
import SixGapSharpness

/-! A separate-place control for the two far-line bounds. The real roots and
the Hensel lifts are branches of the same integer values in different fields.
Their ninth root is the common rational integer (3q). -/
namespace OMA.SemiMagicCubes.WholeSquareFarLineControl

open ResearchClaims WholeSquareMixedMinor
open scoped BigOperators

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "P" => ℤ_[31]
local notation "red" => PadicInt.toZMod

def row (T : ℤ) : Fin 3 → ℤ := ![0,2*T,9*T-1]
def col (T : ℤ) : Fin 3 → ℤ := ![0,4*T,8*T-1]
def value (T : ℤ) : Grid ℤ := fun i j => 10*T+2+row T i+col T j

private def seed : Grid ℤ := ![![4,20,1],![20,4,5],![1,5,0]]

def gap (nodes : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  nodes (indexPair i).2 - nodes (indexPair i).1

def span (T : ℤ) : ℤ := min (9*T-1) (8*T-1)

def line {F : Type} [CommRing F] (g : Grid F) (rows : Bool) (i : Fin 3) : F :=
  if rows then (g i 1-g i 0)*(g i 2-g i 1)*(g i 2-g i 0)
  else (g 1 i-g 0 i)*(g 2 i-g 1 i)*(g 2 i-g 0 i)

/-- The necessary condition on credit at 31 inherited from either orientation
of the eligible row pattern. All gaps on the perpendicular axis must be units. -/
def CreditAllowed (T : ℤ) (S : Finset ℕ) : Prop :=
  31 ∈ S → (∀ i, ¬ (31 : ℤ) ∣ gap (row T) i) ∨ (∀ i, ¬ (31 : ℤ) ∣ gap (col T) i)

noncomputable def localDepth (T : ℤ) (g : Grid P) (S : Finset ℕ) (rows : Bool) (i : Fin 3) : ℕ :=
  if 31 ∈ S then 0 else
    padicValInt 31 (SixGapSharpness.gapProduct (value T)) -
      (Matrix.of g).det.valuation - (minor g).valuation - (line g rows i).valuation

noncomputable def localPower (T : ℤ) (g : Grid P) (S : Finset ℕ) (rows : Bool) (i : Fin 3) : ℤ :=
  31 ^ localDepth T g S rows i

private theorem value_shape {T : ℤ} (hT : 1 ≤ T) :
    (value T).Injective2 ∧ (∀ i j, 0 < value T i j) ∧
    (∀ i, StrictMono (value T i)) ∧ (∀ j, StrictMono (fun i => value T i j)) ∧
    SixGapSharpness.IsAdditive (value T) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j k l h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [value,row,col,Matrix.cons_val_two] at h ⊢ <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [value,row,col,Matrix.cons_val_two] <;> omega
  · intro i j k hj
    fin_cases j <;> fin_cases k <;> norm_num at hj <;>
      simp [value,col,Matrix.cons_val_two] <;> omega
  · intro j i k hi
    fin_cases i <;> fin_cases k <;> norm_num at hi <;>
      simp [value,row,Matrix.cons_val_two] <;> omega
  · intro i j
    simp only [value]
    ring

private theorem span_eq {T : ℤ} (hT : 0 ≤ T) : span T = 8*T-1 := by
  unfold span
  exact min_eq_right (by omega)

private theorem qzero {s : ℕ} (hs : 0 < s) : ((31 : ZMod 31)^s) = 0 := by
  rw [show (31 : ZMod 31) = 0 by decide,zero_pow hs.ne']

private theorem uncredited {s : ℕ} (hs : 0 < s) {S : Finset ℕ}
    (hS : CreditAllowed (((31 : ℤ)^s)^3) S) : 31 ∉ S := by
  have dq : (31 : ℤ) ∣ ((31 : ℤ)^s)^3 := dvd_pow (dvd_pow (dvd_refl 31) hs.ne') (by decide)
  intro h
  rcases hS h with h | h
  · exact h 0 (dvd_mul_of_dvd_right dq 2)
  · exact h 0 (dvd_mul_of_dvd_right dq 4)

private theorem gap_depth {s : ℕ} (hs : 0 < s) :
    padicValInt 31 (SixGapSharpness.gapProduct (value (((31 : ℤ)^s)^3))) = 6*s := by
  let q : ℤ := 31^s
  let T := q^3
  let c := 8*(9*T-1)*(7*T-1)*(8*T-1)*(4*T-1)
  have f : SixGapSharpness.gapProduct (value T) = (31:ℤ)^(6*s)*c := by
    unfold SixGapSharpness.gapProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three,Nat.mul_comm 6 s,pow_mul]
    change _ = q^6*c
    simp [value,SixGapSharpness.indexPair,row,col,Matrix.cons_val_two,T,c]
    ring
  have u : ¬ (31 : ℤ) ∣ c := by
    intro d
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd c 31).mpr d
    norm_num [c,T,q,qzero hs] at e
    exact (by decide : (8 : ZMod 31) ≠ 0) e
  have c0 : c ≠ 0 := fun h => u (h ▸ dvd_zero _)
  have v31 : padicValInt 31 (31 : ℤ) = 1 := padicValInt_self (p := 31)
  rw [f,padicValInt.mul (pow_ne_zero _ (by decide)) c0,padicValInt.eq_zero_of_not_dvd u,add_zero,
    WholeSquareBlackboard.padicValInt_pow (by decide : (31 : ℤ) ≠ 0),v31,mul_one]

private theorem zero_valuation {x : P} (h : red x ≠ 0) : x.valuation = 0 := by
  have hx : x ≠ 0 := fun z => h (by simp [z])
  by_contra hn
  have dv := (PadicInt.mem_span_pow_iff_le_valuation x hx 1).2 (by omega)
  rw [pow_one,Ideal.mem_span_singleton] at dv
  exact h (by rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton])

/-- The selected 31-adic branches have zero ordinary matches in both
colliding pairs and a unit Vandermonde on every line. -/
theorem padic_branches {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid P, (∀ i j, g i j^3 = (value (((31 : ℤ)^s)^3) i j : P)) ∧
      g 2 2 = (3*(31 : ℤ)^s : ℤ) ∧
      (∀ j, red (g 0 j) ≠ red (g 1 j)) ∧ (∀ i, red (g i 0) ≠ red (g i 1)) ∧
      (Matrix.of g).det.valuation = 0 ∧ (minor g).valuation = 0 ∧
      (∀ S, CreditAllowed (((31 : ℤ)^s)^3) S → ∀ rows i,
        (line g rows i).valuation = 0 ∧
        localDepth (((31 : ℤ)^s)^3) g S rows i = 6*s ∧
        localPower (((31 : ℤ)^s)^3) g S rows i = ((31 : ℤ)^s)^6) := by
  let q : ℤ := 31^s
  let T := q^3
  have z : (q : ZMod 31) = 0 := by simpa only [q,Int.cast_pow,Int.cast_ofNat] using qzero hs
  have reduce (i j : Fin 3) : (value T i j : ZMod 31) = value 0 i j := by
    fin_cases i <;> fin_cases j <;>
      simp [value,row,col,Matrix.cons_val_two,T,z] <;> decide +kernel
  have sc : ∀ i j, (seed i j : ZMod 31)^3 = value 0 i j := by decide +kernel
  have su : ∀ i j, (i,j) ≠ (2,2) → (seed i j : ZMod 31) ≠ 0 := by decide +kernel
  have lift (i j : Fin 3) : ∃ t : P, t^3 = (value T i j : P) ∧
      red t = (seed i j : ZMod 31) ∧ ((i,j) = (2,2) → t = (3*q : ℤ)) := by
    by_cases h : (i,j) = (2,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨(3*q : ℤ),?_,?_,fun _ => rfl⟩
      · simp [value,row,col,Matrix.cons_val_two,T]
        ring
      · simp [map_intCast,z,seed,Matrix.cons_val_two]
    · obtain ⟨t,ct,rt⟩ := RowPrimePatternControl.root_near (u := value T i j) (A := seed i j) (p := 31)
        (by push_cast; exact mul_ne_zero (by decide) (pow_ne_zero 2 (su i j h)))
        (by push_cast; rw [reduce,sc,sub_self])
      exact ⟨t,ct,rt,fun e => (h e).elim⟩
  choose g cubes residues pivot using lift
  let f : Grid (ZMod 31) := fun i j => (seed i j : ZMod 31)
  have det : (Matrix.of g).det.valuation = 0 := by
    apply zero_valuation
    have hd : (Matrix.of f).det ≠ 0 := by decide +kernel
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,residues,f] using hd
  have mino : (minor g).valuation = 0 := by
    apply zero_valuation
    have hm : minor f ≠ 0 := by decide +kernel
    simpa only [minor,m,map_add,map_sub,map_mul,residues,f] using hm
  have vl (rows : Bool) (i : Fin 3) : (line g rows i).valuation = 0 := by
    apply zero_valuation
    have unit : ∀ b j, line f b j ≠ 0 := by decide +kernel
    cases rows
    · simpa only [line,Bool.false_eq_true,if_false,map_sub,map_mul,residues,f] using unit false i
    · have h := unit true i
      change (f i 1-f i 0)*(f i 2-f i 1)*(f i 2-f i 0) ≠ 0 at h
      change red ((g i 1-g i 0)*(g i 2-g i 1)*(g i 2-g i 0)) ≠ 0
      simpa only [map_sub,map_mul,residues,f] using h
  refine ⟨g,cubes,pivot 2 2 rfl,?_,?_,det,mino,?_⟩
  · simpa only [residues] using (by decide +kernel : ∀ j, f 0 j ≠ f 1 j)
  · simpa only [residues] using (by decide +kernel : ∀ i, f i 0 ≠ f i 1)
  · intro S hS rows i
    have h := uncredited hs hS
    have vd := vl rows i
    have d : localDepth T g S rows i = 6*s := by
      rw [localDepth,if_neg h,det,mino,vd]
      simpa only [Nat.sub_zero] using gap_depth hs
    refine ⟨vd,d,?_⟩
    rw [localPower,d,Nat.mul_comm 6 s,pow_mul]

/-- Independently of the chosen 31-adic branches, these positive real roots
are strictly sorted, distinct and additive after cubing. Their largest root
is the same rational ninth root used for the 31-adic table. -/
theorem real_branches {q : ℤ} (hq : 1 ≤ q) :
    ∃ g : Grid ℝ, (∀ i j, 0 < g i j) ∧ (∀ i j, g i j^3 = (value (q^3) i j : ℝ)) ∧
      g.Injective2 ∧ (∀ i, StrictMono (g i)) ∧ (∀ j, StrictMono (fun i => g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3 = g i 0^3+g 0 j^3) ∧
      g 2 2 = (3*q : ℤ) ∧ (∀ i j, g i j ≤ g 2 2) ∧
      min (g 2 0^3-g 0 0^3) (g 0 2^3-g 0 0^3) = (span (q^3) : ℝ) := by
  have ht : 1 ≤ q^3 := one_le_pow₀ hq
  obtain ⟨inj,pos,rows,cols,add⟩ := value_shape ht
  let g : Grid ℝ := fun i j => (value (q^3) i j : ℝ) ^ (1/3 : ℝ)
  have gp (i j : Fin 3) : (0 : ℝ) < value (q^3) i j := by exact_mod_cast pos i j
  have c (i j : Fin 3) : g i j^3 = (value (q^3) i j : ℝ) := by
    dsimp only [g]
    rw [← Real.rpow_natCast,← Real.rpow_mul (gp i j).le]
    norm_num
  have mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have gr (i : Fin 3) : StrictMono (g i) := by
    intro j k h
    apply mono.lt_iff_lt.mp
    rw [c,c]
    exact_mod_cast rows i h
  have gc (j : Fin 3) : StrictMono (fun i => g i j) := by
    intro i k h
    apply mono.lt_iff_lt.mp
    rw [c,c]
    exact_mod_cast cols j h
  refine ⟨g,fun i j => Real.rpow_pos_of_pos (gp i j) _,c,?_,gr,gc,?_,?_,?_,?_⟩
  · intro i k j l e
    apply inj
    exact_mod_cast (show (value (q^3) i j : ℝ) = value (q^3) k l by rw [← c,← c,e])
  · intro i j
    rw [c,c,c,c]
    exact_mod_cast add i j
  · apply mono.injective
    change g 2 2 ^ 3 = (((3*q : ℤ) : ℝ))^3
    rw [c]
    simp [value,row,col,Matrix.cons_val_two]
    push_cast
    ring
  · intro i j
    exact (gr i).monotone (show j ≤ 2 by omega) |>.trans
      ((gc 2).monotone (show i ≤ 2 by omega))
  · simp only [c]
    rw [span_eq (by positivity)]
    have v : (value (q^3) 2 0 : ℝ) - value (q^3) 0 0 = 9*(q:ℝ)^3-1 := by
      simp [value,row,col,Matrix.cons_val_two]
    have h : (value (q^3) 0 2 : ℝ) - value (q^3) 0 0 = 8*(q:ℝ)^3-1 := by
      simp [value,row,col,Matrix.cons_val_two]
    have qp : (0 : ℝ) ≤ q := by exact_mod_cast (show 0 ≤ q by omega)
    have cmp : 8*(q:ℝ)^3-1 ≤ 9*(q:ℝ)^3-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg qp 3)) 1
    rw [v,h,min_eq_right cmp]
    push_cast <;> rfl

/-- Both candidate upper bounds fail by arbitrary factors in this
separate-place model, even when either far line can be selected. -/
theorem no_separate_place_bound (C : ℕ) :
    ∃ s > 0, (∃ f : Grid ℝ,
      (∀ i j, 0 < f i j ∧ f i j^3 = (value (((31 : ℤ)^s)^3) i j : ℝ)) ∧
      f 2 2 = (3*(31 : ℤ)^s : ℤ) ∧ (∀ i j, f i j ≤ f 2 2) ∧
      min (f 2 0^3-f 0 0^3) (f 0 2^3-f 0 0^3) = (span (((31 : ℤ)^s)^3) : ℝ)) ∧
    ∃ g : Grid P,
      (∀ i j, g i j^3 = (value (((31 : ℤ)^s)^3) i j : P)) ∧
      g 2 2 = (3*(31 : ℤ)^s : ℤ) ∧
      ∀ S, CreditAllowed (((31 : ℤ)^s)^3) S → ∀ rows i,
        let Z : ℤ := 3*(31:ℤ)^s
        let R := localPower (((31 : ℤ)^s)^3) g S rows i
        (C:ℤ)*Z < R^2 ∧ (C:ℤ)*Z^19 < R^2*(span (((31 : ℤ)^s)^3))^6 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C:ℤ)*3^19) (by decide : (1:ℤ)<31)
  let s := n+1
  let q : ℤ := 31^s
  have qs : (31:ℤ)^n ≤ q := pow_le_pow_right₀ (by decide) (Nat.le_succ n)
  have qc := hn.trans_le qs
  have q1 : 1 ≤ q := one_le_pow₀ (by decide)
  have high : (C:ℤ)*3^19 < q^11 := qc.trans_le
    (by simpa only [pow_one] using pow_le_pow_right₀ q1 (by decide : 1 ≤ 11))
  have small : (C:ℤ)*3 < q^11 := (mul_le_mul_of_nonneg_left (by decide : (3:ℤ) ≤ 3^19)
    (by positivity : 0 ≤ (C:ℤ))).trans_lt high
  obtain ⟨f,fp,fc,_,_,_,_,fz,ft,fm⟩ := real_branches q1
  obtain ⟨g,cubes,pivot,_,_,_,_,prop⟩ := padic_branches (s := s) (by omega)
  refine ⟨s,by omega,⟨f,fun i j => ⟨fp i j,fc i j⟩,fz,ft,fm⟩,g,cubes,pivot,?_⟩
  intro S hS rows i
  dsimp only
  rw [(prop S hS rows i).2.2]
  change (C:ℤ)*(3*q) < (q^6)^2 ∧ (C:ℤ)*(3*q)^19 < (q^6)^2*(span (q^3))^6
  have m : q^3 ≤ span (q^3) := by
    have p : 1 ≤ q^3 := one_le_pow₀ q1
    rw [span_eq (by positivity)]
    omega
  constructor
  · calc
      _ = ((C:ℤ)*3)*q := by ring
      _ < q^11*q := mul_lt_mul_of_pos_right small (by omega)
      _ = _ := by ring
  · calc
      _ = ((C:ℤ)*3^19)*q^19 := by ring
      _ < q^11*q^19 := mul_lt_mul_of_pos_right high (by positivity)
      _ = (q^6)^2*(q^3)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) m _) (sq_nonneg _)

#print axioms padic_branches
#print axioms real_branches
#print axioms no_separate_place_bound

end OMA.SemiMagicCubes.WholeSquareFarLineControl
