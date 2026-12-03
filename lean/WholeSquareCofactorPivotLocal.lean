import RowPrimePatternControl
import WholeSquareMixedMinor
import WholeSquareNineCornerCharts
import SixGapSharpness
import WholeSquareBlackboard

/-! Two omitted gaps can carry arbitrary split depth while the local readings are units. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorPivotLocal

open ResearchClaims
open WholeSquareNineCornerCharts (left right)
open WholeSquareMixedMinor (minor m)
open scoped BigOperators

def phase {R : Type} [Ring R] (w : R) : Grid R :=
  ![![1,w,9],![w,1,9*w],![10,10*w,12]]

/-- The two determinant credits are units off the explicit bad factors. -/
theorem phase_determinants {R : Type} [CommRing R] (w : R) :
    (Matrix.of (phase w)).det=78*(w^2-1) ∧
      minor (phase w)=12*(w-1)*(7-6*w) := by
  constructor
  · simp [Matrix.det_fin_three,phase]
    ring
  · change (w+w-1-1)*(9*w+10*w-1-12)-(9+1-w-9*w)*(1+10-w-10*w)=_
    ring

def rows (P : ℤ) : Fin 3 → ℤ := ![0,P,999+31*P]
def cols (P : ℤ) : Fin 3 → ℤ := ![0,2*P,728+62*P]
def values (P : ℤ) (i j : Fin 3) : ℤ := 1+rows P i+cols P j

theorem positive_distinct_values {P : ℤ} (h : 31≤P) :
    SixGapSharpness.IsAdditive (values P) ∧
      (∀ i j, 0<values P i j) ∧ (values P).Injective2 := by
  constructor
  · intro i j
    unfold values
    ring
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,rows,cols] <;> omega
  · intro i j k l he
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [values,rows,cols] at he ⊢ <;> omega

def hGap (P : ℤ) (j : Fin 3) : ℤ := values P 0 (right j)-values P 0 (left j)
def vGap (P : ℤ) (i : Fin 3) : ℤ := values P (right i) 0-values P (left i) 0

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Exactly the two gaps omitted at pivot `(2,2)` have depth `n`. -/
theorem gap_depths {n : ℕ} (hn : 0<n) :
    (∀ i, padicValInt 31 (hGap (31^n) i)=if i=2 then n else 0) ∧
      (∀ i, padicValInt 31 (vGap (31^n) i)=if i=2 then n else 0) := by
  have P : (31:ℤ)∣(31:ℤ)^n := dvd_pow_self _ hn.ne'
  have u {c a : ℤ} (hp : ¬ (31:ℤ)∣c) : ¬ (31:ℤ)∣c+a*31^n := by
    intro h
    have e := dvd_sub h (P.mul_left a)
    exact hp (by simpa only [add_sub_cancel_right] using e)
  have n31 : (31:ℤ)≠0 := by decide
  have self : padicValInt 31 (31:ℤ)=1 := padicValInt_self (p:=31)
  have hpow : padicValInt 31 ((31:ℤ)^n)=n := by
    rw [WholeSquareBlackboard.padicValInt_pow n31,self,mul_one]
  have hv : padicValInt 31 (2*(31:ℤ)^n)=n := by
    rw [padicValInt.mul (by decide : (2:ℤ)≠0) (pow_ne_zero _ n31),hpow,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬(31:ℤ)∣2),zero_add]
  have lg0 : left 0=1 := by decide
  have lg1 : left 1=0 := by decide
  have lg2 : left 2=0 := by decide
  have rg0 : right 0=2 := by decide
  have rg1 : right 1=2 := by decide
  have rg2 : right 2=1 := by decide
  have hg (P : ℤ) : hGap P 0=728+60*P ∧ hGap P 1=728+62*P ∧ hGap P 2=2*P := by
    refine ⟨?_,?_,?_⟩ <;> simp [hGap,values,rows,cols,lg0,lg1,lg2,rg0,rg1,rg2] <;> ring
  have vg (P : ℤ) : vGap P 0=999+30*P ∧ vGap P 1=999+31*P ∧ vGap P 2=P := by
    refine ⟨?_,?_,?_⟩ <;> simp [vGap,values,rows,cols,lg0,lg1,lg2,rg0,rg1,rg2] <;> ring
  obtain ⟨h0,h1,h2⟩ := hg (31^n)
  obtain ⟨v0,v1,v2⟩ := vg (31^n)
  constructor
  · intro i
    fin_cases i
    · change padicValInt 31 (hGap (31^n) 0)=0
      rw [h0,padicValInt.eq_zero_of_not_dvd (u (by decide : ¬(31:ℤ)∣728))]
    · change padicValInt 31 (hGap (31^n) 1)=0
      rw [h1,padicValInt.eq_zero_of_not_dvd (u (by decide : ¬(31:ℤ)∣728))]
    · change padicValInt 31 (hGap (31^n) 2)=n
      rwa [h2]
  · intro i
    fin_cases i
    · change padicValInt 31 (vGap (31^n) 0)=0
      rw [v0,padicValInt.eq_zero_of_not_dvd (u (by decide : ¬(31:ℤ)∣999))]
    · change padicValInt 31 (vGap (31^n) 1)=0
      rw [v1,padicValInt.eq_zero_of_not_dvd (u (by decide : ¬(31:ℤ)∣999))]
    · change padicValInt 31 (vGap (31^n) 2)=n
      rwa [v2]

def squareDefect {R : Type} [Ring R] (g : Grid R) (i k j l : Fin 3) : R :=
  g i l^2+g k j^2-g i j^2-g k l^2

/-- All nine local cube roots can be lifted simultaneously while all steps,
both determinant readings and all complementary square readings are units. -/
theorem local_lift {n : ℕ} (hn : 0<n) :
    ∃ g : Grid ℤ_[31], (∀ i j, g i j^3=(values (31^n) i j:ℤ_[31])) ∧
      (∀ i j, PadicInt.toZMod (g i j)≠0) ∧
      (∀ i j k, j≠k → PadicInt.toZMod (g i j-g i k)≠0) ∧
      (∀ i k j, i≠k → PadicInt.toZMod (g i j-g k j)≠0) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧ PadicInt.toZMod (minor g) ≠ 0 ∧
      ∀ r c, PadicInt.toZMod (squareDefect g (left r) (right r) (left c) (right c)) ≠ 0 := by
  let P : ℤ := 31^n
  have pz : (P:ZMod 31)=0 := by
    change (((31:ℤ)^n:ℤ):ZMod 31)=0
    rw [Int.cast_pow,show ((31:ℤ):ZMod 31)=0 by decide,zero_pow hn.ne']
  have vm (i j : Fin 3) : (values P i j : ZMod 31)=(values 0 i j : ZMod 31) := by
    fin_cases i <;> fin_cases j <;> simp [values,rows,cols,pz] <;> norm_num
  have phase_cast : ∀ i j, ((phase (R:=ℤ) 5 i j:ℤ):ZMod 31)=phase (R:=ZMod 31) 5 i j := by decide
  have start : ∀ i j, ((3*(phase (R:=ℤ) 5 i j)^2:ℤ):ZMod 31)≠0 := by decide
  have at0 : ∀ i j, (((phase (R:=ℤ) 5 i j)^3-values 0 i j:ℤ):ZMod 31)=0 := by decide
  have lift (i j : Fin 3) : ∃ x : ℤ_[31], x^3=(values P i j:ℤ_[31]) ∧
      PadicInt.toZMod x=phase (R:=ZMod 31) 5 i j := by
    have eq := at0 i j
    push_cast at eq
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (u:=values P i j) (start i j)
      (by push_cast; rwa [vm])
    exact ⟨x,hx,hr.trans (phase_cast i j)⟩
  choose g hg hr using lift
  have units : ∀ i j, phase (R:=ZMod 31) 5 i j ≠ 0 := by decide
  have rows : ∀ i j k, j≠k → phase (R:=ZMod 31) 5 i j-phase 5 i k≠0 := by decide
  have cols : ∀ i k j, i≠k → phase (R:=ZMod 31) 5 i j-phase 5 k j≠0 := by decide
  refine ⟨g,hg,fun i j => by rw [hr i j]; exact units i j,?_,?_,?_,?_,?_⟩
  · intro i j k hne
    simpa only [map_sub,hr] using rows i j k hne
  · intro i k j hne
    simpa only [map_sub,hr] using cols i k j hne
  · let f : ℤ_[31] →+* ZMod 31 := PadicInt.toZMod
    have key : f.mapMatrix (Matrix.of g)=Matrix.of (phase (R:=ZMod 31) 5) := by
      ext i j
      exact hr i j
    change f (Matrix.of g).det≠0
    rw [f.map_det,key]
    have e := (phase_determinants (R:=ZMod 31) 5).1
    rw [e]
    decide
  · have key : PadicInt.toZMod (minor g)=minor (phase (R:=ZMod 31) 5) := by
      simp only [minor,m,map_sub,map_mul,map_add,hr]
    rw [key,(phase_determinants (R:=ZMod 31) 5).2]
    decide
  · intro r c
    have e : ∀ r c, squareDefect (phase (R:=ZMod 31) 5) (left r) (right r) (left c) (right c)≠0 := by decide
    simpa only [squareDefect,map_sub,map_add,map_pow,hr] using e r c

noncomputable def totalDepth (n : ℕ) : ℕ :=
  (∑ j, padicValInt 31 (hGap (31^n) j)) + ∑ i, padicValInt 31 (vGap (31^n) i)

noncomputable def pivotDepth (n : ℕ) (r c : Fin 3) : ℕ :=
  padicValInt 31 (hGap (31^n) (left c)) + padicValInt 31 (hGap (31^n) (right c)) +
    padicValInt 31 (vGap (31^n) (left r)) + padicValInt 31 (vGap (31^n) (right r))

/-- The two colliding spans account for the whole depth. Removing either one alone
leaves at least `n`, and omitting both at the southeast pivot leaves zero. -/
theorem omitted_depth_obstruction {n : ℕ} (hn : 0<n) :
    totalDepth n=2*n ∧ (∀ r c, pivotDepth n r c=(if r=2 then 0 else n)+(if c=2 then 0 else n)) ∧
      ∀ i, n≤totalDepth n-padicValInt 31 (hGap (31^n) i) ∧
        n≤totalDepth n-padicValInt 31 (vGap (31^n) i) := by
  obtain ⟨h,v⟩ := gap_depths hn
  have total : totalDepth n=2*n := by
    simp [totalDepth,h,v]
    omega
  refine ⟨total,?_,?_⟩
  · intro r c
    have axis (i : Fin 3) :
        (if left i=2 then n else 0)+(if right i=2 then n else 0)=if i=2 then 0 else n := by
      fin_cases i
      · change (if (1:Fin 3)=2 then n else 0)+(if (2:Fin 3)=2 then n else 0)=
          if (0:Fin 3)=2 then 0 else n
        simp
      · change (if (0:Fin 3)=2 then n else 0)+(if (2:Fin 3)=2 then n else 0)=
          if (1:Fin 3)=2 then 0 else n
        simp
      · change (if (0:Fin 3)=2 then n else 0)+(if (1:Fin 3)=2 then n else 0)=
          if (2:Fin 3)=2 then 0 else n
        simp
    unfold pivotDepth
    rw [h,h,v,v]
    have a := axis r
    have b := axis c
    omega
  · intro i
    rw [total,h,v]
    split <;> omega

/-- The locally retained factors can exceed the numerical quartic and linear floors.
The real cube-root scale is represented by its cube, the greatest table entry. -/
theorem numerical_local_floor {P : ℤ} (h : 100000≤P) :
    64*(values P 2 2)^4<P^6 ∧ 64*values P 2 2<P^3 := by
  have e : values P 2 2=1728+93*P := by
    change 1+(999+31*P)+(728+62*P)=_
    ring
  rw [e]
  have p : 0<P := by omega
  have v : 0≤1728+93*P := by omega
  have top : 1728+93*P<100*P := by omega
  have cap : (100000:ℤ)^2≤P^2 := pow_le_pow_left₀ (by decide) h 2
  have c4 : (64:ℤ)*100^4<P^2 := by norm_num at cap ⊢; omega
  have c1 : (64:ℤ)*100<P^2 := by norm_num at cap ⊢; omega
  constructor
  · calc
      _ < 64*(100*P)^4 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ top v (by decide)) (by decide)
      _ = (64*100^4)*P^4 := by ring
      _ < P^2*P^4 := mul_lt_mul_of_pos_right c4 (pow_pos p 4)
      _ = _ := by ring
  · calc
      _ < 64*(100*P) := mul_lt_mul_of_pos_left top (by decide)
      _ = (64*100)*P := by ring
      _ < P^2*P := mul_lt_mul_of_pos_right c1 p
      _ = _ := by ring

#print axioms phase_determinants
#print axioms positive_distinct_values
#print axioms gap_depths
#print axioms local_lift
#print axioms omitted_depth_obstruction
#print axioms numerical_local_floor

end OMA.SemiMagicCubes.WholeSquareCofactorPivotLocal
