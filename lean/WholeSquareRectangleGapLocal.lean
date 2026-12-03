import WholeSquareRectangleGapClasses
import RowPrimePatternControl
import WholeSquareBlackboard

/-! Full local cube tables with an exact fourth power as the six-gap product. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleGapLocal

open ResearchClaims WholeSquareRectangleGapClasses
open WholeSquareNineCornerCharts (left right)
open scoped BigOperators

def axisGap (a : I → ℤ) (i : I) := a (right i)-a (left i)
def values (a b : I → ℤ) : Grid ℤ := fun i j => a i+b j
def six (a b : I → ℤ) := (∏ i, axisGap a i)*(∏ j, axisGap b j)

def closeCoeff : ℤ := 7*3458^3
def firstParameter (q : ℤ) := q*(4+6*closeCoeff*q+4*closeCoeff^2*q^2+closeCoeff^3*q^3)
def firstRows (t : ℤ) : I → ℤ := ![0,7*t,26*t]
def firstCols (t : ℤ) : I → ℤ := ![1,8,8+7*closeCoeff*t]
def secondParameter (q : ℤ) := q*(q+2)
def secondRows (t : ℤ) : I → ℤ := ![0,t,t+t^2]
def secondCols (t : ℤ) : I → ℤ := ![1,1+16*t,1+16*(t+t^2)]
def fixedRoots : I → ℤ := ![1,2,3]
def fixedCols (i : I) := (fixedRoots i)^3
def fixedParameter (q : ℤ) := q*(4+6*q+4*q^2+q^3)

theorem first_gaps (t : ℤ) :
    axisGap (firstRows t) = ![19*t,26*t,7*t] ∧
    axisGap (firstCols t) = ![7*closeCoeff*t,7+7*closeCoeff*t,7] := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [axisGap, firstRows,firstCols,left,right,WholeSquareNineCornerCharts.pairIndex,indexPair] <;> ring

theorem second_gaps (t : ℤ) :
    axisGap (secondRows t) = ![t^2,t+t^2,t] ∧
    axisGap (secondCols t) = ![16*t^2,16*(t+t^2),16*t] := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [axisGap,secondRows,secondCols,left,right,WholeSquareNineCornerCharts.pairIndex,indexPair]
  all_goals ring

/-- This is an exact integer fourth power before any local lifting. -/
theorem first_six_power (q : ℤ) :
    six (firstRows (firstParameter q)) (firstCols (firstParameter q)) =
    (7*3458*firstParameter q*(1+closeCoeff*q))^4 := by
  rw [six,(first_gaps _).1,(first_gaps _).2,Fin.prod_univ_three,Fin.prod_univ_three]
  simp [firstParameter,closeCoeff,Matrix.cons_val_two]
  ring

theorem second_six_power (q : ℤ) :
    six (secondRows (secondParameter q)) (secondCols (secondParameter q)) =
    (8*(secondParameter q)^2*(q+1))^4 := by
  rw [six,(second_gaps _).1,(second_gaps _).2,Fin.prod_univ_three,Fin.prod_univ_three]
  simp [secondParameter,Matrix.cons_val_two]
  ring

theorem second_mark_power (t : ℤ) :
    axisGap (secondRows t) 0*axisGap (secondCols t) 0 = (2*t)^4 := by
  rw [(second_gaps t).1,(second_gaps t).2]
  simp
  ring

theorem fixed_gaps : axisGap fixedCols = ![19,26,7] := by
  funext i
  fin_cases i <;> decide

theorem fixed_polar_coordinate : WholeSquarePolarHeight.polarLast 1 2 3 = 7 := by
  decide

theorem fixed_six_power (q : ℤ) :
    six (secondRows (fixedParameter q)) fixedCols = 3458*(fixedParameter q*(q+1))^4 := by
  rw [six,(second_gaps _).1,fixed_gaps,Fin.prod_univ_three,Fin.prod_univ_three]
  simp [fixedParameter,Matrix.cons_val_two]
  ring

private theorem residue_ne {p n : ℕ} (np : 0<n) (bound : n<p) : (n:ZMod p)≠0 := by
  intro h
  exact (not_le_of_gt bound) (Nat.le_of_dvd np ((ZMod.natCast_eq_zero_iff n p).mp h))

private theorem val_unit {p : ℕ} {u : ℤ} (un : (u:ZMod p)≠0) : padicValInt p u=0 :=
  padicValInt.eq_zero_of_not_dvd (fun h => un ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr h))

private theorem ne_of_residue {p : ℕ} {u : ℤ} (un : (u:ZMod p)≠0) : u≠0 := by
  intro e
  exact un (by simp [e])

private theorem val_mul_unit {p : ℕ} [f : Fact p.Prime] {a b : ℤ} (a0 : a≠0)
    (b0 : (b:ZMod p)≠0) : padicValInt p (a*b)=padicValInt p a := by
  rw [padicValInt.mul a0 (ne_of_residue b0),val_unit b0,add_zero]

private theorem first_parameter_val {p : ℕ} [Fact p.Prime] (hp : 7<p) :
    padicValInt p (firstParameter p)=1 := by
  unfold firstParameter
  rw [val_mul_unit (by exact_mod_cast (show p≠0 by omega)),padicValInt_self]
  push_cast
  simp only [ZMod.natCast_self,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),
    mul_zero,add_zero]
  exact_mod_cast residue_ne (p:=p) (n:=4) (by decide) (by omega)

private theorem second_parameter_val {p : ℕ} [Fact p.Prime] (hp : 7<p) :
    padicValInt p (secondParameter p)=1 := by
  unfold secondParameter
  rw [val_mul_unit (by exact_mod_cast (show p≠0 by omega)),padicValInt_self]
  push_cast
  rw [ZMod.natCast_self,zero_add]
  exact_mod_cast residue_ne (p:=p) (n:=2) (by decide) (by omega)

private theorem first_parameter_zero (p : ℕ) : (firstParameter p : ZMod p)=0 := by
  unfold firstParameter
  push_cast
  simp

private theorem second_parameter_zero (p : ℕ) : (secondParameter p : ZMod p)=0 := by
  unfold secondParameter
  push_cast
  simp

private theorem one_unit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (xn : PadicInt.toZMod x ≠ 0) :
    IsUnit x := by
  by_contra hn
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact xn (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])

private theorem lift_units {p : ℕ} [Fact p.Prime] (hp : 7<p)
    (a b seed : I → ℤ)
    (res : ∀ i j, (values a b i j : ZMod p)=(seed j:ZMod p)^3)
    (nz : ∀ j, (seed j:ZMod p)≠0) :
    ∃ g : Grid ℤ_[p], (∀ i j, g i j^3=(values a b i j:ℤ_[p])) ∧
      (∀ i j, IsUnit (g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
      ((values a b).Injective2 → g.Injective2) ∧
      (∀ i j, values a b i j=(seed j)^3 → g i j=(seed j:ℤ_[p])) := by
  have lift (i j : I) : ∃ t : ℤ_[p], t^3=(values a b i j:ℤ_[p]) ∧ IsUnit t ∧
      (values a b i j=(seed j)^3 → t=(seed j:ℤ_[p])) := by
    by_cases exactCube : values a b i j=(seed j)^3
    · refine ⟨seed j,by exact_mod_cast exactCube.symm,one_unit ?_,fun _ => rfl⟩
      simpa only [map_intCast] using nz j
    have three : (3:ZMod p)≠0 := by exact_mod_cast residue_ne (n:=3) (by decide) (by omega)
    have der : ((3*seed j^2:ℤ):ZMod p)≠0 := by
      push_cast
      exact mul_ne_zero three (pow_ne_zero _ (nz j))
    have ev : ((seed j^3-values a b i j:ℤ):ZMod p)=0 := by push_cast; rw [res i j,sub_self]
    obtain ⟨t,e,r⟩ := RowPrimePatternControl.root_near der ev
    exact ⟨t,e,one_unit (r ▸ nz j),fun h => (exactCube h).elim⟩
  choose g cub units fixed using lift
  refine ⟨g,cub,units,fun i j => ?_,fun inj i r j c eq => ?_,fixed⟩
  · simp only [cub,values,Int.cast_add]
    ring
  · apply inj
    have e := congrArg (fun z : ℤ_[p] => z^3) eq
    rw [cub,cub] at e
    exact_mod_cast e

private theorem all_first_depths {p : ℕ} [Fact p.Prime] (hp : 19<p) :
    (fun i => padicValInt p (axisGap (firstRows (firstParameter p)) i)) = ![1,1,1] ∧
    (fun j => padicValInt p (axisGap (firstCols (firstParameter p)) j)) = ![1,0,0] := by
  let t := firstParameter p
  have vv : padicValInt p t=1 := first_parameter_val (by omega)
  have tz : (t:ZMod p)=0 := first_parameter_zero p
  have t0 : t≠0 := by
    intro ht
    simp [ht] at vv
  have two : (2:ZMod p)≠0 := by exact_mod_cast residue_ne (n:=2) (by decide) (by omega)
  have seven : (7:ZMod p)≠0 := by exact_mod_cast residue_ne (n:=7) (by decide) (by omega)
  have n19 : (19:ZMod p)≠0 := by exact_mod_cast residue_ne (n:=19) (by decide) hp
  have n26 : (26:ZMod p)≠0 := by
    rw [show (26:ZMod p)=2*13 by norm_num]
    exact mul_ne_zero two (by exact_mod_cast residue_ne (n:=13) (by decide) (by omega))
  have big : ((7*closeCoeff:ℤ):ZMod p)≠0 := by
    have eq : ((7*closeCoeff:ℤ):ZMod p) = (7:ZMod p)^2*(7*26*19)^3 := by
      have h := congrArg (fun z : ℤ => (z:ZMod p))
        (show (7*closeCoeff:ℤ)=7^2*(7*26*19)^3 by norm_num [closeCoeff])
      simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using h
    rw [eq]
    exact mul_ne_zero (pow_ne_zero 2 seven)
      (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero seven n26) n19))
  have u : ((7+7*closeCoeff*t:ℤ):ZMod p)≠0 := by push_cast; simpa [tz] using seven
  have depth {c : ℤ} (hc : (c:ZMod p)≠0) : padicValInt p (c*t)=1 := by
    rw [mul_comm,val_mul_unit t0 hc,vv]
  have a : padicValInt p ((19:ℤ)*t)=1 := depth (by exact_mod_cast n19)
  have b : padicValInt p ((26:ℤ)*t)=1 := depth (by exact_mod_cast n26)
  have a' : padicValInt p ((7:ℤ)*t)=1 := depth (by exact_mod_cast seven)
  have b' : padicValInt p (7*closeCoeff*t)=1 := depth big
  have c : padicValInt p (7+7*closeCoeff*t)=0 := val_unit u
  have e : padicValInt p (7:ℤ)=0 := val_unit (by exact_mod_cast seven)
  change (fun i => padicValInt p (axisGap (firstRows t) i)) = _ ∧
    (fun j => padicValInt p (axisGap (firstCols t) j)) = _
  rw [(first_gaps t).1,(first_gaps t).2]
  constructor <;> funext i <;> fin_cases i <;>
    first | exact a | exact b | exact a' | exact b' | exact c | exact e

private theorem all_second_depths {p : ℕ} [Fact p.Prime] (hp : 7<p) :
    (fun i => padicValInt p (axisGap (secondRows (secondParameter p)) i)) = ![2,1,1] ∧
    (fun j => padicValInt p (axisGap (secondCols (secondParameter p)) j)) = ![2,1,1] := by
  let t := secondParameter p
  have vv : padicValInt p t=1 := second_parameter_val hp
  have tz : (t:ZMod p)=0 := second_parameter_zero p
  have t0 : t≠0 := by
    intro ht
    simp [ht] at vv
  have one : ((1+t:ℤ):ZMod p)≠0 := by push_cast; simp [tz]
  have sixteen : (16:ZMod p)≠0 := by
    rw [show (16:ZMod p)=2^4 by norm_num]
    exact pow_ne_zero _ (by exact_mod_cast residue_ne (n:=2) (by decide) (by omega))
  have s0 : t+t^2≠0 := by
    rw [show t+t^2=t*(1+t) by ring]
    exact mul_ne_zero t0 (ne_of_residue one)
  have a : padicValInt p (t^2)=2 := by
    rw [WholeSquareBlackboard.padicValInt_pow t0,vv,mul_one]
  have b : padicValInt p (t+t^2)=1 := by rw [show t+t^2=t*(1+t) by ring,val_mul_unit t0 one,vv]
  have c : padicValInt p (16*t^2)=2 := by
    rw [mul_comm,val_mul_unit (pow_ne_zero _ t0) (by exact_mod_cast sixteen),a]
  have d : padicValInt p (16*(t+t^2))=1 := by rw [mul_comm,val_mul_unit s0 (by exact_mod_cast sixteen),b]
  have e : padicValInt p (16*t)=1 := by rw [mul_comm,val_mul_unit t0 (by exact_mod_cast sixteen),vv]
  change (fun i => padicValInt p (axisGap (secondRows t) i)) = _ ∧
    (fun j => padicValInt p (axisGap (secondCols t) j)) = _
  rw [(second_gaps t).1,(second_gaps t).2]
  constructor <;> funext i <;> fin_cases i <;> first | exact vv | exact a | exact b | exact c | exact d | exact e

private theorem all_pairs {i j : I} (h : i<j) : ∃ k, left k=i ∧ right k=j := by
  fin_cases i <;> fin_cases j
  all_goals first | exact ⟨0,rfl,rfl⟩ | exact ⟨1,rfl,rfl⟩ | exact ⟨2,rfl,rfl⟩ | contradiction

private theorem values_injective {a b : I → ℤ} (as_ : StrictMono a) (bs : StrictMono b)
    (sep : ∀ i j, axisGap a i≠axisGap b j) : (values a b).Injective2 := by
  have clash {i r j c : I} (h : i<r) (e : a i+b j=a r+b c) : False := by
    have bc : b c<b j := by linarith only [e,as_ h]
    obtain ⟨u,ul,ur⟩ := all_pairs h
    obtain ⟨v,vl,vr⟩ := all_pairs (bs.lt_iff_lt.mp bc)
    apply sep u v
    unfold axisGap
    rw [ul,ur,vl,vr]
    linarith only [e]
  intro i r j c e
  change a i+b j=a r+b c at e
  rcases lt_trichotomy i r with h|h|h
  · exact (clash h e).elim
  · subst r
    exact ⟨rfl,bs.injective (by linarith only [e])⟩
  · exact (clash h e.symm).elim

private theorem first_values_injective {t : ℤ} (ht : 16<t) :
    (values (firstRows t) (firstCols t)).Injective2 := by
  apply values_injective
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [firstRows,Matrix.cons_val_two] <;> omega
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> (simp [firstCols,Matrix.cons_val_two,closeCoeff] <;> omega)
  · intro i j
    rw [(first_gaps t).1,(first_gaps t).2]
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two,closeCoeff] <;> omega

private theorem second_values_injective {t : ℤ} (ht : 16<t) :
    (values (secondRows t) (secondCols t)).Injective2 := by
  have big := mul_pos (show 0<t by omega) (sub_pos.mpr ht)
  apply values_injective
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [secondRows,Matrix.cons_val_two] <;> nlinarith only [ht,big]
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [secondCols,Matrix.cons_val_two] <;> nlinarith only [ht,big]
  · intro i j
    rw [(second_gaps t).1,(second_gaps t).2]
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two] <;>
      (intro e; nlinarith only [ht,big,e])

/-- The gap depths computed for the integer values are the actual
diagonal-difference depths of their local cube table. -/
theorem local_gap_product {p : ℕ} [Fact p.Prime] {a b : I → ℤ} {g : Grid ℤ_[p]}
    (cub : ∀ i j, g i j^3=(values a b i j:ℤ_[p])) (i j : I) :
    (indirect g i j)^3-(direct g i j)^3=(axisGap a i*axisGap b j:ℤ) := by
  have add (i j : I) : g i j^3+g 0 0^3=g i 0^3+g 0 j^3 := by
    simp only [cub,values,Int.cast_add]
    ring
  rw [signed_rectangle_gap add]
  simp only [gap,cub,values,axisGap,Int.cast_add,Int.cast_mul,Int.cast_sub]
  ring

/-- Every gap product has nonzero valuation modulo four, with the six-gap
product an exact integer fourth power and all nine physical roots local units. -/
theorem first_local {p : ℕ} [Fact p.Prime] (hp : 19<p) :
    let t := firstParameter p
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(values (firstRows t) (firstCols t) i j:ℤ_[p])) ∧
      (∀ i j, IsUnit (g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ g.Injective2 ∧
      (∀ i j, (padicValInt p (axisGap (firstRows t) i*axisGap (firstCols t) j):ZMod 4) =
        (![2,1,1] : I → ZMod 4) j) := by
  dsimp only
  let t := firstParameter p
  let seed : I → ℤ := ![1,2,2]
  have P : 19<(p:ℤ) := by exact_mod_cast hp
  have tp : 16<t := by
    have a : 0≤(p:ℤ)^2 := sq_nonneg _
    have b : 0≤(p:ℤ)^3 := pow_nonneg (by omega) _
    have h : 0≤(p:ℤ)*(6*closeCoeff*(p:ℤ)+4*closeCoeff^2*(p:ℤ)^2+closeCoeff^3*(p:ℤ)^3) := by
      unfold closeCoeff
      positivity
    dsimp [t,firstParameter]
    nlinarith only [P,h]
  have rc : ∀ i j, (values (firstRows t) (firstCols t) i j:ZMod p)=(seed j:ZMod p)^3 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [values,firstRows,firstCols,seed,Matrix.cons_val_two,first_parameter_zero,t] <;> ring
  have nz : ∀ j, (seed j:ZMod p)≠0 := by
    intro j
    have a : (2:ZMod p)≠0 := by exact_mod_cast residue_ne (n:=2) (by decide) (by omega)
    fin_cases j <;> simp [seed,Matrix.cons_val_two,a]
  obtain ⟨g,cub,units,add,inj,_⟩ := lift_units (by omega) (firstRows t) (firstCols t) seed rc nz
  refine ⟨g,cub,units,add,inj (first_values_injective tp),fun i j => ?_⟩
  obtain ⟨a,b⟩ := all_first_depths hp
  have nzr : axisGap (firstRows t) i ≠0 := by
    rw [(first_gaps t).1]
    fin_cases i <;> simp [Matrix.cons_val_two] <;> omega
  have nzc : axisGap (firstCols t) j ≠0 := by
    rw [(first_gaps t).2]
    fin_cases j <;> simp [Matrix.cons_val_two,closeCoeff] <;> omega
  rw [padicValInt.mul nzr nzc,congrFun a i,congrFun b j]
  fin_cases i <;> fin_cases j <;> decide

/-- A single clean marked class does not force any disjoint clean class.
In this model every chart with both omitted indices different from zero has depth two. -/
theorem second_local {p : ℕ} [Fact p.Prime] (hp : 7<p) :
    let t := secondParameter p
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(values (secondRows t) (secondCols t) i j:ℤ_[p])) ∧
      (∀ i j, IsUnit (g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧ g.Injective2 ∧
      (∀ i j, padicValInt p (axisGap (secondRows t) i*axisGap (secondCols t) j) =
        (![2,1,1] : I → ℕ) i+(![2,1,1] : I → ℕ) j) := by
  dsimp only
  let t := secondParameter p
  let seed : I → ℤ := fun _ => 1
  have P : 7<(p:ℤ) := by exact_mod_cast hp
  have tp : 16<t := by
    dsimp [t,secondParameter]
    nlinarith only [P,sq_nonneg ((p:ℤ)-7)]
  have rc : ∀ i j, (values (secondRows t) (secondCols t) i j:ZMod p)=(seed j:ZMod p)^3 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [values,secondRows,secondCols,seed,Matrix.cons_val_two,second_parameter_zero,t]
  obtain ⟨g,cub,units,add,inj,_⟩ := lift_units hp (secondRows t) (secondCols t) seed rc (by simp [seed])
  refine ⟨g,cub,units,add,inj (second_values_injective tp),fun i j => ?_⟩
  obtain ⟨a,b⟩ := all_second_depths hp
  have tpos : 0<t := by omega
  have nzr : axisGap (secondRows t) i ≠0 := by
    rw [(second_gaps t).1]
    fin_cases i <;> simp [Matrix.cons_val_two] <;> positivity
  have nzc : axisGap (secondCols t) j ≠0 := by
    rw [(second_gaps t).2]
    fin_cases j <;> simp [Matrix.cons_val_two] <;> positivity
  rw [padicValInt.mul nzr nzc,congrFun a i,congrFun b j]

/-- A fixed actual primitive row can coexist locally with a fresh
nonzero class at every chart and a fixed global cofactor. -/
theorem fixed_line_local {p : ℕ} [Fact p.Prime] (hp : 26<p) :
    let t := fixedParameter p
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(values (secondRows t) fixedCols i j:ℤ_[p])) ∧
      (∀ i j, IsUnit (g i j)) ∧
      (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
      (∀ j, g 0 j=(fixedRoots j:ℤ_[p])) ∧
      (∀ i j, padicValInt p (axisGap (secondRows t) i*axisGap fixedCols j) =
        (![2,1,1] : I → ℕ) i) := by
  dsimp only
  let t := fixedParameter p
  have tz : (t:ZMod p)=0 := by simp [t,fixedParameter]
  have vv : padicValInt p t=1 := by
    dsimp [t,fixedParameter]
    rw [val_mul_unit (by exact_mod_cast (show p≠0 by omega)),padicValInt_self]
    push_cast
    simp only [ZMod.natCast_self,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),
      mul_zero,add_zero]
    exact_mod_cast residue_ne (n:=4) (by decide) (by omega)
  have t0 : t≠0 := fun h => by simp [h] at vv
  have rc : ∀ i j, (values (secondRows t) fixedCols i j:ZMod p)=(fixedRoots j:ZMod p)^3 := by
    intro i j
    fin_cases i <;> simp [values,secondRows,fixedCols,Matrix.cons_val_two,tz]
  have nz : ∀ j, (fixedRoots j:ZMod p)≠0 := by
    intro j
    have a : (2:ZMod p)≠0 := by exact_mod_cast residue_ne (p:=p) (n:=2) (by decide) (by omega)
    have b : (3:ZMod p)≠0 := by exact_mod_cast residue_ne (p:=p) (n:=3) (by decide) (by omega)
    fin_cases j <;> simp [fixedRoots,Matrix.cons_val_two,a,b]
  obtain ⟨g,cub,units,add,_,fixed⟩ := lift_units (by omega) (secondRows t) fixedCols fixedRoots rc nz
  refine ⟨g,cub,units,add,fun j => fixed 0 j (by simp [values,fixedCols,secondRows]),fun i j => ?_⟩
  have jn : (axisGap fixedCols j:ZMod p)≠0 := by
    have a : (19:ZMod p)≠0 := by exact_mod_cast residue_ne (p:=p) (n:=19) (by decide) (by omega)
    have b : (26:ZMod p)≠0 := by exact_mod_cast residue_ne (p:=p) (n:=26) (by decide) hp
    have c : (7:ZMod p)≠0 := by exact_mod_cast residue_ne (p:=p) (n:=7) (by decide) (by omega)
    rw [fixed_gaps]
    fin_cases j <;> simp [Matrix.cons_val_two,a,b,c]
  have one : ((1+t:ℤ):ZMod p)≠0 := by push_cast; simp [tz]
  have tt : t+t^2=t*(1+t) := by ring
  rw [val_mul_unit (b0:=jn)]
  · rw [(second_gaps t).1]
    fin_cases i
    · change padicValInt p (t^2)=2
      rw [WholeSquareBlackboard.padicValInt_pow t0,vv,mul_one]
    · change padicValInt p (t+t^2)=1
      rw [tt,val_mul_unit t0 one,vv]
    · exact vv
  · rw [(second_gaps t).1]
    fin_cases i
    · exact pow_ne_zero 2 t0
    · exact tt ▸ mul_ne_zero t0 (ne_of_residue one)
    · exact t0

#print axioms first_six_power
#print axioms second_six_power
#print axioms second_mark_power
#print axioms fixed_six_power
#print axioms fixed_polar_coordinate
#print axioms local_gap_product
#print axioms first_local
#print axioms second_local
#print axioms fixed_line_local

end OMA.SemiMagicCubes.WholeSquareRectangleGapLocal
