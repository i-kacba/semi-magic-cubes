import WholeSquareParityRectangleShift

/-! Six-band incidence, eight-cell arms, and the rank-one cubic shift. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftBands

open WholeSquareParityRectangleShift (shiftThree)
open ResearchClaims WholeSquarePrimitiveFiniteness

/-- 0,1,2 index the intervals 01, 02, 12, in that order. -/
theorem six_band_cover (H : Fin 3 → Fin 3 → Prop)
    (a : H 0 1) (b : H 0 2) (c : H 1 0) (d : H 2 0) :
    (∀ i, ∃ j, H i j) ∧ (∀ j, ∃ i, H i j) := by
  constructor
  · intro i; fin_cases i
    · exact ⟨1,a⟩
    · exact ⟨0,c⟩
    · exact ⟨0,d⟩
  · intro j; fin_cases j
    · exact ⟨1,c⟩
    · exact ⟨0,a⟩
    · exact ⟨0,b⟩

def cells (x y : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![1,729,x],![1000,1728,x+999],![y,y+728,x+y-1]]

theorem eight_additive (x y : ℚ) (i j : Fin 3) :
    cells x y i j+cells x y 0 0=cells x y i 0+cells x y 0 j := by
  fin_cases i <;> fin_cases j <;> simp [cells] <;> ring

theorem eight_cubes {u v w h : ℚ} (e : v^3-u^3=999) (f : h^3-w^3=728)
    (i j : Fin 3) (off : (i,j)≠(2,2)) : ∃ t : ℚ, t^3=cells (u^3) (w^3) i j := by
  let roots : Fin 3 → Fin 3 → ℚ := ![![1,9,u],![10,12,v],![w,h,0]]
  refine ⟨roots i j,?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (off rfl).elim | (simp [roots,cells] <;> linarith)

def armShift (a C t : ℚ) := a*(t+C)/((a+C)*t)+2

theorem arm_shift_formula {a C t : ℚ} (an : a+C≠0) (tn : t≠0) :
    armShift a C t=((3*a+2*C)*t+a*C)/((a+C)*t) := by
  unfold armShift; field_simp; ring

theorem arm_branch_ordinary {a C : ℚ} (ap : 0<a) (cp : 0<C) :
    let t := -(a*C)/(3*a+2*C)
    t≠0 ∧ t≠-C ∧ (3*a+2*C)*t+a*C=0 := by
  have hn : 0<3*a+2*C := by positivity
  dsimp
  refine ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ap.ne' cp.ne')) hn.ne',?_,?_⟩
  · intro h
    have := (div_eq_iff hn.ne').mp h
    nlinarith [mul_pos cp (add_pos ap cp)]
  · field_simp; ring

/-- Arbitrarily many fresh primes, given avoidance of a finite support set
within the neighbourhood preserving all previously chosen digits. -/
theorem grow_two_supports {U : Type*} (P Q : U → Finset ℕ) (S : Finset ℕ)
    (start : U) (step : ∀ u : U, ∀ T : Finset ℕ, ∃ v : U,
      P u ⊆ P v ∧ Q u ⊆ Q v ∧ (∃ p ∈ P v, p ∉ T) ∧ (∃ p ∈ Q v, p ∉ T))
    (k : ℕ) : ∃ v, k ≤ (P v \ S).card ∧ k ≤ (Q v \ S).card := by
  induction k with
  | zero => exact ⟨start,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,hw⟩ := ih
    obtain ⟨v,hp,hq,⟨p,hpv,hpf⟩,⟨q,hqv,hqf⟩⟩ := step u (S ∪ P u ∪ Q u)
    simp only [Finset.mem_union,not_or] at hpf hqf
    have inc (A B : Finset ℕ) {t : ℕ} (h : A⊆B) (ht : t∈B) (hs : t∉S)
        (hn : t∉A) : (A \ S).card+1 ≤ (B \ S).card := by
      have sub : insert t (A \ S) ⊆ B \ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact Finset.mem_sdiff.mpr ⟨ht,hs⟩
        · exact Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩
      have hcard := Finset.card_le_card sub
      rwa [Finset.card_insert_of_notMem (fun hz => hn (Finset.mem_sdiff.mp hz).1)] at hcard
    exact ⟨v,(Nat.succ_le_succ hu).trans (inc _ _ hp hpv hpf.1.1 hpf.1.2),
      (Nat.succ_le_succ hw).trans (inc _ _ hq hqv hqf.1.1 hqf.2)⟩

def cubeSupport (q : ℚ) : Finset ℕ :=
  (q.num.natAbs.primeFactors ∪ q.den.primeFactors).filter (fun p => padicValRat p q%3≠0)

def ends : Fin 3 → Fin 3×Fin 3 := ![(0,1),(0,2),(1,2)]

def shiftAt (t h : ℚ) (i j : Fin 3) : ℚ :=
  let c := cells t h
  c (ends i).1 (ends j).1*c (ends i).2 (ends j).2 /
    (c (ends i).1 (ends j).2*c (ends i).2 (ends j).1)+2

theorem arm_positions (t h : ℚ) :
    shiftAt t h 0 1=armShift 1 999 t ∧ shiftAt t h 0 2=armShift 729 999 t ∧
    shiftAt t h 1 0=armShift 1 728 h ∧ shiftAt t h 2 0=armShift 1000 728 h := by
  change 1*(t+999)/(t*1000)+2=armShift 1 999 t ∧
    729*(t+999)/(t*1728)+2=armShift 729 999 t ∧
    1*(h+728)/(729*h)+2=armShift 1 728 h ∧
    1000*(h+728)/(1728*h)+2=armShift 1000 728 h
  norm_num [armShift,mul_comm]

def branch (a C : ℚ) := -(a*C)/(3*a+2*C)

theorem arm_resultant (a b C t : ℚ) :
    (3*a+2*C)*((3*b+2*C)*t+b*C)-(3*b+2*C)*((3*a+2*C)*t+a*C)=2*C^2*(b-a) := by ring

/-- At these four rational specializations each target is the unique zero
among the nine shifts, with all nine cells invertible. -/
def privateSpec : Fin 4 → ℚ×ℚ := ![(branch 1 999,1),(branch 729 999,1),
  (1,branch 1 728),(1,branch 1000 728)]

def privatePosition : Fin 4 → Fin 3×Fin 3 := ![(0,1),(0,2),(1,0),(2,0)]

set_option maxRecDepth 8192 in
theorem private_specializations : ∀ a : Fin 4, ∀ i j : Fin 3,
    cells (privateSpec a).1 (privateSpec a).2 i j≠0 ∧
    (shiftAt (privateSpec a).1 (privateSpec a).2 i j=0 ↔ (i,j)=privatePosition a) := by
  decide +kernel

/-- Rows first, then columns, numbered by the interval order 01, 02, 12. -/
def sees (b : Fin 6) (a : Fin 4) : Bool :=
  if b.val<3 then (privatePosition a).1.val==b.val else (privatePosition a).2.val+3==b.val

theorem distinct_incidence : ∀ b c : Fin 6, b≠c → ∃ a : Fin 4, sees b a≠sees c a := by decide

theorem distinct_bands {U : Type*} (P : Fin 6 → Set U) (mark : Fin 4 → U)
    (private_mem : ∀ b a, mark a∈P b ↔ sees b a=true) : Function.Injective P := by
  intro b c eq
  by_contra ne
  obtain ⟨a,ha⟩ := distinct_incidence b c ne
  have hz : (sees b a=true ↔ sees c a=true) := by rw [←private_mem,←private_mem,eq]
  cases hb : sees b a <;> cases hc : sees c a <;> simp_all

def Arm (C : ℚ) (good : ℚ → Prop) :=
  {u : ℚ×ℚ // u.2^3-u.1^3=C ∧ good (u.1^3)}

def supportAt {C : ℚ} {good : ℚ → Prop} (a : ℚ) (u : Arm C good) :=
  cubeSupport (armShift a C (u.val.1^3))

def ArmGrowth (C a b : ℚ) (good : ℚ → Prop) : Prop :=
  Nonempty (Arm C good) ∧ ∀ u : Arm C good, ∀ T : Finset ℕ, ∃ v : Arm C good,
    supportAt a u ⊆ supportAt a v ∧ supportAt b u ⊆ supportAt b v ∧
    (∃ p ∈ supportAt a v, p ∉ T) ∧ (∃ p ∈ supportAt b v, p ∉ T)

theorem eight_unbounded (S : Finset ℕ) (k : ℕ)
    (first : ArmGrowth 999 1 729 (fun t => 2000<t))
    (second : ∀ t : ℚ, 2000<t → ArmGrowth 728 1 1000
      (fun h => t+2000<h ∧ ¬∃ w : ℚ, w^3=t+h-1)) :
    ∃ t h : ℚ, 2000<t ∧ t+2000<h ∧ (¬∃ w : ℚ, w^3=t+h-1) ∧
      (∀ i j : Fin 3, (i,j)≠(2,2) → ∃ w : ℚ, w^3=cells t h i j) ∧
      (∀ i : Fin 3, ∃ j, k ≤ (cubeSupport (shiftAt t h i j) \ S).card) ∧
      (∀ j : Fin 3, ∃ i, k ≤ (cubeSupport (shiftAt t h i j) \ S).card) := by
  obtain ⟨start⟩ := first.1
  obtain ⟨u,ua,ub⟩ := grow_two_supports _ _ S start first.2 k
  have g := second _ u.property.2
  obtain ⟨start'⟩ := g.1
  obtain ⟨v,va,vb⟩ := grow_two_supports _ _ S start' g.2 k
  refine ⟨_,_,u.property.2,v.property.2.1,v.property.2.2,eight_cubes u.property.1 v.property.1,?_⟩
  have ch := arm_positions (u.val.1^3) (v.val.1^3)
  apply six_band_cover
  · rw [ch.1]; exact ua
  · rw [ch.2.1]; exact ub
  · rw [ch.2.2.1]; exact va
  · rw [ch.2.2.2]; exact vb

theorem shift_curve {r x : ℚ} (h : r^3+2=3*x^3) :
    (3*(r^3+1))^2=(3*r*x)^3+9 := by linear_combination 9*r^3*h

theorem translate_x {x y : ℚ} (eq : y^2=x^3+9) (xn : x≠0) :
    ((y+3)/x)^2-x=6*(y+3)/x^2 := by
  field_simp; linear_combination eq

theorem double_x {x y : ℚ} (eq : y^2=x^3+9) (yn : y≠0) :
    (3*x^2/(2*y))^2-2*x=(x^4-72*x)/(4*(x^3+9)) := by
  rw [←eq]; field_simp; linear_combination -32*x*eq

theorem real_translate_small {x y : ℝ} (eq : y^2=x^3+9) (big : 10≤x) :
    |6*(y+3)/x^2|≤10 := by
  have xp : 0<x := by linarith
  have yb : |y|≤x^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y+x^2),sq_nonneg (y-x^2),
      mul_nonneg (show 0≤x^3 by positivity) (show 0≤x-2 by linarith),
      mul_self_nonneg (x-4)]
  rw [abs_div,abs_of_nonneg (sq_nonneg x),div_le_iff₀ (sq_pos_of_pos xp),abs_mul]
  have h := abs_add_le y 3
  norm_num at h ⊢
  nlinarith [sq_nonneg (x-5)]

/-- The nonconstant units in the dual 3-descent are detected modulo
3, where ζ=1+ε, ε²=0, and a unit cube has zero ε-coordinate. -/
theorem dual_unit {a b : ZMod 3} (h : a≠0) :
    3*a^2*b=0 ∧ a^3≠0 ∧ 2*a^3≠0 := by revert a b; decide

theorem height_cutoff {n h D L W U : ℝ} (hn : 16≤n) (hh : 1/3<h)
    (large : n^2*h-19/6≤D) (den : D≤L+U) (sum : L≤3/4*n^2*h+7/6*W)
    (primes : W≤n/2) (logn : U≤n/2) : False := by
  have hp := mul_pos (sq_pos_of_pos (by linarith : 0<n)) (show 0<h-1/3 by linarith)
  have cap : n^2/12 < n^2*h/4 := by nlinarith
  nlinarith [mul_nonneg (show 0≤n-16 by linarith) (show 0≤n+3 by linarith)]

/-- Small abscissae which can participate in a saturation of the
rank-one generator. Here b is the square root of the reduced denominator. -/
theorem small_saturation (a c : ℤ) (b : ℕ) (ha : -6≤a ∧ a≤6)
    (hb : b=1 ∨ b=2) (hc : 0≤c ∧ c≤29)
    (eq : c^2=a^3+9*(b:ℤ)^6) (cop : b=2 → a%2=1) :
    b=1 ∧ (a= -2 ∨ a=0 ∨ a=3 ∨ a=6) := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hc
  rcases hb with rfl|rfl <;> interval_cases a <;> interval_cases c <;> norm_num at *

theorem translated_generator :
    ((6-3)/(3:ℚ))^2-3= -2 ∧ ((6+3)/(3:ℚ))^2-3=6 := by norm_num

/-- Integral Jacobian coordinates, with affine coordinates X/D² and Y/D³. -/
structure Triple (R : Type*) where
  X : R
  Y : R
  D : R
  deriving DecidableEq

def next {R : Type*} [CommRing R] (P : Triple R) : Triple R :=
  let H := 3*P.D^2-P.X
  let L := 6*P.D^3-P.Y
  let x := L^2-(P.X+3*P.D^2)*H^2
  ⟨x,L*(P.X*H^2-x)-P.Y*H^3,P.D*H⟩

theorem next_affine (P : Triple ℚ) (d : P.D≠0) (h : 3*P.D^2-P.X≠0) :
    let x := P.X/P.D^2
    let y := P.Y/P.D^3
    let m := (6-y)/(3-x)
    (next P).X/(next P).D^2=m^2-x-3 ∧
    (next P).Y/(next P).D^3=m*(x-(m^2-x-3))-y := by
  dsimp [next]
  have hn : 3-P.X/P.D^2≠0 := by
    intro e
    apply h
    have := (eq_div_iff (pow_ne_zero 2 d)).mp (sub_eq_zero.mp e)
    linarith
  set H := 3*P.D^2-P.X with he
  set L := 6*P.D^3-P.Y with le
  have sm : (6-P.Y/P.D^3)/(3-P.X/P.D^2)=L/(P.D*H) := by
    apply (div_eq_div_iff hn (mul_ne_zero d h)).mpr
    rw [he,le]; field_simp [d]
  rw [sm]
  constructor <;> field_simp [d,h] <;> ring

def positiveMultiple {R : Type*} [CommRing R] : ℕ → Triple R
  | 0 => ⟨1,1,0⟩
  | 1 => ⟨3,6,1⟩
  | 2 => ⟨-15,183,4⟩
  | k+3 => next (positiveMultiple (k+2))

def word {R : Type*} [CommRing R] (n : ℤ) : R×R :=
  let P := positiveMultiple (R:=R) n.natAbs
  ((if n<0 then -P.Y else P.Y)-3*P.D^3,3*P.D^3)

def readValue (n : ℤ) : ℚ := ((word (R:=ℤ) n).1:ℚ)/(word (R:=ℤ) n).2

theorem map_multiple {R : Type*} [CommRing R] (n : ℕ) :
    (⟨((positiveMultiple (R:=ℤ) n).X:R),((positiveMultiple (R:=ℤ) n).Y:R),
      ((positiveMultiple (R:=ℤ) n).D:R)⟩ : Triple R)=positiveMultiple n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [positiveMultiple]
    | k+3 =>
      have e := ih (k+2) (by omega)
      have ex := congrArg Triple.X e
      have ey := congrArg Triple.Y e
      have ed := congrArg Triple.D e
      dsimp only at ex ey ed
      simp only [positiveMultiple,next,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Int.cast_add,ex,ey,ed]

theorem map_word {R : Type*} [CommRing R] (n : ℤ) :
    (((word (R:=ℤ) n).1:R),((word (R:=ℤ) n).2:R))=word n := by
  have e := map_multiple (R:=R) n.natAbs
  have ey := congrArg Triple.Y e
  have ed := congrArg Triple.D e
  dsimp only at ey ed
  by_cases hn : n<0 <;> simp [word,hn,ey,ed]

def index (i : Fin 10) : ℤ := 3*(i.val:ℤ)-14

theorem choose_index {n : ℤ} (hn : n.natAbs≤15) (hc : n%3=1) : ∃ i, index i=n := by
  have lo : -15≤n := by omega
  have hi : n≤15 := by omega
  exact ⟨⟨((n+14)/3).toNat,by omega⟩,by simp [index]; omega⟩

def residue : Fin 10 → ℕ := ![145,147,20,110,44,1,90,130,150,148]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem finite_readings : ∀ i : Fin 10,
    (word (R:=ZMod 173) (index i)).2≠0 ∧
    (word (R:=ZMod 173) (index i)).1=(residue i:ZMod 173)*(word (index i)).2 := by
  decide +kernel

theorem finite_products : ∀ i j k : Fin 10,
    residue i*residue j%173=residue k → i=5 ∨ j=5 := by decide +kernel

theorem finite_integral (i : Fin 10) : (word (R:=ℤ) (index i)).2≠0 := by
  intro h
  have e := congrArg Prod.snd (map_word (R:=ZMod 173) (index i))
  dsimp only at e
  exact (finite_readings i).1 (by rw [←e,h]; simp)

theorem exact_small {i j k : Fin 10} (prod : readValue (index i)*readValue (index j)=readValue (index k)) :
    i=5 ∨ j=5 := by
  let _ : Fact (Nat.Prime 173) := ⟨by norm_num⟩
  have eq : (word (R:=ℤ) (index i)).1*(word (R:=ℤ) (index j)).1*(word (R:=ℤ) (index k)).2 =
      (word (R:=ℤ) (index k)).1*(word (R:=ℤ) (index i)).2*(word (R:=ℤ) (index j)).2 := by
    unfold readValue at prod
    have du (a : Fin 10) : ((word (R:=ℤ) (index a)).2:ℚ)≠0 := by exact_mod_cast finite_integral a
    field_simp [du] at prod
    calc
      _ = (word (R:=ℤ) (index i)).2*(word (R:=ℤ) (index j)).2*(word (R:=ℤ) (index k)).1 := by exact_mod_cast prod
      _ = _ := by ring
  have ep := congrArg (fun z : ℤ => (z:ZMod 173)) eq
  push_cast at ep
  have f (i : Fin 10) := congrArg Prod.fst (map_word (R:=ZMod 173) (index i))
  have g (i : Fin 10) := congrArg Prod.snd (map_word (R:=ZMod 173) (index i))
  dsimp only at f g
  simp only [f,g,(finite_readings _).2] at ep
  have hu : (word (R:=ZMod 173) (index i)).2*(word (index j)).2*(word (index k)).2≠0 :=
    mul_ne_zero (mul_ne_zero (finite_readings i).1 (finite_readings j).1) (finite_readings k).1
  have h : (residue i:ZMod 173)*residue j=residue k := by
    apply mul_right_cancel₀ hu
    linear_combination ep
  have vals := congrArg ZMod.val h
  apply finite_products i j k
  have lt : ∀ a : Fin 10, residue a<173 := by decide
  simpa only [←Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt (lt k)] using vals

theorem signed_unique {m n : ℤ} (mm : m%3=1) (nn : n%3=1) (eq : m.natAbs=n.natAbs) : m=n := by omega

theorem cancel_peak {a b c n u : ℤ} (un : u≠0) (ac : a≠c) (bc : b≠c)
    (peak : n=a ∨ n=b ∨ n=c) :
    (if a=n then u else 0)+(if b=n then u else 0)≠(if c=n then u else 0) := by
  rcases peak with rfl|rfl|rfl <;> split_ifs <;> omega

def separates (n : ℤ) (p : ℕ) : Prop :=
  padicValRat p (readValue n)≠0 ∧
  ∀ m : ℤ, m%3=1 → m.natAbs<n.natAbs → padicValRat p (readValue m)=0

noncomputable def inverseSquare (k : ℕ) : ℝ := if k<2 then 0 else 1/(k:ℝ)^2

theorem reciprocal_range (k : ℕ) :
    ∑ i ∈ Finset.range (k+3), inverseSquare i ≤ 3/4-1/((k:ℝ)+2) := by
  induction k with
  | zero => norm_num [Finset.sum_range_succ,inverseSquare]
  | succ k ih =>
    rw [show k+1+3=k+3+1 by omega,Finset.sum_range_succ]
    have hn : ¬k+3<2 := by omega
    rw [inverseSquare,if_neg hn]
    push_cast
    have h2 : (0:ℝ)<k+2 := by positivity
    have h3 : (0:ℝ)<k+3 := by positivity
    have step : 1/((k:ℝ)+3)^2 ≤ 1/(k+2)-1/(k+3) := by
      field_simp; nlinarith
    rw [show (k:ℝ)+1+2=k+3 by ring]
    linarith

theorem reciprocal_primes {n : ℕ} (hn : 0<n) :
    ∑ p ∈ n.primeFactors, inverseSquare p ≤ 3/4 := by
  have sub : n.primeFactors ⊆ Finset.range (n+3) := by
    intro p hp
    exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp); omega)
  have ss := Finset.sum_le_sum_of_subset_of_nonneg sub
    (f:=inverseSquare) (fun i _ _ => by unfold inverseSquare; split <;> positivity)
  have pos : (0:ℝ)≤1/((n:ℝ)+2) := by positivity
  linarith [reciprocal_range n]

/-- If the order of 3B in the local quotient is a proper divisor, remove
one prime from the index while retaining a multiple of that order. -/
theorem remove_prime {e N : ℕ} (de : e∣N) (old : e<N) :
    ∃ l ∈ N.primeFactors, ∃ m : ℕ, N=l*m ∧ e∣m := by
  obtain ⟨q,hq⟩ := de
  have ne : q≠1 := by rintro rfl; simp_all
  obtain ⟨l,hl,dq⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨z,hz⟩ := dq
  have eq : N=l*(e*z) := by rw [hq,hz]; ring
  exact ⟨l,Nat.mem_primeFactors.mpr ⟨hl,⟨_,eq⟩,by omega⟩,e*z,eq,dvd_mul_right _ _⟩

/-- There is a single flex translate attached to each removed prime. -/
theorem remove_translate {G : Type*} [AddCommGroup G] {P T : G} {a l b j : ℤ}
    (bezout : a*l+3*b=1) (three : (3:ℤ) • P=0) (local_eq : l • P=j • T) :
    P=(a*j) • T := by
  calc P = (a*l+3*b) • P := by rw [bezout,one_zsmul]
       _ = a • (l • P)+b • ((3:ℤ) • P) := by rw [add_zsmul,mul_zsmul,mul_comm 3 b,mul_zsmul]
       _ = _ := by rw [local_eq,three,zsmul_zero,add_zero,mul_zsmul]

/-- D is the denominator of the chosen translate, and d(l) the denominator
of the translate at n/l. The local input concerns one prime power at a time. -/
structure Denominators (n : ℤ) (h : ℝ) where
  D : ℕ
  d : ℕ → ℕ
  pos : 0<D
  smaller : ∀ l ∈ n.natAbs.primeFactors, 0<d l
  lower : (n.natAbs:ℝ)^2*h-19/6≤Real.logb 2 D
  upper : ∀ l ∈ n.natAbs.primeFactors,
    Real.logb 2 (d l)≤(n.natAbs:ℝ)^2*h*inverseSquare l+7/6
  local_digit : ∀ p k : ℕ, p.Prime → 0<k → p^k∣D →
    separates n p ∨ ∃ l ∈ n.natAbs.primeFactors, p^k∣l*d l

theorem isolating_prime {n : ℤ} {h : ℝ} (hh : 1/3<h) (big : 16≤n.natAbs)
    (log_bound : Real.logb 2 n.natAbs≤n.natAbs/2)
    (count : ((n.natAbs.primeFactors.card:ℕ):ℝ)≤n.natAbs/2)
    (E : Denominators n h) : ∃ p : ℕ, p.Prime ∧ separates n p := by
  by_contra! no
  let S := n.natAbs.primeFactors
  have lp (l : ℕ) (hl : l∈S) : 0<l := (Nat.prime_of_mem_primeFactors hl).pos
  have dp : 0<∏ l ∈ S, E.d l := Finset.prod_pos E.smaller
  have rad : 0<∏ l ∈ S, l := Finset.prod_pos lp
  have dvd : E.D ∣ ∏ l ∈ S, l*E.d l := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    by_cases zero : k=0
    · simp [zero]
    rcases E.local_digit p k hp (Nat.pos_of_ne_zero zero) hd with s|⟨l,hl,u⟩
    · exact (no p hp s).elim
    · exact u.trans (Finset.dvd_prod_of_mem _ hl)
  rw [Finset.prod_mul_distrib] at dvd
  have bd := Nat.le_of_dvd (Nat.mul_pos rad dp) dvd
  have log := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (show (0:ℝ)<E.D by exact_mod_cast E.pos)
    (show (E.D:ℝ)≤(((∏ l ∈ S, l)*(∏ l ∈ S, E.d l):ℕ):ℝ) by exact_mod_cast bd)
  push_cast at log
  have rp : (0:ℝ)<∏ l ∈ S,(l:ℝ) := Finset.prod_pos (fun l hl => by exact_mod_cast lp l hl)
  have dd : (0:ℝ)<∏ l ∈ S,(E.d l:ℝ) := Finset.prod_pos (fun l hl => by exact_mod_cast E.smaller l hl)
  rw [Real.logb_mul rp.ne' dd.ne',
    Real.logb_prod (b:=2) S (fun i => (E.d i:ℝ))
      (fun i hi => by exact_mod_cast (E.smaller i hi).ne')] at log
  have rcap : ((∏ l ∈ S,l : ℕ):ℝ)≤n.natAbs := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0<n.natAbs) (Nat.prod_primeFactors_dvd n.natAbs)
  push_cast at rcap
  have lr := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    rp rcap
  have hs := Finset.sum_le_sum E.upper
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have hw := mul_le_mul_of_nonneg_left (reciprocal_primes (by omega : 0<n.natAbs))
    (mul_nonneg (sq_nonneg (n.natAbs:ℝ)) (by linarith : 0≤h))
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  have total : Real.logb 2 E.D ≤ (∑ i ∈ S, Real.logb 2 (E.d i))+Real.logb 2 n.natAbs := by
    linarith only [log,lr]
  have totalSmall : (∑ i ∈ S, Real.logb 2 (E.d i)) ≤
      3/4*(n.natAbs:ℝ)^2*h+7/6*n.natAbs.primeFactors.card := by
    dsimp [S]; linarith only [hs,hw]
  exact height_cutoff (by exact_mod_cast big) hh E.lower total totalSmall count log_bound


theorem twice_add_one_le_power {k : ℕ} (hk : 3≤k) : 2*k+1≤2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem log_large {n : ℕ} (big : 16≤n) : Real.logb 2 n≤n/2 := by
  have cap : n≤2^(n/2) := (show n≤2*(n/2)+1 by omega).trans
    (twice_add_one_le_power (by omega))
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have e := Real.logb_le_logb_of_le (b:=2) (by norm_num) pos
    (show (n:ℝ)≤(2:ℝ)^(n/2) by exact_mod_cast cap)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at e
  have h : 2*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (show 2*(n/2)≤n by omega)
  linarith

theorem count_large {n : ℕ} (big : 16≤n) : (n.primeFactors.card:ℝ)≤n/2 := by
  have e : 2^n.primeFactors.card≤∏ p ∈ n.primeFactors,p := by
    simpa using (Finset.prod_le_prod' (s:=n.primeFactors) (f:=fun _ => 2)
      (g:=id) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le))
  have cap := e.trans (Nat.le_of_dvd (by omega : 0<n) (Nat.prod_primeFactors_dvd n))
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (show (0:ℝ)<2^n.primeFactors.card by positivity)
    (show (2:ℝ)^n.primeFactors.card≤n by exact_mod_cast cap)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  exact h.trans (log_large big)

/-- External arithmetic inputs are the one-curve Mordell--Weil description,
and the formal-group denominator and canonical-height estimates in the note. -/
structure OrbitArithmetic : Prop where
  parametrize : ∀ r : ℚ, shiftThree r → ∃ n : ℤ, n%3=1 ∧ readValue n=r^3
  nonzero : ∀ n : ℤ, n%3=1 → readValue n≠0
  height : ∃ h : ℝ, 1/3<h ∧ ∀ n : ℤ, n%3=1 → 16≤n.natAbs →
    Nonempty (Denominators n h)

theorem no_large_peak (A : OrbitArithmetic) {a b c n : ℤ} (na : a%3=1) (nb : b%3=1)
    (nc : c%3=1) (ac : a≠c) (bc : b≠c) (peak : n=a ∨ n=b ∨ n=c)
    (ma : a.natAbs≤n.natAbs) (mb : b.natAbs≤n.natAbs) (mc : c.natAbs≤n.natAbs)
    (eq : readValue a*readValue b=readValue c) : n.natAbs≤15 := by
  by_contra! big
  have zn : n%3=1 := by rcases peak with rfl|rfl|rfl <;> assumption
  obtain ⟨h,hh,arith⟩ := A.height
  obtain ⟨D⟩ := arith n zn big
  obtain ⟨p,hp,vn,other⟩ := isolating_prime hh big (log_large big) (count_large big) D
  let _ : Fact p.Prime := ⟨hp⟩
  have eval (m : ℤ) (rating : m%3=1) (le : m.natAbs≤n.natAbs) :
        padicValRat p (readValue m)=if m=n then padicValRat p (readValue n) else 0 := by
      split_ifs with same
      · rw [same]
      · exact other m rating (lt_of_le_of_ne le fun e => same (signed_unique rating zn e))
  have ev := padicValRat.mul (p:=p) (A.nonzero a na) (A.nonzero b nb)
  rw [eq,eval a na ma,eval b nb mb,eval c nc mc] at ev
  exact cancel_peak vn ac bc peak ev.symm

theorem classify (A : OrbitArithmetic) {r s : ℚ} (hr : shiftThree r) (hs : shiftThree s)
    (ht : shiftThree (r*s)) : r=1 ∨ s=1 := by
  obtain ⟨a,na,ra⟩ := A.parametrize r hr
  obtain ⟨b,nb,sb⟩ := A.parametrize s hs
  obtain ⟨c,nc,tc⟩ := A.parametrize (r*s) ht
  have eq : readValue a*readValue b=readValue c := by rw [ra,sb,tc,mul_pow]
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  by_contra! bad
  have a1 : readValue a≠1 := by rw [ra]; exact fun e => bad.1 (inj (e.trans (one_pow 3).symm))
  have b1 : readValue b≠1 := by rw [sb]; exact fun e => bad.2 (inj (e.trans (one_pow 3).symm))
  have ac : a≠c := by
    rintro rfl
    exact b1 ((mul_eq_left₀ (A.nonzero a na)).mp eq)
  have bc : b≠c := by
    rintro rfl
    exact a1 ((mul_eq_right₀ (A.nonzero b nb)).mp eq)
  let n := if a.natAbs≥b.natAbs ∧ a.natAbs≥c.natAbs then a else if b.natAbs≥c.natAbs then b else c
  have h : (n=a ∨ n=b ∨ n=c) ∧ a.natAbs≤n.natAbs ∧ b.natAbs≤n.natAbs ∧ c.natAbs≤n.natAbs := by
    dsimp [n]; split_ifs <;> omega
  have bound := no_large_peak A na nb nc ac bc h.1 h.2.1 h.2.2.1 h.2.2.2 eq
  obtain ⟨i,rfl⟩ := choose_index (h.2.1.trans bound) na
  obtain ⟨j,rfl⟩ := choose_index (h.2.2.1.trans bound) nb
  obtain ⟨k,rfl⟩ := choose_index (h.2.2.2.trans bound) nc
  rcases exact_small eq with rfl|rfl
  · exact a1 (by change (3:ℚ)/3=1; norm_num)
  · exact b1 (by change (3:ℚ)/3=1; norm_num)

theorem rational_locus (A : OrbitArithmetic) (r s : ℚ) :
    shiftThree r ∧ shiftThree s ∧ shiftThree (r*s) ↔
      (r=1 ∧ shiftThree s) ∨ (s=1 ∧ shiftThree r) := by
  constructor
  · rintro ⟨hr,hs,ht⟩
    exact (classify A hr hs ht).elim (fun h => Or.inl ⟨h,hs⟩) (fun h => Or.inr ⟨h,hr⟩)
  · have one : shiftThree 1 := ⟨1,by norm_num⟩
    rintro (⟨rfl,hs⟩|⟨rfl,hr⟩)
    · simpa using And.intro one (And.intro hs hs)
    · simpa using And.intro hr (And.intro one hr)

theorem no_grid_band (A : OrbitArithmetic) {g : Grid ℤ} (hg : g∈candidates) :
    ¬WholeSquareParityRectangleShift.threeOnRowBand g ∧
      ¬WholeSquareParityRectangleShift.threeOnRowBand (WholeSquareMixedCubicBand.transpose g) := by
  have row {u : Grid ℤ} (hu : u∈candidates) : ¬WholeSquareParityRectangleShift.threeOnRowBand u := by
    rintro ⟨i,m⟩
    have ht := m 1
    rw [←WholeSquareMixedCubicBand.ratio_mul hu i] at ht
    rcases classify A (m 2) (m 0) ht with e|e
    · exact (WholeSquareMixedCubicBand.ratio_range hu i 2).2.ne e
    · exact (WholeSquareMixedCubicBand.ratio_range hu i 0).2.ne e
  exact ⟨row hg,row ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩⟩

theorem five_coordinates (A : OrbitArithmetic) {r s x y z : ℚ}
    (hr : r^3+2=3*x^3) (hs : s^3+2=3*y^3) (ht : (r*s)^3+2=3*z^3) :
    (r=1 ∧ x=1 ∧ z=y) ∨ (s=1 ∧ y=1 ∧ z=x) := by
  have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  rcases classify A ⟨x,hr⟩ ⟨y,hs⟩ ⟨z,ht⟩ with rfl|rfl
  · simp only [one_pow,one_mul] at hr ht
    exact Or.inl ⟨rfl,inj (by norm_num; linarith),inj (by linarith)⟩
  · simp only [one_pow,mul_one] at hs ht
    exact Or.inr ⟨rfl,inj (by norm_num; linarith),inj (by linarith)⟩

theorem unequal_support (A : OrbitArithmetic) (u v w : WholeSquareParityRectangleShift.ShiftRep)
    (band : u.a*v.a*w.b=w.a*u.b*v.b) (su : u.ratio<1) (sv : v.ratio<1) :
    ¬∀ p : ℕ, p.Prime → (p∣u.d ↔ p∣v.d) ∧ (p∣v.d ↔ p∣w.d) := by
  intro same
  obtain ⟨du,dv,dw⟩ := WholeSquareParityRectangleShift.band_cyclic_class u v w band same
  have root (a : WholeSquareParityRectangleShift.ShiftRep) (h : a.d=3) : shiftThree a.ratio := by
    refine ⟨(a.z:ℚ)/a.b,?_⟩
    simpa [h] using a.read
  have prod : u.ratio*v.ratio=w.ratio := by
    unfold WholeSquareParityRectangleShift.ShiftRep.ratio
    have nz (a : WholeSquareParityRectangleShift.ShiftRep) : (a.b:ℚ)≠0 := by exact_mod_cast a.b_pos.ne'
    field_simp [nz]
    have key : u.a*v.a*w.b=u.b*v.b*w.a := by rw [band]; ring
    exact_mod_cast key
  have hw := root w dw
  rw [←prod] at hw
  exact (classify A (root u du) (root v dv) hw).elim su.ne sv.ne

#print axioms six_band_cover
#print axioms eight_additive
#print axioms eight_cubes
#print axioms arm_shift_formula
#print axioms arm_branch_ordinary
#print axioms grow_two_supports
#print axioms arm_positions
#print axioms arm_resultant
#print axioms private_specializations
#print axioms distinct_incidence
#print axioms distinct_bands
#print axioms eight_unbounded
#print axioms shift_curve
#print axioms translate_x
#print axioms double_x
#print axioms real_translate_small
#print axioms dual_unit
#print axioms height_cutoff
#print axioms small_saturation
#print axioms translated_generator
#print axioms next_affine
#print axioms map_multiple
#print axioms map_word
#print axioms choose_index
#print axioms finite_readings
#print axioms finite_products
#print axioms finite_integral
#print axioms exact_small
#print axioms signed_unique
#print axioms cancel_peak
#print axioms reciprocal_range
#print axioms reciprocal_primes
#print axioms remove_prime
#print axioms remove_translate
#print axioms isolating_prime
#print axioms twice_add_one_le_power
#print axioms log_large
#print axioms count_large
#print axioms no_large_peak
#print axioms classify
#print axioms rational_locus
#print axioms no_grid_band
#print axioms five_coordinates
#print axioms unequal_support

end OMA.SemiMagicCubes.WholeSquareSixShiftBands

