import WholeSquareRectangleDefectHeight
import WholeSquareCyclicGrowth

/-! Rectangle phases on the nine marked points of the Segre surface over F₃. -/
namespace OMA.SemiMagicCubes.WholeSquareRectanglePhaseProjective
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareRectangleDefectShape
open WholeSquareMixedCubicBand (lo hi ratio)
abbrev F := Fin 3
abbrev V := F × F × F × F
def axis (i : F) : F × F := ![(1,0),(1,1),(0,1)] i
def point (e : Box) : V :=
  let (a,b) := axis e.1
  let (c,d) := axis e.2
  (a*c,a*d,b*c,b*d)
def center : V := (1,2,2,1)

def Short (v : V) : Prop :=
  (∃ e, v=point e ∨ v= -point e) ∨ ∃ e f : Box, e ≠ f ∧
    (v=point e+point f ∨ v= -(point e+point f) ∨
     v=point e-point f ∨ v=point f-point e)
instance (v : V) : Decidable (Short v) := by unfold Short; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem center_table : ∀ v : V, Short v ↔ v≠0 ∧ v≠center ∧ v≠ -center := by decide +kernel

variable {U : Type} [CommGroup U]
def word (w : V) (a b c d : U) : U :=
  a^w.1.val*b^w.2.1.val*c^w.2.2.1.val*d^w.2.2.2.val

theorem digit_add (s t : F) (a : U) (h : a^3=1) :
    a^(s+t).val = a^s.val*a^t.val := by
  rw [←pow_add]
  change a^((s.val+t.val)%3)=a^(s.val+t.val)
  conv_rhs => rw [←Nat.mod_add_div (s.val+t.val) 3, pow_add, pow_mul,h,one_pow,mul_one]

structure Chart (U : Type) [CommGroup U] where
  read : V → U
  zero : read 0 = 1
  add (v w : V) : read (v+w)=read v*read w

def chart (a b c d : U) (ha : a^3=1) (hb : b^3=1) (hc : c^3=1) (hd : d^3=1) : Chart U where
  read w := word w a b c d
  zero := by simp [word]
  add v w := by
    change a^(v.1+w.1).val * b^(v.2.1+w.2.1).val * c^(v.2.2.1+w.2.2.1).val *
      d^(v.2.2.2+w.2.2.2).val = _
    rw [digit_add _ _ _ ha,digit_add _ _ _ hb,digit_add _ _ _ hc,digit_add _ _ _ hd]
    unfold word
    ac_rfl

theorem read_neg (T : Chart U) (v : V) : T.read (-v)=(T.read v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←T.add,neg_add_cancel,T.zero]

theorem read_sub (T : Chart U) (v w : V) : T.read (v-w)=T.read v/T.read w := by
  rw [sub_eq_add_neg,T.add,read_neg,div_eq_mul_inv]

def Separate (T : Chart U) : Prop :=
  (∀ e, T.read (point e)≠1) ∧ Function.Injective (fun e => T.read (point e)) ∧
  ∀ e f, T.read (point e)*T.read (point f)≠1

theorem kernel_subset (T : Chart U) (h : Separate T) {v : V} (k : T.read v=1) :
    v=0 ∨ v=center ∨ v= -center := by
  by_contra! contra
  rcases (center_table v).2 contra with ⟨e,rfl|rfl⟩|⟨e,f,ne,rfl|rfl|rfl|rfl⟩
  · exact h.1 e k
  · rw [read_neg,inv_eq_one] at k; exact h.1 e k
  · exact h.2.2 e f ((T.add ..).symm.trans k)
  · rw [read_neg,inv_eq_one,T.add] at k; exact h.2.2 e f k
  · rw [read_sub,div_eq_one] at k; exact ne (h.2.1 k)
  · rw [read_sub,div_eq_one] at k; exact ne (h.2.1 k).symm

theorem rank_alternatives (T : Chart U) (h : Separate T) :
    Function.Injective T.read ∨ (∀ v, T.read v=1 ↔ v=0 ∨ v=center ∨ v= -center) := by
  by_cases k : T.read center=1
  · right; intro v
    exact ⟨kernel_subset T h,fun z => by rcases z with rfl|rfl|rfl; exact T.zero; exact k; simp [read_neg,k]⟩
  · left; intro v w eq
    have d : T.read (v-w)=1 := by rw [read_sub,eq,div_self']
    rcases kernel_subset T h d with a|a|a
    · exact sub_eq_zero.mp a
    · exact False.elim (k (a ▸ d))
    · rw [a,read_neg,inv_eq_one] at d; exact False.elim (k d)

def num (g : Grid ℤ) (e : Box) := g (lo e.1) (lo e.2)*g (hi e.1) (hi e.2)
def den (g : Grid ℤ) (e : Box) := g (lo e.1) (hi e.2)*g (hi e.1) (lo e.2)

theorem root_range {g : Grid ℤ} (hg : g∈candidates) (i j : F) :
    0<g i j ∧ g i j ≤ g 2 2 :=
  ⟨hg.1.2.1 i j, ((hg.1.2.2.1 i).monotone (by omega)).trans
    ((hg.1.2.2.2.1 2).monotone (by omega))⟩

theorem row_dvd (g : Grid ℤ) (i : F) : gapGcd g ∣ rowGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

theorem col_dvd (g : Grid ℤ) (i : F) : gapGcd g ∣ colGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd, Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

theorem offsets {g : Grid ℤ} (hg : g∈candidates) (i j : F) :
    gapGcd g ∣ g i j^3-g 0 0^3 := by
  have r : gapGcd g ∣ g i 0^3-g 0 0^3 := by
    fin_cases i
    · change _ ∣ g 0 0^3-g 0 0^3; simp
    · exact row_dvd g 2
    · exact row_dvd g 1
  have c : gapGcd g ∣ g 0 j^3-g 0 0^3 := by
    fin_cases j
    · change _ ∣ g 0 0^3-g 0 0^3; simp
    · exact col_dvd g 2
    · exact col_dvd g 1
  rw [show g i j^3-g 0 0^3=(g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) by linarith only [hg.1.2.2.2.2 i j]]
  exact dvd_add r c

theorem root_coprime {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (i j : F) : IsCoprime (g i j) (D:ℤ) := by
  obtain ⟨t⟩ := shape (e:=(0,0)) (f:=(1,1)) hg (by decide)
  have off : gapGcd g ∣ g 2 2^3-g i j^3 := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (offsets hg 2 2) (offsets hg i j)
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp hx hd
  have pg := hd.trans dv
  have z := dvd_add (pg.trans off) (dvd_pow hx (by decide : 3≠0))
  rw [sub_add_cancel] at z
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (t.coprime.isUnit_of_dvd' z (t.G_eq ▸ pg))

theorem root_unit {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (i j : F) : IsUnit (g i j : ZMod (D^2)) := by
  have cp := root_coprime hg dv i j
  have natcp : (g i j).natAbs.Coprime D := by
    simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp cp
  have eq := Int.natAbs_of_nonneg (hg.1.2.1 i j).le
  have units := (ZMod.isUnit_iff_coprime ..).mpr (natcp.pow_right 2)
  have h := congrArg (fun z : ℤ => (z : ZMod (D^2))) eq
  rw [←show ((g i j).natAbs : ZMod (D^2))=(g i j : ZMod (D^2)) by simpa only [Int.cast_natCast] using h]
  exact units

noncomputable def roots {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (i j : F) : (ZMod (D^2))ˣ := (root_unit hg dv i j).unit

def rect {U : Type} [CommGroup U] (u : Grid U) (e : Box) : U :=
  u (lo e.1) (lo e.2)*u (hi e.1) (hi e.2)/(u (lo e.1) (hi e.2)*u (hi e.1) (lo e.2))

theorem roots_val {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (i j : F) : ((roots hg dv i j : (ZMod (D^2))ˣ) : ZMod (D^2)) = (g i j : ZMod (D^2)) :=
  IsUnit.unit_spec _

theorem cube_difference {g : Grid ℤ} (hg : g∈candidates) (e : Box) :
    den g e^3-num g e^3=rowGap g e.1*colGap g e.2 := by
  let i := lo e.1
  let k := hi e.1
  let j := lo e.2
  let l := hi e.2
  have R := AxialSearch.rectangle hg.1 i k j l
  have A := AxialSearch.rectangle hg.1 i k j 0
  have B := AxialSearch.rectangle hg.1 i 0 j l
  change (g i l*g k j)^3-(g i j*g k l)^3=(g k 0^3-g i 0^3)*(g 0 l^3-g 0 j^3)
  simp only [mul_pow]
  linear_combination -(g i j^3)*R - (g i l^3-g i j^3)*A - (g k 0^3-g i 0^3)*B

theorem rect_cube {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (e : Box) : rect (roots hg dv) e^3=1 := by
  have sub : ((D^2:ℕ):ℤ) ∣ den g e^3-num g e^3 := by
    rw [cube_difference hg, Nat.cast_pow,pow_two]
    exact mul_dvd_mul (dv.trans (row_dvd g e.1)) (dv.trans (col_dvd g e.2))
  have eq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr sub
  unfold rect
  rw [div_pow,div_eq_one]
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val,Units.val_mul, roots_val,Int.cast_pow,Int.cast_mul,num,den] using eq

def squareChart (u : Grid U) (cube : ∀ e, rect u e^3=1) : Chart U :=
  chart (rect u (0,0)) (rect u (0,2)) (rect u (2,0)) (rect u (2,2))
    (cube _) (cube _) (cube _) (cube _)

local macro "comm_group" : tactic => `(tactic|
  (apply Additive.ofMul.injective
   simp only [ofMul_mul,ofMul_div,ofMul_inv,ofMul_pow,
     ofMul_one]
   abel))

theorem point_read (u : Grid U) (cube : ∀ e, rect u e^3=1) (e : Box) :
    (squareChart u cube).read (point e)=rect u e := by
  obtain ⟨i,j⟩ := e
  fin_cases i <;> fin_cases j <;> simp [squareChart,chart,word,point,axis,rect,lo,hi]
    <;> comm_group

noncomputable def physical {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g) :=
  squareChart (roots hg dv) (rect_cube hg dv)

theorem read_cross {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (e : Box) : ((physical hg dv).read (point e) : ZMod (D^2))*(den g e : ZMod (D^2))
       = (num g e : ZMod (D^2)) := by
  let u := roots hg dv
  have eq : rect u e*(u (lo e.1) (hi e.2)*u (hi e.1) (lo e.2)) =
      u (lo e.1) (lo e.2)*u (hi e.1) (hi e.2) := div_mul_cancel ..
  have H := congrArg (fun x : (ZMod (D^2))ˣ => (x : ZMod (D^2))) eq
  unfold physical
  rw [point_read]
  simpa only [u,Units.val_mul,roots_val,den,num,Int.cast_mul] using H

theorem ratio_fraction (g : Grid ℤ) (e : Box) :
    ratio g e.1 e.2=(num g e:ℚ)/(den g e:ℚ) := by
  unfold num den
  push_cast
  rfl

theorem product_range {g : Grid ℤ} (hg : g∈candidates) (i j k l : F) :
    g 0 0^2 ≤ g i j*g k l ∧ g i j*g k l ≤ g 2 2^2 := by
  have low (i j : F) : g 0 0 ≤ g i j :=
    ((hg.1.2.2.2.1 0).monotone (by omega)).trans ((hg.1.2.2.1 i).monotone (by omega))
  rw [pow_two,pow_two]
  exact ⟨mul_le_mul (low i j) (low k l) (hg.1.2.1 0 0).le (hg.1.2.1 i j).le,
    mul_le_mul (root_range hg i j).2 (root_range hg k l).2 (hg.1.2.1 k l).le (hg.1.2.1 2 2).le⟩

theorem num_lt {g : Grid ℤ} (hg : g∈candidates) (e : Box) : num g e < den g e := by
  have r := (WholeSquareMixedCubicBand.ratio_range hg e.1 e.2).2
  rw [ratio_fraction] at r
  have p : 0<den g e := mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)
  exact_mod_cast (div_lt_one (by exact_mod_cast p)).mp r

theorem collision_bound {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (inj : Function.Injective (fun e : Box => ratio g e.1 e.2))
    (collision : ¬ Separate (physical hg dv)) : (D:ℤ)^2 ≤ g 2 2^4-g 0 0^4 := by
  classical
  let T := physical hg dv
  let Z := g 2 2
  let m := g 0 0
  have n (e : Box) : m^2 ≤ num g e ∧ num g e ≤ Z^2 := product_range hg .. 
  have b (e : Box) : m^2 ≤ den g e ∧ den g e ≤ Z^2 := product_range hg ..
  have limits {x y : ℤ} (xlim : m^2 ≤ x ∧ x ≤ Z^2) (ylim : m^2 ≤ y ∧ y ≤ Z^2) :
      m^4 ≤ x*y ∧ x*y ≤ Z^4 := by
    have xp := (sq_nonneg m).trans xlim.1
    have yp := (sq_nonneg m).trans ylim.1
    rw [show m^4=m^2*m^2 by ring,show Z^4=Z^2*Z^2 by ring]
    exact ⟨mul_le_mul xlim.1 ylim.1 (sq_nonneg _) xp,mul_le_mul xlim.2 ylim.2 yp (sq_nonneg _)⟩
  have bound {x y : ℤ} (A : m^4 ≤ x ∧ x ≤ Z^4) (B : m^4 ≤ y ∧ y ≤ Z^4)
      (ne : x≠y) (eq : (x:ZMod (D^2))=(y:ZMod (D^2))) : (D:ℤ)^2 ≤ Z^4-m^4 := by
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
    rw [Nat.cast_pow] at d
    rcases lt_or_gt_of_ne ne with xy|yx
    · have h := Int.le_of_dvd (sub_pos.mpr xy) d; omega
    · have h := Int.le_of_dvd (sub_pos.mpr yx) (show (D:ℤ)^2 ∣ x-y by simpa using dvd_neg.mpr d)
      omega
  have invbound (e f : Box) (eq : T.read (point e)*T.read (point f)=1) : (D:ℤ)^2 ≤ Z^4-m^4 := by
    have eq' := congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) eq
    simp only [Units.val_mul,Units.val_one] at eq'
    have h : ((num g e*num g f : ℤ):ZMod (D^2))=((den g e*den g f : ℤ):ZMod (D^2)) := by
      push_cast
      rw [←read_cross hg dv e,←read_cross hg dv f]
      change _ = _ at eq'
      calc
        _ = ((T.read (point e):ZMod (D^2))*(T.read (point f):ZMod (D^2)))*
            ((den g e:ZMod (D^2))*(den g f:ZMod (D^2))) := by dsimp only [T]; ring
        _ = _ := by rw [eq',one_mul]
    exact bound (limits (n e) (n f)) (limits (b e) (b f))
      ((mul_lt_mul_of_pos_right (num_lt hg e) (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)) |>.trans
        (mul_lt_mul_of_pos_left (num_lt hg f) (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)))) |>.ne) h
  by_contra fail
  apply collision
  refine ⟨?_,?_,fun e f eq => fail (invbound e f eq)⟩
  · intro e eq
    exact fail (invbound e e (by change T.read (point e)=1 at eq; rw [eq,one_mul]))
  · intro e f eq
    change (physical hg dv).read (point e)=(physical hg dv).read (point f) at eq
    by_contra ne
    have H : ((num g e*den g f:ℤ):ZMod (D^2))=((num g f*den g e:ℤ):ZMod (D^2)) := by
      push_cast
      rw [←read_cross hg dv e,←read_cross hg dv f,eq]
      ring
    have diff : num g e*den g f ≠ num g f*den g e := by
      intro A
      apply ne
      apply inj
      change ratio g e.1 e.2=ratio g f.1 f.2
      rw [ratio_fraction g e,ratio_fraction g f]
      apply (div_eq_div_iff (by exact_mod_cast (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)).ne' :
        (den g e:ℚ)≠0) (by exact_mod_cast (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)).ne' :
        (den g f:ℚ)≠0)).2
      exact_mod_cast A
    exact fail (bound (limits (n e) (b f)) (limits (n f) (b e)) diff H)

theorem large_separate {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (lg : g 2 2^2 ≤ gapGcd g) (big : g 2 2^4-g 0 0^4 < (D:ℤ)^2) :
    Separate (physical hg dv) := by
  by_contra h
  exact big.not_ge (collision_bound hg dv (WholeSquareRectangleDefectHeight.injective_of_large_gcd hg lg) h)

theorem full_separate {g : Grid ℤ} (hg : g∈candidates) (lg : g 2 2^2 ≤ gapGcd g) :
    ∃ (D : ℕ) (dv : (D:ℤ) ∣ gapGcd g), (D:ℤ)=gapGcd g ∧ Separate (physical hg dv) := by
  let D := (gapGcd g).natAbs
  have e : (D:ℤ)=gapGcd g := Int.natAbs_of_nonneg ((sq_nonneg _).trans lg)
  have dv : (D:ℤ) ∣ gapGcd g := e ▸ dvd_rfl
  refine ⟨D,dv,e,large_separate hg dv lg ?_⟩
  rw [e]
  have h := pow_le_pow_left₀ (sq_nonneg _) lg 2
  have p := pow_pos (hg.1.2.1 0 0) 4
  nlinarith only [h,p]

def evenA {R : Type} [Mul R] (u : Grid R) := u 0 0*u 1 1*u 2 2
def evenB {R : Type} [Mul R] (u : Grid R) := u 0 2*u 1 0*u 2 1
def evenC {R : Type} [Mul R] (u : Grid R) := u 2 0*u 0 1*u 1 2

theorem center_read (u : Grid U) (cube : ∀ e, rect u e^3=1) :
    (squareChart u cube).read center * evenA u^2 = evenB u*evenC u := by
  calc
    _ = evenB u*evenC u*(rect u (1,1))^3 := by
      change (rect u (0,0)^1*rect u (0,2)^2*rect u (2,0)^2*rect u (2,2)^1)*_ = _
      dsimp [evenA,evenB,evenC,rect,lo,hi]
      comm_group
    _ = _ := by rw [cube,mul_one]

theorem even_cubes (u : Grid U) (cube : ∀ e, rect u e^3=1) :
    evenA u^3=evenB u^3 ∧ evenA u^3=evenC u^3 := by
  have B : evenA u = evenB u*(rect u (2,2)*rect u (1,0)) := by
    change u 0 0*u 1 1*u 2 2 = u 0 2*u 1 0*u 2 1*
      ((u 0 0*u 1 1/(u 0 1*u 1 0))*(u 0 1*u 2 2/(u 0 2*u 2 1)))
    comm_group
  have C : evenA u = evenC u*(rect u (2,2)*rect u (0,1)) := by
    change u 0 0*u 1 1*u 2 2 = u 2 0*u 0 1*u 1 2*
      ((u 0 0*u 1 1/(u 0 1*u 1 0))*(u 1 0*u 2 2/(u 1 2*u 2 0)))
    comm_group
  exact ⟨by rw [B]; simp only [mul_pow,cube,mul_one],by rw [C]; simp only [mul_pow,cube,mul_one]⟩

theorem rotate_minors {a b c : U} (B : a^3=b^3) (C : a^3=c^3) (E : a^2=b*c) :
    b^2=a*c ∧ c^2=a*b := by
  have r (v w : U) (cube : a^3=v^3) (eq : a^2=v*w) : v^2=a*w := by
    apply mul_right_cancel (b:=v)
    calc
      v^2*v = a^3 := by simpa only [pow_succ] using cube.symm
      _ = a*(v*w) := by rw [←eq]; comm_group
      _ = _ := by ac_rfl
  exact ⟨r b c B E,r c b C (by rw [E,mul_comm])⟩

def hesse (a b c : ℤ) := a^3+b^3+c^3-3*a*b*c

theorem minor_square {M a b c : ℤ} (cp : IsCoprime M a) (A : M ∣ a^2-b*c)
    (B : M ∣ b^2-a*c) (C : M ∣ c^2-a*b) : M^2 ∣ hesse a b c := by
  apply (cp.pow_left (m:=2)).dvd_of_dvd_mul_left
  rw [show a*hesse a b c=(a^2-b*c)^2-(b^2-a*c)*(c^2-a*b) by unfold hesse; ring]
  exact dvd_sub (pow_dvd_pow_of_dvd A 2) (by simpa only [pow_two] using mul_dvd_mul B C)

theorem center_divisibility {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (k : (physical hg dv).read center=1) : (D:ℤ)^4 ∣ hesse (evenA g) (evenB g) (evenC g) := by
  let u := roots hg dv
  have H := center_read u (rect_cube hg dv)
  change (physical hg dv).read center*evenA u^2=_ at H
  rw [k,one_mul] at H
  obtain ⟨B,C⟩ := even_cubes u (rect_cube hg dv)
  obtain ⟨R,S⟩ := rotate_minors B C H
  have lift {x y : ℤ} (e : (x:ZMod (D^2))=(y:ZMod (D^2))) : (D:ℤ)^2 ∣ x-y := by
    simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm
  have cp := ((root_coprime hg dv 0 0).mul_left (root_coprime hg dv 1 1)).mul_left
    (root_coprime hg dv 2 2)
  rw [show (D:ℤ)^4=((D:ℤ)^2)^2 by ring]
  apply minor_square (cp.symm.pow_left (m:=2))
  all_goals
    apply lift
    push_cast [evenA,evenB,evenC]
    first
    | simpa only [u,evenA,evenB,evenC, Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) H
    | simpa only [u,evenA,evenB,evenC, Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) R
    | simpa only [u,evenA,evenB,evenC, Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) S

theorem hesse_spread {a b c z : ℤ} (ap : 0<a) (ab : a<b) (ac : a<c)
    (bz : b≤z) (cz : c≤z) : 0<hesse a b c ∧ hesse a b c≤(a+b+c)*(z-a)^2 := by
  have sum : 0<a+b+c := by omega
  have tri : (b-a)^2+(c-a)^2-(b-a)*(c-a) ≤ (z-a)^2 := by
    rcases le_total b c with bc|cb
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr bc),
        sq_le_sq' (show -(z-a)≤c-a by omega) (by omega : c-a≤z-a)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr cb),
        sq_le_sq' (show -(z-a)≤b-a by omega) (by omega : b-a≤z-a)]
  have fac : hesse a b c=(a+b+c)*((b-a)^2+(c-a)^2-(b-a)*(c-a)) := by unfold hesse; ring
  rw [fac]
  exact ⟨mul_pos sum (by nlinarith only [sq_pos_of_pos (sub_pos.mpr ab),sq_nonneg (c-a),sq_nonneg (c-b)]),
    mul_le_mul_of_nonneg_left tri sum.le⟩

theorem hesse_height {g : Grid ℤ} (hg : g∈candidates) :
    0<hesse (evenA g) (evenB g) (evenC g) ∧
    hesse (evenA g) (evenB g) (evenC g) ≤ (evenA g+evenB g+evenC g)*(WholeSquareCyclicGrowth.z g-evenA g)^2 ∧
    hesse (evenA g) (evenB g) (evenC g) < 3*g 2 2^9 := by
  obtain ⟨ap,ax,_,xb,_,xc,_,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have b : WholeSquareCyclicGrowth.b g=evenB g := rfl
  have c : WholeSquareCyclicGrowth.c g=evenC g := rfl
  have a : WholeSquareCyclicGrowth.a g=evenA g := rfl
  rw [b] at xb bz
  rw [c] at xc cz
  rw [a] at ap ax
  obtain ⟨hp,hs⟩ := hesse_spread ap (ax.trans xb) (ax.trans xc) bz.le cz.le
  refine ⟨hp,hs,?_⟩
  have U (i j k l m n : F) : g i j*g k l*g m n ≤ g 2 2^3 := by
    rw [pow_succ]
    exact mul_le_mul (product_range hg i j k l).2 (root_range hg m n).2 (hg.1.2.1 m n).le (sq_nonneg _)
  have uc (q : ℤ) (small : q ≤ g 2 2^3) : q^3 ≤ g 2 2^9 := by
    simpa only [←pow_mul] using (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small
  have p := mul_pos (mul_pos ap (ap.trans (ax.trans xb))) (ap.trans (ax.trans xc))
  unfold hesse
  nlinarith only [uc (evenA g) (U 0 0 1 1 2 2),uc (evenB g) (U 0 2 1 0 2 1),
    uc (evenC g) (U 2 0 0 1 1 2),p]

theorem center_height {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g)
    (k : (physical hg dv).read center=1) :
    (D:ℤ)^4 ≤ (evenA g+evenB g+evenC g)*(WholeSquareCyclicGrowth.z g-evenA g)^2 ∧
    (D:ℤ)^4 < 3*g 2 2^9 := by
  obtain ⟨p,s,z⟩ := hesse_height hg
  have lower := Int.le_of_dvd p (center_divisibility hg dv k)
  exact ⟨lower.trans s,lower.trans_lt z⟩

abbrev S := F × F × F
def slice (s : S) : V := (0,s)
def project (v : V) : S := (v.2.1+v.1,v.2.2.1+v.1,v.2.2.2-v.1)

theorem slice_table : (∀ s t : S, slice s-slice t≠center ∧ slice s-slice t≠ -center) ∧
    (∀ v, v-slice (project v)=0 ∨ v-slice (project v)=center ∨ v-slice (project v)= -center) := by
  decide +kernel

theorem image_card [DecidableEq U] (T : Chart U) (s : Separate T) :
    (Finset.univ.image T.read).card = if T.read center=1 then 27 else 81 := by
  classical
  by_cases k : T.read center=1
  · rw [if_pos k]
    have inj : Function.Injective (fun w : S => T.read (slice w)) := by
      intro v w e
      have z : T.read (slice v-slice w)=1 := by rw [read_sub]; change T.read (slice v)=T.read (slice w) at e; simp [e]
      rcases kernel_subset T s z with h|h|h
      · exact congrArg Prod.snd (sub_eq_zero.mp h)
      · exact ((slice_table.1 v w).1 h).elim
      · exact ((slice_table.1 v w).2 h).elim
    have all : Finset.univ.image T.read=Finset.univ.image (fun w : S => T.read (slice w)) := by
      ext y
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨v,rfl⟩
        refine ⟨project v,?_⟩
        have h : T.read (v-slice (project v))=1 := by
          rcases slice_table.2 v with z|z|z
          · rw [z,T.zero]
          · rw [z,k]
          · rw [z,read_neg,k,inv_one]
        exact ((div_eq_one.mp ((read_sub T ..).symm.trans h))).symm
      · rintro ⟨v,rfl⟩; exact ⟨slice v,rfl⟩
    rw [all,Finset.card_image_of_injective _ inj]
    decide
  · rw [if_neg k]
    rcases rank_alternatives T s with inj|ker
    · rw [Finset.card_image_of_injective _ inj]; decide
    · exact (k ((ker center).2 (Or.inr (Or.inl rfl)))).elim

theorem cube_read_all (T : Chart U) (v : V) : T.read v^3=1 := by
  have h : ∀ w : V, w+w+w=0 := by decide
  rw [show T.read v^3=T.read (v+v+v) by rw [T.add,T.add]; comm_group,h,T.zero]

theorem center_lift_minimum (v : Fin 9 → ℤ) (bal : ∑ i, v i=0)
    (mod3 : ∀ i, v i%3=1) : 12 ≤ ∑ i, |v i| := by
  have cell (i : Fin 9) : 4-v i ≤ 3*|v i| := by
    have h := mod3 i
    rcases le_total 0 (v i) with e|e
    · rw [abs_of_nonneg e]; omega
    · rw [abs_of_nonpos e]; omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cell i)
  rw [Finset.sum_sub_distrib,bal,←Finset.mul_sum] at sum
  norm_num at sum
  omega

def vand (a b c : ℤ) := (a-b)*(a-c)*(b-c)

theorem vand_minor {N a b c : ℤ} (ab : N ∣ a^3-b^3) (ac : N ∣ a^3-c^3) :
    N ∣ vand a b c*(a^2-b*c) := by
  rw [show vand a b c*(a^2-b*c)=(a^3-c^3)*(b*(a-b))-(a^3-b^3)*(c*(a-c)) by unfold vand; ring]
  exact dvd_sub (ac.mul_right _) (ab.mul_right _)

theorem vand_trace {N a b c : ℤ} (ab : N ∣ a^3-b^3) (ac : N ∣ a^3-c^3) :
    N ∣ vand a b c*(a+b+c) := by
  rw [show vand a b c*(a+b+c)=(a^3-b^3)*(a-c)-(a^3-c^3)*(a-b) by unfold vand; ring]
  exact dvd_sub (ab.mul_right _) (ac.mul_right _)

theorem cancel_credit {N V x : ℤ} (h : N ∣ V*x) : N ∣ (Int.gcd N V:ℤ)*x := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm N,mul_right_comm V]
  exact dvd_add (dvd_mul_right .. |>.mul_right _) (h.mul_right _)

theorem weighted_minors {N t a b c : ℤ} (cp : IsCoprime N a)
    (A : N ∣ t*(a^2-b*c)) (B : N ∣ t*(b^2-a*c)) (C : N ∣ t*(c^2-a*b)) :
    N^2 ∣ t^2*hesse a b c := by
  apply (cp.pow_left (m:=2)).dvd_of_dvd_mul_left
  rw [show a*(t^2*hesse a b c)=(t*(a^2-b*c))^2-(t*(b^2-a*c))*(t*(c^2-a*b)) by unfold hesse; ring]
  exact dvd_sub (pow_dvd_pow_of_dvd A 2) (by simpa only [pow_two] using mul_dvd_mul B C)

theorem vand_divisibility {N a b c : ℤ} (cp : IsCoprime N a)
    (ab : N ∣ a^3-b^3) (ac : N ∣ a^3-c^3) :
    let t : ℤ := Int.gcd N (vand a b c)
    N ∣ t*(a+b+c) ∧ N^2 ∣ t^2*hesse a b c := by
  dsimp only
  have bc : N ∣ b^3-c^3 := by rw [show b^3-c^3=(a^3-c^3)-(a^3-b^3) by ring]; exact dvd_sub ac ab
  have ba : N ∣ b^3-a^3 := by simpa using dvd_neg.mpr ab
  have ca : N ∣ c^3-a^3 := by simpa using dvd_neg.mpr ac
  have cb : N ∣ c^3-b^3 := by simpa using dvd_neg.mpr bc
  refine ⟨cancel_credit (vand_trace ab ac),weighted_minors cp (cancel_credit (vand_minor ab ac)) ?_ ?_⟩
  · have h := vand_minor bc ba
    rw [show vand b c a=vand a b c by unfold vand; ring,mul_comm c a] at h
    exact cancel_credit h
  · have h := vand_minor ca cb
    rw [show vand c a b=vand a b c by unfold vand; ring] at h
    exact cancel_credit h

def credit (g : Grid ℤ) (D : ℕ) : ℤ := Int.gcd ((D:ℤ)^2) (vand (evenA g) (evenB g) (evenC g))

theorem global_divisibility {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g) :
    (D:ℤ)^2 ∣ credit g D*(evenA g+evenB g+evenC g) ∧
    (D:ℤ)^4 ∣ credit g D^2*hesse (evenA g) (evenB g) (evenC g) := by
  let u := roots hg dv
  obtain ⟨B,C⟩ := even_cubes u (rect_cube hg dv)
  have cp := ((root_coprime hg dv 0 0).mul_left (root_coprime hg dv 1 1)).mul_left
    (root_coprime hg dv 2 2)
  rw [show (D:ℤ)^4=((D:ℤ)^2)^2 by ring]
  apply vand_divisibility (cp.symm.pow_left (m:=2))
  all_goals
    apply (show ∀ x y : ℤ, (x:ZMod (D^2))=(y:ZMod (D^2)) → (D:ℤ)^2 ∣ x-y from
      fun x y e => by simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm)
    push_cast [evenA,evenB,evenC]
    first
    | simpa only [u,evenA,evenB,evenC,Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) B
    | simpa only [u,evenA,evenB,evenC,Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) C

def oddX {R : Type} [Mul R] (u : Grid R) := u 0 1*u 1 0*u 2 2
def oddY {R : Type} [Mul R] (u : Grid R) := u 0 0*u 1 2*u 2 1
def oddZ {R : Type} [Mul R] (u : Grid R) := u 0 2*u 1 1*u 2 0

theorem odd_cubes (u : Grid U) (cube : ∀ e, rect u e^3=1) :
    oddX u^3=oddY u^3 ∧ oddX u^3=oddZ u^3 := by
  have x : evenA u=oddX u*rect u (2,2) := by dsimp [evenA,oddX,rect,lo,hi]; comm_group
  have y : evenA u=oddY u*rect u (0,0) := by dsimp [evenA,oddY,rect,lo,hi]; comm_group
  have z : evenA u=oddZ u*rect u (1,1) := by dsimp [evenA,oddZ,rect,lo,hi]; comm_group
  have X : evenA u^3=oddX u^3 := by rw [x,mul_pow,cube,mul_one]
  have Y : evenA u^3=oddY u^3 := by rw [y,mul_pow,cube,mul_one]
  have Z : evenA u^3=oddZ u^3 := by rw [z,mul_pow,cube,mul_one]
  exact ⟨X.symm.trans Y,X.symm.trans Z⟩

theorem parity_hesse {g : Grid ℤ} (hg : g∈candidates) :
    hesse (oddX g) (oddY g) (oddZ g)=hesse (evenA g) (evenB g) (evenC g) := by
  have cube := WholeSquareCyclicGrowth.cube_balance hg.1
  change evenA g^3+evenB g^3+evenC g^3=oddX g^3+oddY g^3+oddZ g^3 at cube
  have prod : oddX g*oddY g*oddZ g=evenA g*evenB g*evenC g := by
    unfold oddX oddY oddZ evenA evenB evenC
    ac_rfl
  unfold hesse
  linear_combination -cube - 3*prod

def oddCredit (g : Grid ℤ) (D : ℕ) : ℤ := Int.gcd ((D:ℤ)^2) (vand (oddX g) (oddY g) (oddZ g))

theorem odd_divisibility {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g) :
    (D:ℤ)^2 ∣ oddCredit g D*(oddX g+oddY g+oddZ g) ∧
    (D:ℤ)^4 ∣ oddCredit g D^2*hesse (evenA g) (evenB g) (evenC g) := by
  rw [←parity_hesse hg]
  let u := roots hg dv
  obtain ⟨B,C⟩ := odd_cubes u (rect_cube hg dv)
  have cp := ((root_coprime hg dv 0 1).mul_left (root_coprime hg dv 1 0)).mul_left
    (root_coprime hg dv 2 2)
  rw [show (D:ℤ)^4=((D:ℤ)^2)^2 by ring]
  apply vand_divisibility (cp.symm.pow_left (m:=2))
  all_goals
    apply (show ∀ x y : ℤ, (x:ZMod (D^2))=(y:ZMod (D^2)) → (D:ℤ)^2 ∣ x-y from
      fun x y e => by simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm)
    push_cast [oddX,oddY,oddZ]
    first
    | simpa only [u,oddX,oddY,oddZ,Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) B
    | simpa only [u,oddX,oddY,oddZ,Units.val_pow_eq_pow_val,Units.val_mul,roots_val] using
        congrArg (fun x : (ZMod (D^2))ˣ => (x:ZMod (D^2))) C

theorem joint_divisibility {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dv : (D:ℤ) ∣ gapGcd g) :
    (D:ℤ)^4 ∣ (Int.gcd (credit g D) (oddCredit g D):ℤ)^2*hesse (evenA g) (evenB g) (evenC g) := by
  have e := (global_divisibility hg dv).2
  have o := (odd_divisibility hg dv).2
  apply Int.natAbs_dvd_natAbs.mp
  have E := Int.natAbs_dvd_natAbs.mpr e
  have O := Int.natAbs_dvd_natAbs.mpr o
  simp only [Int.natAbs_mul,Int.natAbs_pow] at E O
  have H := Nat.dvd_gcd E O
  rw [Nat.gcd_mul_right,Nat.pow_gcd_pow] at H
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.gcd,Nat.mul_comm] using H

theorem triple_bounds {g : Grid ℤ} (hg : g∈candidates) (i j k l m n : F) :
    0<g i j*g k l*g m n ∧ g i j*g k l*g m n≤g 2 2^3 := by
  rw [pow_succ]
  exact ⟨mul_pos (mul_pos (hg.1.2.1 i j) (hg.1.2.1 k l)) (hg.1.2.1 m n),
    mul_le_mul (product_range hg i j k l).2 (root_range hg m n).2 (hg.1.2.1 m n).le (sq_nonneg _)⟩

theorem joint_height {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dp : 0<D) (dv : (D:ℤ) ∣ gapGcd g) :
    let j : ℤ := Int.gcd (credit g D) (oddCredit g D)
    (D:ℤ)^4 ≤ j^2*hesse (evenA g) (evenB g) (evenC g) ∧ (D:ℤ)^4 < 3*j^2*g 2 2^9 := by
  dsimp only
  have pos : 0<credit g D := by
    unfold credit
    have d : (D:ℤ)≠0 := by exact_mod_cast dp.ne'
    exact_mod_cast Nat.gcd_pos_of_pos_left (vand (evenA g) (evenB g) (evenC g)).natAbs
      (Int.natAbs_pos.mpr (pow_ne_zero 2 d))
  have j : 0<(Int.gcd (credit g D) (oddCredit g D):ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left (oddCredit g D).natAbs (Int.natAbs_pos.mpr pos.ne')
  obtain ⟨hp,_,hz⟩ := hesse_height hg
  have low := Int.le_of_dvd (mul_pos (sq_pos_of_pos j) hp) (joint_divisibility hg dv)
  exact ⟨low,by simpa only [mul_assoc,mul_left_comm,mul_comm] using
    low.trans_lt (mul_lt_mul_of_pos_left hz (sq_pos_of_pos j))⟩

theorem trace_floor {g : Grid ℤ} (hg : g∈candidates) {D : ℕ} (dp : 0<D) (dv : (D:ℤ) ∣ gapGcd g)
    (big : g 2 2^2≤(D:ℤ)) : g 2 2≤3*credit g D ∧ g 2 2≤3*oddCredit g D := by
  have bound {t a b c : ℤ} (tp : 0<t) (A : 0<a ∧ a≤g 2 2^3) (B : 0<b ∧ b≤g 2 2^3)
      (C : 0<c ∧ c≤g 2 2^3) (dvd : (D:ℤ)^2 ∣ t*(a+b+c)) : g 2 2≤3*t := by
    have low := Int.le_of_dvd (mul_pos tp (by linarith only [A.1,B.1,C.1])) dvd
    have high := mul_le_mul_of_nonneg_left (show a+b+c≤3*g 2 2^3 by linarith only [A.2,B.2,C.2]) tp.le
    have sq := pow_le_pow_left₀ (sq_nonneg _) big 2
    apply (mul_le_mul_iff_left₀ (pow_pos (hg.1.2.1 2 2) 3)).mp
    nlinarith only [low,high,sq]
  have tp (V : ℤ) : 0<(Int.gcd ((D:ℤ)^2) V:ℤ) := by
    have dp' : (D:ℤ)≠0 := by exact_mod_cast dp.ne'
    exact_mod_cast Nat.gcd_pos_of_pos_left V.natAbs (Int.natAbs_pos.mpr (pow_ne_zero 2 dp'))
  exact ⟨bound (tp _) (triple_bounds hg 0 0 1 1 2 2) (triple_bounds hg 0 2 1 0 2 1)
      (triple_bounds hg 2 0 0 1 1 2) (global_divisibility hg dv).1,
    bound (tp _) (triple_bounds hg 0 1 1 0 2 2) (triple_bounds hg 0 0 1 2 2 1)
      (triple_bounds hg 0 2 1 1 2 0) (odd_divisibility hg dv).1⟩

theorem center_lift_witness :
    let v : Fin 9 → ℤ := ![-2,1,1,1,-2,1,1,1,-2]
    (∀ i, v i%3=1) ∧ (∑ i, v i)=0 ∧ (∑ i, |v i|)=12 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem quotient_models :
    (∀ v w : V, project (v+w)=project v+project w) ∧
    (∀ v, project v=0 ↔ v=0 ∨ v=center ∨ v= -center) ∧
    (∀ e, project (point e) ≠ 0) ∧
    (∀ e f, project (point e)=project (point f) → e=f) ∧
    (∀ e f, project (point e)+project (point f)≠0) ∧
    (∀ e, point e≠0) ∧ (∀ e f, point e=point f → e=f) ∧ (∀ e f, point e+point f≠0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem large_grid_alternatives {g : Grid ℤ} (hg : g∈candidates) (lg : g 2 2^2≤gapGcd g) :
    ∃ (D : ℕ) (dv : (D:ℤ) ∣ gapGcd g), (D:ℤ)=gapGcd g ∧
      (Function.Injective (physical hg dv).read ∨
        ((∀ v, (physical hg dv).read v=1 ↔ v=0 ∨ v=center ∨ v= -center) ∧
          (gapGcd g)^4<3*g 2 2^9)) ∧
      g 2 2≤3*credit g D ∧ g 2 2≤3*oddCredit g D := by
  obtain ⟨D,dv,e,s⟩ := full_separate hg lg
  have dp : 0<(D:ℤ) := (sq_pos_of_pos (hg.1.2.1 2 2)).trans_le (lg.trans_eq e.symm)
  refine ⟨D,dv,e,?_,trace_floor hg (by exact_mod_cast dp) dv (lg.trans_eq e.symm)⟩
  rcases rank_alternatives _ s with inj|ker
  · exact Or.inl inj
  · refine Or.inr ⟨ker,?_⟩
    rw [←e]
    exact (center_height hg dv ((ker center).2 (Or.inr (Or.inl rfl)))).2

theorem vand_nonzero {g : Grid ℤ} (hg : g∈candidates) (lg : g 2 2^2≤gapGcd g) :
    vand (evenA g) (evenB g) (evenC g) ≠ 0 ∧ vand (oddX g) (oddY g) (oddZ g) ≠ 0 := by
  have inj := WholeSquareRectangleDefectHeight.injective_of_large_gcd hg lg
  have r (i j : F) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have untie {e f : Box} (ne : e≠f)
      (cross : num g e*den g f=num g f*den g e) : False := by
    apply ne
    apply inj
    change ratio g e.1 e.2=ratio g f.1 f.2
    rw [ratio_fraction g e,ratio_fraction g f]
    apply (div_eq_div_iff (by unfold den; push_cast; exact mul_ne_zero (r _ _) (r _ _))
      (by unfold den; push_cast; exact mul_ne_zero (r _ _) (r _ _))).2
    exact_mod_cast cross
  have bc : evenB g ≠ evenC g := by
    intro eq
    apply untie (e:=(2,0)) (f:=(0,2)) (by decide)
    dsimp [evenB,evenC] at eq
    dsimp [num,den,hi,lo]
    linear_combination -(g 1 1)*eq
  have xy : oddX g ≠ oddY g := by
    intro eq
    apply untie (e:=(2,2)) (f:=(0,0)) (by decide)
    dsimp [oddX,oddY] at eq
    dsimp [num,den,hi,lo]
    linear_combination -(g 1 1)*eq
  obtain ⟨_,ax,ay,xb,yb,xc,_,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  unfold vand
  exact ⟨mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ax.trans xb).ne) (sub_ne_zero.mpr (ax.trans xc).ne))
    (sub_ne_zero.mpr bc),mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr (xb.trans bz).ne))
    (sub_ne_zero.mpr (yb.trans bz).ne)⟩


#print axioms center_table
#print axioms digit_add
#print axioms read_neg
#print axioms read_sub
#print axioms kernel_subset
#print axioms rank_alternatives
#print axioms root_range
#print axioms row_dvd
#print axioms col_dvd
#print axioms offsets
#print axioms root_coprime
#print axioms root_unit
#print axioms roots_val
#print axioms cube_difference
#print axioms rect_cube
#print axioms point_read
#print axioms read_cross
#print axioms ratio_fraction
#print axioms product_range
#print axioms num_lt
#print axioms collision_bound
#print axioms large_separate
#print axioms full_separate
#print axioms center_read
#print axioms even_cubes
#print axioms rotate_minors
#print axioms minor_square
#print axioms center_divisibility
#print axioms hesse_spread
#print axioms hesse_height
#print axioms center_height
#print axioms slice_table
#print axioms image_card
#print axioms cube_read_all
#print axioms center_lift_minimum
#print axioms vand_minor
#print axioms vand_trace
#print axioms cancel_credit
#print axioms weighted_minors
#print axioms vand_divisibility
#print axioms global_divisibility
#print axioms odd_cubes
#print axioms parity_hesse
#print axioms odd_divisibility
#print axioms joint_divisibility
#print axioms triple_bounds
#print axioms joint_height
#print axioms trace_floor
#print axioms center_lift_witness
#print axioms quotient_models
#print axioms large_grid_alternatives
#print axioms vand_nonzero
end OMA.SemiMagicCubes.WholeSquareRectanglePhaseProjective

