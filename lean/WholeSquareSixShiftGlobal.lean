import WholeSquareSixShiftClassification

/-! The incidence of a good prime among the nine shifted rectangle classes. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftGlobal
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSixShiftShared
open WholeSquareMixedCubicBand (lo hi ratio ratio_mul)
open WholeSquareParityRectangleShift (ShiftRep)
open WholeSquareSixShiftClassification (digit HasMinor six_independent_pairs)
abbrev I := Fin 3
abbrev Cell := I × I

def detRelation {K : Type*} [CommRing K] (x y z t : K) :=
  (1-x)*(1-t)*y*z=(1-y)*(1-z)

/-- The four short rectangle products satisfy the normalized determinant of
the additive matrix of cubes. Both long rows and columns are reconstructed
from these four entries. -/
theorem rectangle_relation {g : Grid ℤ} (hg : g∈candidates) :
    detRelation ((ratio g 2 2)^3) ((ratio g 2 0)^3) ((ratio g 0 2)^3) ((ratio g 0 0)^3) := by
  let v (i j : I) := (g i j:ℚ)^3
  have cube (i j : I) : (ratio g i j)^3 =
      v (lo i) (lo j)*v (hi i) (hi j)/(v (lo i) (hi j)*v (hi i) (lo j)) := by
    change ((_ * _ : ℚ)/(_*_))^3=_
    rw [div_pow,mul_pow,mul_pow]
  have pos (i j : I) : v i j≠0 := pow_ne_zero 3 (by exact_mod_cast (hg.1.2.1 i j).ne')
  have add (i j : I) : v i j=v i 0+v 0 j-v 0 0 := by
    have e : v i j+v 0 0=v i 0+v 0 j := by dsimp [v]; exact_mod_cast hg.1.2.2.2.2 i j
    linarith
  rw [cube,cube,cube,cube]
  unfold detRelation
  change (1-v 0 0*v 1 1/(v 0 1*v 1 0))*(1-v 1 1*v 2 2/(v 1 2*v 2 1))*
    (v 0 1*v 1 2/(v 0 2*v 1 1))*(v 1 0*v 2 1/(v 1 1*v 2 0))=_
  change _=(1-v 0 1*v 1 2/(v 0 2*v 1 1))*(1-v 1 0*v 2 1/(v 1 1*v 2 0))
  field_simp [pos]
  rw [add 1 1,add 1 2,add 2 1,add 2 2]; ring

def N (x : ShiftRep) : ℕ := x.a^3
def D (x : ShiftRep) : ℕ := x.b^3

theorem cube_ratio (x : ShiftRep) : x.ratio^3=(N x:ℚ)/D x := by
  simp only [ShiftRep.ratio,N,D,div_pow,Nat.cast_pow]

def Line {K : Type*} [CommSemiring K] (A B : I → K) :=
  A 0*A 2*B 1=B 0*B 2*A 1

def Flat {K : Type} [CommRing K] (A B : Grid K) :=
  (B 2 2-A 2 2)*(B 0 0-A 0 0)*A 2 0*A 0 2=
    (B 2 0-A 2 0)*(B 0 2-A 0 2)*B 2 2*B 0 0

theorem integral_relations {g : Grid ℤ} (hg : g∈candidates) :
    let A i j := (N (cells hg i j):ℤ)
    let B i j := (D (cells hg i j):ℤ)
    (∀ i, Line (A i) (B i)) ∧ (∀ j, Line (fun i => A i j) (fun i => B i j)) ∧ Flat A B := by
  dsimp only
  have row {u : Grid ℤ} (hu : u∈candidates) (i : I) :
      Line (fun j => (N (cells hu i j):ℤ)) (fun j => (D (cells hu i j):ℤ)) := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)^3) (row_product hu i)
    unfold Line; simp only [N,D,Nat.cast_pow,Nat.cast_mul,mul_pow] at *
    linear_combination eq
  refine ⟨row hg,fun j => ?_,?_⟩
  · have eq := row (transposed hg) j
    simpa only [Line,cells_transpose hg] using eq
  · have eq := rectangle_relation hg
    have rd (i j : I) : ratio g i j ^ 3=(N (cells hg i j):ℚ)/D (cells hg i j) :=
      (congrArg (·^3) (rep_ratio ..)).symm.trans (cube_ratio _)
    rw [rd,rd,rd,rd] at eq
    dsimp only [detRelation] at eq
    have nz (i j : I) : (D (cells hg i j):ℚ)≠0 := by
      exact_mod_cast pow_ne_zero 3 (cells hg i j).b_pos.ne'
    field_simp [nz] at eq
    unfold Flat
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    linear_combination eq

/-- Two specified admissible points on a multiplicative line determine the
third, even when its original reduced denominator might have vanished. -/
theorem complete_line {K : Type*} [Field K] (A B v : I → K) (m : I)
    (prim : ∀ i, B i=0 → A i≠0) (prod : Line A B) (vp : v 0*v 2=v 1)
    (vn : ∀ i, v i≠0) (known : ∀ i, i≠m → A i=v i*B i ∧ B i≠0) :
    ∀ i, A i=v i*B i ∧ B i≠0 := by
  intro i
  by_cases ne : i≠m
  · exact known i ne
  have same := not_ne_iff.mp ne
  subst i
  have enough (e : A m=v m*B m) : A m=v m*B m ∧ B m≠0 :=
    ⟨e,fun z => prim m z (by rw [e,z,mul_zero])⟩
  apply enough
  unfold Line at prod
  fin_cases m
  · change A 0=v 0*B 0
    obtain ⟨e1,b1⟩ := known 1 (by decide)
    obtain ⟨e2,b2⟩ := known 2 (by decide)
    rw [e1,e2,←vp] at prod
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (vn 2) b2) b1)
    linear_combination prod
  · change A 1=v 1*B 1
    obtain ⟨e0,b0⟩ := known 0 (by decide)
    obtain ⟨e2,b2⟩ := known 2 (by decide)
    rw [e0,e2] at prod
    apply mul_right_cancel₀ (mul_ne_zero b0 b2)
    linear_combination -prod+B 0*B 1*B 2*vp
  · change A 2=v 2*B 2
    obtain ⟨e0,b0⟩ := known 0 (by decide)
    obtain ⟨e1,b1⟩ := known 1 (by decide)
    rw [e0,e1,←vp] at prod
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (vn 0) b0) b1)
    linear_combination prod

noncomputable def mask {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) : Finset Cell :=
  Finset.univ.filter fun ij => p∣(cells hg ij.1 ij.2).d

def firstRow (m : I) : I := if m=1 then 0 else 1
def key (m a b i : I) := if i=firstRow m then a else b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem five_positions : ∀ s : Finset Cell, 5 ≤ s.card → (∀ i, ¬∀ j, (i,j)∈s) →
    ∃ m a b j : I, (m,j)∈s ∧ ∀ i, i≠m → ∀ k, k≠key m a b i → (i,k)∈s := by
  decide +kernel

/-- In a row with two hits the short missing entry is 1 and the long missing
entry is 4. All entries use the residue of the cubed cross ratio. -/
def rowVal (a j : I) : ℤ := if j=a then (if j=1 then 4 else 1) else -2

def template (m a b i j : I) : ℤ :=
  let u := rowVal a j
  let v := rowVal b j
  if m=1 then (if i=1 then 4*u*v else if i=0 then 4*u else 4*v)
  else if i=1 then 4*u else if i=m then 4*u/v else 4*v

def detNum (C : Grid ℤ) := (4-C 2 2)*(4-C 0 0)*C 2 0*C 0 2-16*(4-C 2 0)*(4-C 0 2)

theorem table_lines : ∀ m a b : I,
    (∀ i j, template m a b i j ∣ (2:ℤ)^6) ∧
    (∀ i j, i≠m → j≠key m a b i → template m a b i j= -8) ∧
    (∀ i, i≠m → template m a b i 0*template m a b i 2=4*template m a b i 1) ∧
    (∀ j, template m a b 0 j*template m a b 2 j=4*template m a b 1 j) := by
  decide +kernel

theorem table_certificate : ∀ m a b j : I,
    (detNum (template m a b)).natAbs.gcd (template m a b m j+8).natAbs ∣ 4608 := by
  decide +kernel


noncomputable def numMod (p : ℕ) {g : Grid ℤ} (hg : g∈candidates) (i j : I) := (N (cells hg i j):ZMod p)
noncomputable def denMod (p : ℕ) {g : Grid ℤ} (hg : g∈candidates) (i j : I) := (D (cells hg i j):ZMod p)

theorem residues {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    let A := numMod p hg
    let B := denMod p hg
    (∀ i j, B i j=0 → A i j≠0) ∧
    (∀ i j, (i,j)∈mask hg p → A i j= -2*B i j ∧ B i j≠0) ∧
    (∀ i, Line (A i) (B i)) ∧ (∀ j, Line (fun i => A i j) (fun i => B i j)) ∧ Flat A B := by
  let : Fact p.Prime := ⟨hp⟩
  let A (i j : I) := (N (cells hg i j):ZMod p)
  let B (i j : I) := (D (cells hg i j):ZMod p)
  have prim (i j : I) (z : B i j=0) : A i j≠0 := by
    intro h
    apply (cells hg i j).no_common hp
    · exact hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff ..).mp h)
    · exact hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff ..).mp z)
  have mem (i j : I) : (i,j)∈mask hg p ↔ p∣(cells hg i j).d := by simp [mask]
  have hit {i j : I} (h : (i,j)∈mask hg p) : A i j= -2*B i j ∧ B i j≠0 := by
    have d := (mem i j).mp h
    have e := (cells hg i j).reduction p
    have eq : A i j= -2*B i j := by
      rw [(ZMod.natCast_eq_zero_iff ..).mpr d,zero_mul] at e
      dsimp [A,B,N,D]; push_cast; linear_combination e
    exact ⟨eq,fun z => prim i j z (by rw [eq,z,mul_zero])⟩
  obtain ⟨r,c,f⟩ := integral_relations hg
  have row (i : I) : Line (A i) (B i) := by
    simpa only [Line,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) (r i)
  have col (j : I) : Line (fun i => A i j) (fun i => B i j) := by
    simpa only [Line,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) (c j)
  have flat : Flat A B := by
    simpa only [Flat,Int.cast_mul,Int.cast_sub,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) f
  exact ⟨prim,fun _ _ h => hit h,row,col,flat⟩

/-- A prime away from 6 divides at most four of the nine shifted classes. -/
theorem four_hits {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) (away : ¬p∣6) :
    (mask hg p).card≤4 := by
  let : Fact p.Prime := ⟨hp⟩
  let A := numMod p hg
  let B := denMod p hg
  have n2 : (2:ZMod p)≠0 := by
    intro z; apply away
    exact ((ZMod.natCast_eq_zero_iff 2 p).mp z).trans (by decide)
  have n4 : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero n2 n2
  obtain ⟨prim,hit',row,col,flat⟩ := residues hg hp
  have hit {i j : I} (h : (i,j)∈mask hg p) : A i j= -2*B i j ∧ B i j≠0 := hit' i j h
  have mem (i j : I) : (i,j)∈mask hg p ↔ p∣(cells hg i j).d := by simp [mask]
  by_contra! big
  obtain ⟨m,a,b,j,extra,hits⟩ := five_positions (mask hg p) big (fun i h => away
    (WholeSquareParityRectangleShift.band_prime_support _ _ _ (row_product hg i) hp
      ((mem i 2).mp (h 2)) ((mem i 0).mp (h 0)) ((mem i 1).mp (h 1))))
  let C := template m a b
  let v (i j : I) := (C i j:ZMod p)/4
  obtain ⟨power,mark,rr,cc⟩ := table_lines m a b
  have vn (i j : I) : v i j≠0 := by
    apply div_ne_zero _ n4
    intro z
    have pd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
    have d := pd.trans (power i j)
    have z2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d
    exact pow_ne_zero 6 n2 (by simpa only [Int.cast_pow,Int.cast_ofNat] using z2)
  have lin {x y z : ℤ} (h : x*y=4*z) :
      (x:ZMod p)/4*((y:ZMod p)/4)=(z:ZMod p)/4 := by
    field_simp [n4]
    simpa only [Int.cast_mul,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod p) h
  have known (i : I) (ne : i≠m) := complete_line (A i) (B i) (v i) (key m a b i) (prim i)
    (row i) (lin (rr i ne)) (vn i) (fun k nk => by
      have ⟨eq,unit⟩ := hit (hits i ne k nk)
      refine ⟨?_,unit⟩
      change A i k=(template m a b i k:ZMod p)/4*B i k
      rw [mark i k ne nk,eq]; push_cast; field_simp [n4]; ring)
  have allv (i k : I) := complete_line (fun z => A z k) (fun z => B z k) (fun z => v z k) m
    (fun z => prim z k) (col k) (lin (cc k)) (fun z => vn z k) (fun z h => known z h k) i
  have matchv (i k : I) : numMod p hg i k=v i k*denMod p hg i k := (allv i k).1
  unfold Flat at flat
  simp only [matchv] at flat
  have h0 : detRelation (v 2 2) (v 2 0) (v 0 2) (v 0 0) := by
    unfold detRelation
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (allv 2 2).2 (allv 2 0).2)
      (mul_ne_zero (allv 0 2).2 (allv 0 0).2))
    linear_combination flat
  change (1-(_ : ZMod p)/4)*(1-_/4)*(_/4)*(_/4)=(1-_/4)*(1-_/4) at h0
  field_simp [n4] at h0
  have dd : ((detNum C:ℤ):ZMod p)=0 := by dsimp [detNum]; push_cast; linear_combination h0
  have vv : v m j= -2 := mul_right_cancel₀ (allv m j).2 ((matchv m j).symm.trans (hit extra).1)
  have ee : ((C m j+8:ℤ):ZMod p)=0 := by
    dsimp [v] at vv; field_simp [n4] at vv; push_cast; linear_combination vv
  have goodDiv (n : ℤ) (z : (n:ZMod p)=0) : p∣n.natAbs :=
    Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
  have cap := (Nat.dvd_gcd (goodDiv _ dd) (goodDiv _ ee)).trans (table_certificate m a b j)
  apply away
  exact hp.dvd_of_dvd_pow (n:=9) (cap.trans (by decide : 4608∣6^9))


theorem three_nine (x : ShiftRep) (h : x.d=3) : (x.a:ZMod 9)=x.b := by
  have bn := x.den_unit Nat.prime_three (h ▸ (by decide : 3∣3))
  have red : (9:ZMod 27)*x.b≠0 := by
    intro z
    have d : 27∣9*x.b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact z)
    exact bn (by omega)
  have test : ∀ a b z : ZMod 27, 9*b≠0 → a^3+2*b^3=3*z^3 → 3*a=3*b := by decide +kernel
  have eq := test _ _ _ red (by simpa [h] using x.reduction 27)
  have m : (3*x.a : ℕ) ≡ 3*x.b [MOD 27] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact eq)
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (show x.a ≡ x.b [MOD 9] by dsimp [Nat.ModEq] at m ⊢; omega)

def tag (n : ℕ) : ZMod 9 := if n=3 then 1 else 7

theorem small_tag (x : ShiftRep) (menu : x.d=3 ∨ x.d=6) :
    (x.a:ZMod 9)=tag x.d*x.b ∧ IsUnit (x.b:ZMod 9) := by
  have db := x.den_unit Nat.prime_three (by rcases menu with h|h <;> simp [h])
  refine ⟨?_,?_⟩
  · rcases menu with h|h
    · simpa [tag,h] using three_nine x h
    · simpa [tag,h] using x.six_nine h
  · apply (ZMod.isUnit_iff_coprime ..).mpr
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr db).symm.pow_right 2

theorem small_line {c : I → ShiftRep} (line : ProductLine c) (small : ∀ j, (c j).d=3 ∨ (c j).d=6) :
    tag (c 0).d*tag (c 2).d=tag (c 1).d := by
  have e := congrArg (Nat.cast : ℕ → ZMod 9) line
  push_cast at e
  rw [(small_tag _ (small 0)).1,(small_tag _ (small 1)).1,(small_tag _ (small 2)).1] at e
  apply (((small_tag _ (small 0)).2.mul (small_tag _ (small 1)).2).mul (small_tag _ (small 2)).2).mul_left_cancel
  linear_combination e

theorem good_exists {g : Grid ℤ} (hg : g∈candidates) :
    ∃ p : ℕ, p.Prime ∧ ¬p∣6 ∧ (mask hg p).Nonempty := by
  classical
  by_contra! no
  have menu (i j : I) := (cells hg i j).small_menu (fun p hp d => by
    by_contra away
    exact (show (mask hg p).Nonempty from ⟨(i,j),by simpa [mask] using d⟩).ne_empty (no p hp away))
  let c := cells hg
  have row (i : I) := small_line (row_product hg i) (menu i)
  have col (j : I) : tag (c 0 j).d*tag (c 2 j).d=tag (c 1 j).d := by
    have r := small_line (row_product (transposed hg) j) (fun i => (cells_transpose hg i j).symm ▸ menu i j)
    simpa only [cells_transpose hg] using r
  have non (i : I) : ∃ j, (c i j).d=6 := by
    by_contra! h
    have only3 (j : I) : (c i j).d=3 := (menu i j).resolve_right (h j)
    apply (WholeSquareSixShiftClassification.six_unequal_supports hg).1 i
    intro p hp
    change (p∣(c i 2).d ↔ p∣(c i 0).d) ∧ (p∣(c i 0).d ↔ p∣(c i 1).d)
    simp only [only3,iff_self,and_self]
  let bits : Grid Bool := fun i j => decide ((c i j).d=6)
  let val (b : Bool) : ZMod 9 := if b then 7 else 1
  have tagEq (i j : I) : tag (c i j).d=val (bits i j) := by
    rcases menu i j with h|h <;> change (c i j).d=_ at h <;> simp [tag,bits,val,h]
  have finite : ∀ f : Grid Bool, (∀ i, (if f i 0 then (7:ZMod 9) else 1)*(if f i 2 then 7 else 1)=(if f i 1 then 7 else 1)) →
      (∀ j, (if f 0 j then (7:ZMod 9) else 1)*(if f 2 j then 7 else 1)=(if f 1 j then 7 else 1)) →
      ∃ i, ∀ j, f i j=false := by decide +kernel
  obtain ⟨i,empty⟩ := finite bits (fun i => by change val _*val _=val _; rw [←tagEq,←tagEq,←tagEq]; exact row i)
    (fun j => by change val _*val _=val _; rw [←tagEq,←tagEq,←tagEq]; exact col j)
  obtain ⟨j,d⟩ := non i
  have e := empty j
  simp [bits,d] at e


/-- All valuation vectors lie in a space of dimension at most two exactly
when their matrix has a two-coordinate factorization over F₃. -/
def Plane (c : Grid ShiftRep) : Prop :=
  ∃ x y : Cell → ZMod 3, ∀ p : ℕ, p.Prime → ∃ a b : ZMod 3,
    ∀ e : Cell, digit (c e.1 e.2) p=a*x e+b*y e

theorem mem_mask {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) (e : Cell) :
    e∈mask hg p ↔ digit (cells hg e.1 e.2) p≠0 := by
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and]
  let d := (cells hg e.1 e.2).d
  have cap : d.factorization p<3 := by
    change (remainder _).factorization p<3
    rw [remainder_digit]; omega
  have nz := (cells hg e.1 e.2).d_ne
  change p∣d ↔ ((d.factorization p:ℕ):ZMod 3)≠0
  rw [Ne,ZMod.natCast_eq_zero_iff]
  have pos : p∣d ↔ 0<d.factorization p :=
    ⟨hp.factorization_pos_of_dvd nz,fun h => Nat.dvd_of_factorization_pos h.ne'⟩
  omega

theorem kernel_line : ∀ a b c d x y : ZMod 3, (a≠0 ∨ b≠0) → (c≠0 ∨ d≠0) →
    (x≠0 ∨ y≠0) → a*x+b*y=0 → c*x+d*y=0 →
    ∀ z w : ZMod 3, a*z+b*w=0 ↔ c*z+d*w=0 := by
  intro a b c d x y ab cd xy p q z w
  have det : a*d=b*c := by
    rcases xy with xx|yy
    · apply mul_right_cancel₀ xx; linear_combination d*p-b*q
    · apply mul_right_cancel₀ yy; linear_combination a*q-c*p
  constructor
  · intro h
    rcases ab with aa|bb
    · apply mul_left_cancel₀ aa; linear_combination c*h+w*det
    · apply mul_left_cancel₀ bb; linear_combination d*h-z*det
  · intro h
    rcases cd with cc|dd
    · apply mul_left_cancel₀ cc; linear_combination a*h-w*det
    · apply mul_left_cancel₀ dd; linear_combination b*h+z*det

theorem fiber_one : ∀ a b c d x y z w : ZMod 3, (a≠0 ∨ b≠0) →
    a*x+b*y=0 → a*z+b*w=0 → c*x+d*y=1 → c*z+d*w=1 → x=z ∧ y=w := by
  intro a b c d x y z w ab e f g h
  have det : a*d-b*c≠0 := by
    intro no
    rcases ab with aa|bb
    · apply aa; linear_combination -a*g+c*e+y*no
    · apply bb; linear_combination -b*g+d*e-x*no
  constructor
  · apply mul_left_cancel₀ det; linear_combination d*(e-f)-b*(g-h)
  · apply mul_left_cancel₀ det; linear_combination a*(g-h)-c*(e-f)

theorem plane_masks {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : ¬p∣6) (qg : ¬q∣6)
    (pm : (mask hg p).Nonempty) (qm : (mask hg q).Nonempty) : mask hg p=mask hg q := by
  obtain ⟨x,y,f⟩ := plane
  obtain ⟨a,b,ap⟩ := f p hp
  obtain ⟨c,d,cq⟩ := f q hq
  have coeff {r : ℕ} {a b : ZMod 3} (hr : r.Prime) (rm : (mask hg r).Nonempty)
      (k : ∀ e : Cell, digit (cells hg e.1 e.2) r=a*x e+b*y e) : a≠0 ∨ b≠0 := by
    obtain ⟨e,he⟩ := rm
    have ne := (mem_mask hg hr e).mp he
    by_contra! h
    simp [k e,h.1,h.2] at ne
  have bound := (Finset.card_union_le (mask hg p) (mask hg q)).trans
    (Nat.add_le_add (four_hits hg hp pg) (four_hits hg hq qg))
  obtain ⟨e,absent⟩ : ∃ e : Cell, e∉mask hg p ∪ mask hg q := by
    by_contra! all
    rw [show mask hg p ∪ mask hg q=Finset.univ from Finset.eq_univ_of_forall all] at bound
    exact (by decide : ¬(Finset.univ : Finset Cell).card≤4+4) bound
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (cells hg e.1 e.2).no_one_two.1
  obtain ⟨i,j,ev⟩ := f r hr
  have rr := (mem_mask hg hr e).mp (by simpa [mask] using rd)
  have non : x e≠0 ∨ y e≠0 := by by_contra! h; simp [ev e,h.1,h.2] at rr
  have zero {r : ℕ} (pr : r.Prime) (h : e∉mask hg r) : digit (cells hg e.1 e.2) r=0 :=
    not_ne_iff.mp (fun v => h ((mem_mask hg pr e).mpr v))
  simp only [Finset.mem_union,not_or] at absent
  have ker := kernel_line a b c d (x e) (y e) (coeff hp pm ap) (coeff hq qm cq) non
    ((ap e).symm.trans (zero hp absent.1)) ((cq e).symm.trans (zero hq absent.2))
  ext k
  rw [mem_mask hg hp,mem_mask hg hq,ap,cq]
  exact (ker (x k) (y k)).not

/-- In a two-dimensional span, every active good prime occurs at exactly the
same three or four cells. All remaining entries have one common class 3 or 6. -/
theorem plane_shape {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ (S : Finset Cell) (d : ℕ), (d=3 ∨ d=6) ∧ S.card≤4 ∧
      (∀ p : ℕ, p.Prime → ¬p∣6 → (mask hg p).Nonempty → mask hg p=S) ∧
      (∀ e : Cell, e∉S → (cells hg e.1 e.2).d=d) ∧
      (∀ i, ∃ j, (i,j)∈S) ∧ (∀ j, ∃ i, (i,j)∈S) := by
  classical
  obtain ⟨p,hp,pg,pm⟩ := good_exists hg
  let S := mask hg p
  have bound : S.card≤4 := four_hits hg hp pg
  have masks (q : ℕ) (hq : q.Prime) (qg : ¬q∣6) (qm : (mask hg q).Nonempty) : mask hg q=S :=
    plane_masks hg plane hq hp qg pg qm pm
  have small (e : Cell) (out : e∉S) := (cells hg e.1 e.2).small_menu (fun q hq d => by
    by_contra qg
    have mem : e∈mask hg q := by simpa [mask] using d
    exact out (masks q hq qg ⟨e,mem⟩ ▸ mem))
  obtain ⟨t,mt⟩ : ∃ t : Cell, t∉S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h] at bound
    exact (by decide : ¬(Finset.univ : Finset Cell).card≤4) bound
  obtain ⟨x,y,f⟩ := plane
  obtain ⟨a,b,P⟩ := f p hp
  obtain ⟨c,d,T⟩ := f 3 Nat.prime_three
  obtain ⟨r,h⟩ := pm
  have pr := (mem_mask hg hp r).mp h
  have ab : a≠0 ∨ b≠0 := by by_contra! z; simp [P r,z.1,z.2] at pr
  have zero (e : Cell) (h : e∉S) : a*x e+b*y e=0 := by
    rw [←P]; exact not_ne_iff.mp (fun v => h ((mem_mask hg hp e).mpr v))
  have one (e : Cell) (h : e∉S) : c*x e+d*y e=1 := by
    rw [←T,digit]
    rcases small e h with u|u <;> rw [u] <;> decide +kernel
  have same (e : Cell) (out : e∉S) : (cells hg e.1 e.2).d=(cells hg t.1 t.2).d := by
    obtain ⟨u,v⟩ := fiber_one a b c d _ _ _ _ ab (zero e out) (zero t mt) (one e out) (one t mt)
    obtain ⟨i,j,two⟩ := f 2 Nat.prime_two
    have eq : digit (cells hg e.1 e.2) 2=digit (cells hg t.1 t.2) 2 := by rw [two,two,u,v]
    unfold digit at eq
    have resolve (n m : ℕ) (u : n=3 ∨ n=6) (v : m=3 ∨ m=6)
        (eq : (n.factorization 2:ZMod 3)=m.factorization 2) : n=m := by
      rcases u with rfl|rfl <;> rcases v with rfl|rfl
      all_goals first | rfl | exfalso; revert eq; decide +kernel
    exact resolve _ _ (small e out) (small t mt) eq
  have diff := WholeSquareSixShiftClassification.six_unequal_supports hg
  refine ⟨S,_,small t mt,bound,masks,same,?_,?_⟩
  · intro i
    by_contra! z
    apply diff.1 i
    intro q hq
    rw [same (i,2) (z 2),same (i,0) (z 0),same (i,1) (z 1)]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro j
    by_contra! z
    apply diff.2 j
    intro q hq
    rw [same (2,j) (z 2),same (0,j) (z 0),same (1,j) (z 1)]
    exact ⟨Iff.rfl,Iff.rfl⟩


set_option maxHeartbeats 1000000 in
/-- In a plane, the five or six small entries force all nine reduced ratios to
be units congruent to 1 modulo 3. Every shifted class then has 3-digit 1. -/
theorem plane_three {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∀ i j, digit (cells hg i j) 3=1 := by
  obtain ⟨S,d,menu,cap,_,small,rows,_⟩ := plane_shape hg plane
  have n : 5 ≤ Sᶜ.card := by
    rw [Finset.card_compl]; change 5≤9-S.card; omega
  obtain ⟨m,a,b,_,_,covered⟩ := five_positions Sᶜ n (fun i all => by
    obtain ⟨j,hj⟩ := rows i; exact (Finset.mem_compl.mp (all j)) hj)
  let A (i j : I) := (N (cells hg i j):ZMod 3)
  let B (i j : I) := (D (cells hg i j):ZMod 3)
  obtain ⟨r,c,_⟩ := integral_relations hg
  have row (i : I) : Line (A i) (B i) := by
    simpa only [Line,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod 3) (r i)
  have col (j : I) : Line (fun i => A i j) (fun i => B i j) := by
    simpa only [Line,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod 3) (c j)
  have prim (i j : I) (z : B i j=0) : A i j≠0 := by
    intro h
    exact (cells hg i j).no_common Nat.prime_three
      (Nat.prime_three.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff ..).mp h))
      (Nat.prime_three.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff ..).mp z))
  have known (i j : I) (h : (i,j)∉S) : A i j=1*B i j ∧ B i j≠0 := by
    let x := cells hg i j
    have sd : x.d=d := small (i,j) h
    have div : 3∣x.d := sd ▸ menu.elim (fun h => h ▸ (by decide : 3∣3)) (fun h => h ▸ (by decide : 3∣6))
    have e := x.reduction 3
    rw [(ZMod.natCast_eq_zero_iff ..).mpr div,zero_mul] at e
    have eq : A i j=1*B i j := by
      change ((x.a^3:ℕ):ZMod 3)=1*((x.b^3:ℕ):ZMod 3)
      push_cast
      exact (by decide : ∀ a b : ZMod 3, a^3+2*b^3=0 → a^3=1*b^3) _ _ e
    exact ⟨eq,fun z => prim i j z (by rw [eq,z,mul_zero])⟩
  have twoRows (i : I) (h : i≠m) := complete_line (A i) (B i) (fun _ => 1) (key m a b i)
    (prim i) (row i) (by simp) (fun _ => one_ne_zero)
    (fun j nj => known i j (Finset.mem_compl.mp (covered i h j nj)))
  intro i j
  obtain ⟨ab,bn⟩ := complete_line (fun z => A z j) (fun z => B z j) (fun _ => 1) m
    (fun z => prim z j) (col j) (by simp) (fun _ => one_ne_zero) (fun z h => twoRows z h j) i
  let x := cells hg i j
  have unit : ¬3∣x.b := fun h => bn ((ZMod.natCast_eq_zero_iff ..).mpr (h.trans (dvd_pow_self _ (by decide : 3≠0))))
  have cube : (x.a:ZMod 3)^3=(x.b:ZMod 3)^3 := by
    simpa [A,B,N,D,x] using ab
  have mod3 := x.reduction 3
  have deg : 3∣x.d := by
    by_contra miss
    have dn : (x.d:ZMod 3)≠0 := fun h => miss ((ZMod.natCast_eq_zero_iff ..).mp h)
    have ze : (x.z:ZMod 3)=0 := by
      have prod : (x.d:ZMod 3)*(x.z:ZMod 3)^3=0 := by rw [←mod3,cube]; exact (by decide : ∀ b : ZMod 3, b^3+2*b^3=0) _
      exact (pow_eq_zero_iff (by decide : 3≠0)).mp ((mul_eq_zero.mp prod).resolve_left dn)
    have three : 3∣x.z := (ZMod.natCast_eq_zero_iff ..).mp ze
    obtain ⟨k,hk⟩ := three
    have e := x.reduction 9
    rw [hk,Nat.cast_mul] at e
    have eq9 : (x.a:ZMod 9)^3+2*(x.b:ZMod 9)^3=0 := by
      rw [e,mul_pow,show ((3:ℕ):ZMod 9)^3=0 by decide,zero_mul,mul_zero]
    have test : ∀ a b : ZMod 9, a^3+2*b^3=0 → 3*b=0 := by decide
    have div9 : 9∣3*x.b := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact test _ _ eq9)
    exact unit (by omega)
  have pos := Nat.prime_three.factorization_pos_of_dvd x.d_ne deg
  have le : x.d.factorization 3<2 := by
    by_contra! h
    apply x.small_powers.2
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three x.d_ne).mpr h
  change ((x.d.factorization 3:ℕ):ZMod 3)=1
  rw [show x.d.factorization 3=1 by omega]; rfl


def opposite (r c : I) : Finset Cell :=
  Finset.univ.filter fun ij => (ij.1=r ∧ ij.2≠c) ∨ (ij.1≠r ∧ ij.2=c)

def pathMask (r c v u : I) : Finset Cell := Finset.univ.filter fun ij =>
  (ij.1=r ∧ ij.2≠u) ∨ (ij.2=c ∧ ij.1≠v) ∨ (ij.1=v ∧ ij.2=u)

def diagonal (k : I) : Finset Cell := Finset.univ.filter fun ij =>
  ij=(1,1) ∨ (ij.1≠1 ∧ ij.2≠1 ∧ ij≠(k,k))

theorem four_patterns : ∀ S : Finset Cell, S.card≤4 →
    (∀ i, ∃ j, (i,j)∈S) → (∀ j, ∃ i, (i,j)∈S) →
    S.card=3 ∨ (∃ r c, S=opposite r c) ∨ (∃ r c v u, r≠v ∧ c≠u ∧ S=pathMask r c v u) := by
  decide +kernel

/-- Fill the exponent of −2 using the known two entries of a line. -/
def fill (i j : I) (a b : ℤ) (k : I) := if k=i then a else if k=j then b else
  if k=1 then a+b else if i=1 then a-b else b-a

def missExp (k j : I) : ℤ := if j=k then (if j=1 then 2 else 0) else 1

def pathT (r c v u i j : I) : ℤ :=
  let e := fill r v (missExp u j) (fill c u (missExp v v) 1 j) i
  (-2 : ℤ)^(e+8).toNat

def pathDet (C : Grid ℤ) := (256-C 2 2)*(256-C 0 0)*C 2 0*C 0 2-256^2*(256-C 2 0)*(256-C 0 2)

theorem path_table : ∀ r c v u : I, r≠v → c≠u →
    let C := pathT r c v u
    (∀ i j, C i j ∣ (2:ℤ)^16) ∧ (∀ i j, (i,j)∈pathMask r c v u → C i j= -512) ∧
    (∀ i, C i 0*C i 2=256*C i 1) ∧ (∀ j, C 0 j*C 2 j=256*C 1 j) ∧
    (pathMask r c v u=diagonal 0 ∨ pathMask r c v u=diagonal 2 ∨ (pathDet C).natAbs∣6^48) := by
  decide +kernel

theorem path_only_diagonal {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime)
    (away : ¬p∣6) {r c v u : I} (rv : r≠v) (cu : c≠u) (shape : mask hg p=pathMask r c v u) :
    mask hg p=diagonal 0 ∨ mask hg p=diagonal 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let C := pathT r c v u
  obtain ⟨power,mark,rr,cc,possible⟩ := path_table r c v u rv cu
  rcases possible with l|l|bad
  · exact Or.inl (shape.trans l)
  · exact Or.inr (shape.trans l)
  let A := numMod p hg
  let B := denMod p hg
  let U (i j : I) := (C i j:ZMod p)/256
  obtain ⟨prim,hit,row,col,flat⟩ := residues hg hp
  have two : (2:ZMod p)≠0 := fun h => away (((ZMod.natCast_eq_zero_iff 2 p).mp h).trans (by decide))
  have den : (256:ZMod p)≠0 := by rw [show (256:ZMod p)=2^8 by norm_num]; exact pow_ne_zero 8 two
  have units (i j : I) : U i j≠0 := by
    apply div_ne_zero _ den
    intro z
    have d := ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z).trans (power i j)
    exact pow_ne_zero 16 two (by simpa only [Int.cast_pow,Int.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d)
  have lin {x y z : ℤ} (h : x*y=256*z) :
      (x:ZMod p)/256*((y:ZMod p)/256)=(z:ZMod p)/256 := by
    field_simp [den]
    simpa only [Int.cast_mul,Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod p) h
  let Fits (i j : I) := A i j=U i j*B i j ∧ B i j≠0
  have init (i j : I) (h : (i,j)∈pathMask r c v u) : Fits i j := by
    obtain ⟨eq,nz⟩ := hit i j (shape ▸ h)
    refine ⟨?_,nz⟩
    change numMod p hg i j=(pathT r c v u i j:ZMod p)/256*denMod p hg i j
    rw [mark i j h,eq]; push_cast; field_simp [den]; ring
  have across (i m : I) (h : ∀ j, j≠m → Fits i j) := complete_line (A i) (B i) (U i) m
    (prim i) (row i) (lin (rr i)) (units i) h
  have down (j m : I) (h : ∀ i, i≠m → Fits i j) := complete_line (fun z => A z j) (fun z => B z j)
    (fun z => U z j) m (fun z => prim z j) (col j) (lin (cc j)) (fun z => units z j) h
  have ar := across r u (fun j ne => init r j (by simp [pathMask,ne]))
  have ac := down c v (fun i ne => init i c (by simp [pathMask,ne]))
  have third : ∀ a b : I, a≠b → ∃ k : I, ∀ j : I, j≠k → j=a ∨ j=b := by decide
  obtain ⟨w,hw⟩ := third c u cu
  have br := across v w (fun j ne => by
    rcases hw j ne with rfl|rfl
    · exact ac v
    · exact init v j (by simp [pathMask]))
  obtain ⟨z,hz⟩ := third r v rv
  have full (i j : I) := down j z (fun k ne => by rcases hz k ne with e|e; exact e ▸ ar j; exact e ▸ br j) i
  have fitNum (i j : I) : numMod p hg i j=U i j*B i j := (full i j).1
  unfold Flat at flat
  simp only [fitNum] at flat
  have reduced : detRelation (U 2 2) (U 2 0) (U 0 2) (U 0 0) := by
    unfold detRelation
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (full 2 2).2 (full 2 0).2)
      (mul_ne_zero (full 0 2).2 (full 0 0).2))
    change (B 2 2-_)*(B 0 0-_)*_*_=(B 2 0-_)*(B 0 2-_)*_*_ at flat
    linear_combination flat
  dsimp only [detRelation,U] at reduced
  field_simp [den] at reduced
  have de : ((pathDet C:ℤ):ZMod p)=0 := by dsimp [pathDet]; push_cast; linear_combination reduced
  exact False.elim (away (hp.dvd_of_dvd_pow ((Int.ofNat_dvd_left.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp de)).trans bad)))

theorem opposite_center {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime)
    (away : ¬p∣6) {r c : I} (shape : mask hg p=opposite r c) : r=1 ↔ c=1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨prim,hit,row,col,_⟩ := residues hg hp
  have two : (2:ZMod p)≠0 := fun h => away (((ZMod.natCast_eq_zero_iff 2 p).mp h).trans (by decide))
  have valLine (m : I) : rowVal m 0*rowVal m 2=rowVal m 1 := (by decide : ∀ m : I, rowVal m 0*rowVal m 2=rowVal m 1) m
  have vn (k j : I) : (rowVal k j:ZMod p)≠0 := by
    dsimp [rowVal]; split_ifs <;> push_cast <;> first | exact one_ne_zero | exact neg_ne_zero.mpr two | rw [show (4:ZMod p)=2^2 by norm_num]; exact pow_ne_zero 2 two
  have lk (m : I) : (rowVal m 0:ZMod p)*rowVal m 2=rowVal m 1 := by
    simpa only [Int.cast_mul] using congrArg (Int.cast : ℤ → ZMod p) (valLine m)
  have ar := complete_line _ _ (fun j => (rowVal c j:ZMod p)) c (prim r) (row r) (lk c) (vn c)
    (fun j ne => by simpa [rowVal,ne] using hit r j (shape ▸ (by simp [opposite,ne]))) c
  have ac := complete_line _ _ (fun i => (rowVal r i:ZMod p)) r (fun i => prim i c) (col c) (lk r) (vn r)
    (fun i ne => by simpa [rowVal,ne] using hit i c (shape ▸ (by simp [opposite,ne]))) r
  have eq := mul_right_cancel₀ ar.2 (ar.1.symm.trans ac.1)
  have three : (3:ZMod p)≠0 := fun h => away (((ZMod.natCast_eq_zero_iff 3 p).mp h).trans (by decide))
  by_cases a : r=1 <;> by_cases b : c=1
  all_goals first | tauto | simp [rowVal,a,b] at eq; exfalso; apply three; first | linear_combination eq | linear_combination -eq

/-- Thirteen possible incidence masks: six permutations, five pairs of
opposite stars, and the two three-corner diagonals with the middle cell. -/
theorem plane_patterns {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ (S : Finset Cell) (d : ℕ), (d=3 ∨ d=6) ∧
      (∀ p : ℕ, p.Prime → ¬p∣6 → (mask hg p).Nonempty → mask hg p=S) ∧
      (∀ e : Cell, e∉S → (cells hg e.1 e.2).d=d) ∧
      (∀ i, ∃ j, (i,j)∈S) ∧ (∀ j, ∃ i, (i,j)∈S) ∧
      (S.card=3 ∨ (∃ r c : I, (r=1 ↔ c=1) ∧ S=opposite r c) ∨ S=diagonal 0 ∨ S=diagonal 2) := by
  obtain ⟨S,d,small,cap,masks,out,rows,cols⟩ := plane_shape hg plane
  obtain ⟨p,hp,pg,pm⟩ := good_exists hg
  have eq := masks p hp pg pm
  refine ⟨S,d,small,masks,out,rows,cols,?_⟩
  rcases four_patterns S cap rows cols with t|⟨r,c,h⟩|⟨r,c,v,u,rv,cu,h⟩
  · exact Or.inl t
  · exact Or.inr (Or.inl ⟨r,c,opposite_center hg hp pg (eq.trans h),h⟩)
  · simpa only [eq] using Or.inr (Or.inr (path_only_diagonal hg hp pg rv cu (eq.trans h)))


open WholeSquareParityRectangleShift (primeRad primeRad_ne primeRad_digit bandRad)

/-- The squarefree product of the primes away from 6 in a representative. -/
def goodRad (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p => ¬p∣6), p

theorem goodRad_ne (n : ℕ) : goodRad n≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ h => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.ne_zero)

theorem goodRad_digit (n p : ℕ) (hp : p.Prime) (hn : n≠0) :
    (goodRad n).factorization p=if p∣n ∧ ¬p∣6 then 1 else 0 := by
  unfold goodRad
  rw [Nat.factorization_prod_apply (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.ne_zero)]
  have away (q : ℕ) (hq : q∈n.primeFactors.filter (fun x => ¬x∣6)) (ne : q≠p) : q.factorization p=0 := by
    by_contra nf
    exact ne ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.eq_of_factorization_pos nf)
  split_ifs with pd
  · have mem : p∈n.primeFactors.filter (fun x => ¬x∣6) := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pd.1,hn⟩,pd.2⟩
    rw [Finset.sum_eq_single_of_mem p mem (fun q hq ne => away q hq ne),hp.factorization_self]
  · exact Finset.sum_eq_zero (fun q hq => away q hq (by
      rintro rfl; exact pd ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1,(Finset.mem_filter.mp hq).2⟩))

theorem class_height {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    let x := cells hg i j
    x.d<3*x.b^3 ∧ (x.b:ℤ)≤(g 2 2)^2 := by
  let x := cells hg i j
  have ltq : x.ratio < 1 := (rep_ratio ..).trans_lt (WholeSquareMixedCubicBand.ratio_range hg i j).2
  have bpos : (0:ℚ)<x.b := by exact_mod_cast x.b_pos
  have lt : x.a<x.b := by
    change (x.a:ℚ)/x.b<1 at ltq
    exact_mod_cast (show (x.a:ℚ)<x.b by simpa using (div_lt_iff₀ bpos).mp ltq)
  have dcap : x.d ≤ x.a^3+2*x.b^3 := Nat.le_of_dvd (by have := x.b_pos; positivity) ⟨_,x.eqn⟩
  have largest (a b : I) : g a b≤g 2 2 :=
    ((hg.1.2.2.1 a).monotone (show b≤2 by exact Fin.le_last b)).trans ((hg.1.2.2.2.1 2).monotone (show a≤2 by exact Fin.le_last a))
  let a := g (lo i) (lo j)*g (hi i) (hi j)
  let b := g (lo i) (hi j)*g (hi i) (lo j)
  have q : ratio g i j=(a:ℚ)/b := by
    dsimp [a,b]; push_cast; rfl
  have dvd : (x.b:ℤ)∣b := by
    change ((ratio g i j).den:ℤ)∣b
    rw [q,←Rat.divInt_eq_div]; exact Rat.den_dvd _ _
  change x.d<3*x.b^3 ∧ (x.b:ℤ)≤(g 2 2)^2
  refine ⟨dcap.trans_lt (by have := Nat.pow_lt_pow_left lt (by decide : 3≠0); omega),?_⟩
  exact (Int.le_of_dvd (mul_pos (hg.1.2.1 ..) (hg.1.2.1 ..)) dvd).trans
    (by simpa only [sq] using mul_le_mul (largest (lo i) (hi j)) (largest (hi i) (lo j)) (hg.1.2.1 ..).le (hg.1.2.1 2 2).le)

/-- In the plane the same nontrivial squarefree radical divides all nine gcds.
A row with one marked position realizes the upper bound 4 times this radical. -/
theorem plane_crossings {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ (e : Cell) (i : I), let P := goodRad (cells hg e.1 e.2).d
      1<P ∧ (∀ r c, P∣crossing hg r c) ∧ (∀ j, crossing hg i j∣4*P) ∧
      P<(cells hg e.1 e.2).b^3 ∧ (P:ℤ)<(g 2 2)^6 := by
  classical
  obtain ⟨S,_,_,cap,masks,_,rows,cols⟩ := plane_shape hg plane
  have single : ∀ s : Finset Cell, s.card≤4 → (∀ i, ∃ j, (i,j)∈s) →
      ∃ i j, ∀ k, (i,k)∈s ↔ k=j := by decide +kernel
  obtain ⟨i,j,one⟩ := single S cap rows
  let e : Cell := (i,j)
  let d := (cells hg i j).d
  let P := goodRad d
  have dz : d≠0 := (cells hg i j).d_ne
  have pz : P≠0 := goodRad_ne d
  have marked : (i,j)∈S := (one j).mpr rfl
  have hit {q : ℕ} (hq : q.Prime) (good : ¬q∣6) (qd : q∣d) :
      ∀ a b, q∣(cells hg a b).d ↔ (a,b)∈S := by
    have mem : (i,j)∈mask hg q := by simpa [mask] using qd
    intro a b; rw [←masks q hq good ⟨_,mem⟩]; simp [mask]
  have source {q : ℕ} (hq : q.Prime) (good : ¬q∣6) {a b : I} (h : q∣(cells hg a b).d) : q∣d := by
    have mem : (a,b)∈mask hg q := by simpa [mask] using h
    simpa [mask] using (show (i,j)∈mask hg q by rw [masks q hq good ⟨_,mem⟩]; exact marked)
  have threed (a b : I) : 3∣(cells hg a b).d := by
    have n : digit (cells hg a b) 3≠0 := by rw [plane_three hg plane]; decide
    simpa [mask] using (mem_mask hg Nat.prime_three (a,b)).mpr n
  have divides (a b : I) : P∣crossing hg a b := by
    apply (Nat.factorization_le_iff_dvd pz (Nat.gcd_ne_zero_left (part_pos _ (· % 3) (by decide)).ne')).mp
    intro q
    by_cases hq : q.Prime
    · change (goodRad d).factorization q≤(crossing hg a b).factorization q
      rw [goodRad_digit _ _ hq dz]
      split_ifs with h
      · obtain ⟨u,hu⟩ := rows a
        obtain ⟨v,hv⟩ := cols b
        apply hq.factorization_pos_of_dvd (Nat.gcd_ne_zero_left (part_pos _ (· % 3) (by decide)).ne')
        apply Nat.dvd_gcd
        · exact (line_support (row_product hg a) hq h.2).mpr ⟨u,(hit hq h.2 h.1 a u).mpr hu⟩
        · exact (line_support (row_product (transposed hg) b) hq h.2).mpr ⟨v,(cells_transpose hg v b).symm ▸ (hit hq h.2 h.1 v b).mpr hv⟩
      · omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have four : lineClass (cells hg i)∣4*P := by
    apply (Nat.factorization_le_iff_dvd (part_pos _ (· % 3) (by decide)).ne' (mul_ne_zero (by decide) pz)).mp
    intro q
    by_cases hq : q.Prime
    · rw [Nat.factorization_mul (by decide : 4≠0) pz,Finsupp.add_apply]
      change (remainder _).factorization q≤_+(goodRad d).factorization q
      rw [remainder_digit,goodRad_digit _ _ hq dz]
      by_cases qt : q=2
      · subst q; have t : (4:ℕ).factorization 2=2 := by decide +kernel
        rw [t]; omega
      simp only [bandRad,Nat.factorization_mul (mul_ne_zero (primeRad_ne _) (primeRad_ne _)) (primeRad_ne _),
        Nat.factorization_mul (primeRad_ne _) (primeRad_ne _),Finsupp.add_apply,
        primeRad_digit _ _ hq (cells hg i 2).d_ne,primeRad_digit _ _ hq (cells hg i 0).d_ne,
        primeRad_digit _ _ hq (cells hg i 1).d_ne]
      by_cases qq : q=3
      · subst q; simp [threed]
      have good : ¬q∣6 := by intro h; rcases (hq.dvd_mul.mp (show q∣2*3 from h)) with l|r; exact qt ((Nat.dvd_prime Nat.prime_two).mp l |>.resolve_left hq.ne_one); exact qq ((Nat.dvd_prime Nat.prime_three).mp r |>.resolve_left hq.ne_one)
      by_cases qd : q∣d
      · have mark (k : I) : q∣(cells hg i k).d ↔ k=j := (hit hq good qd i k).trans (one k)
        simp only [mark,qd,good]
        fin_cases j <;> simp
      · have none (k : I) : ¬q∣(cells hg i k).d := fun n => qd (source hq good n)
        simp [none]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  obtain ⟨q,hq,gq,ne⟩ := good_exists hg
  have divq : q∣d := by simpa [mask] using (show (i,j)∈mask hg q by rw [masks q hq gq ne]; exact marked)
  have qp : q∣P := Nat.dvd_of_factorization_pos (by change (goodRad d).factorization q≠0; rw [goodRad_digit _ _ hq dz,if_pos ⟨divq,gq⟩]; decide)
  have d3 : 3*P∣d := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) pz) dz).mp
    intro t; by_cases tp : t.Prime
    · rw [Nat.factorization_mul (by decide : 3≠0) pz,Finsupp.add_apply]
      change _+(goodRad d).factorization t≤_
      rw [goodRad_digit _ _ tp dz]
      by_cases tt : t=3
      · subst t; simp [Nat.prime_three.factorization_self]; exact Nat.prime_three.factorization_pos_of_dvd dz (threed i j)
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => tt ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left tp.ne_one)),zero_add]
        split_ifs with h
        · exact tp.factorization_pos_of_dvd dz h.1
        · omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ tp]
  obtain ⟨size,denom⟩ := class_height hg i j
  have bh : P<(cells hg i j).b^3 := by have := Nat.le_of_dvd (Nat.pos_of_ne_zero dz) d3; change d<3*(cells hg i j).b^3 at size; omega
  refine ⟨e,i,hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero pz) qp),divides,fun k => (Nat.gcd_dvd_left ..).trans four,bh,?_⟩
  have z : ((cells hg i j).b:ℤ)^3≤((g 2 2)^2)^3 := pow_le_pow_left₀ (by positivity) denom 3
  calc (P:ℤ)<((cells hg i j).b:ℤ)^3 := by exact_mod_cast bh
       _ ≤ _ := z.trans_eq (by ring)

#print axioms goodRad_ne
#print axioms goodRad_digit
#print axioms class_height
#print axioms plane_crossings



/-- On the affine line with constant 3-digit 1, any nonconstant prime digit
distinguishes all the cubefree representatives. -/
theorem distinguish {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg))
    {p : ℕ} (hp : p.Prime) {u v : Cell}
    (diff : digit (cells hg u.1 u.2) p≠digit (cells hg v.1 v.2) p) {s t : Cell}
    (eq : digit (cells hg s.1 s.2) p=digit (cells hg t.1 t.2) p) :
    (cells hg s.1 s.2).d=(cells hg t.1 t.2).d := by
  obtain ⟨x,y,F⟩ := plane
  obtain ⟨a,b,L⟩ := F p hp
  obtain ⟨c,d,M⟩ := F 3 Nat.prime_three
  have one (e : Cell) : c*x e+d*y e=1 := (M e).symm.trans (plane_three hg ⟨x,y,F⟩ ..)
  have delta : a*d-b*c≠0 := by
    intro z; apply diff; rw [L,L]
    linear_combination (a*x v+b*y v)*(one u)-(a*x u+b*y u)*(one v)+(x u*y v-y u*x v)*z
  rw [L,L] at eq
  have xx : x s=x t := by apply mul_left_cancel₀ delta; linear_combination d*eq-b*(one s-one t)
  have yy : y s=y t := by apply mul_left_cancel₀ delta; linear_combination a*(one s-one t)-c*eq
  apply Nat.eq_of_factorization_eq (cells hg s.1 s.2).d_ne (cells hg t.1 t.2).d_ne
  intro q
  by_cases hq : q.Prime
  · obtain ⟨k,l,ev⟩ := F q hq
    have same := (ev s).trans (show k*x s+l*y s=digit (cells hg t.1 t.2) q by rw [xx,yy,ev])
    have modEq := (ZMod.natCast_eq_natCast_iff ..).mp same
    have cap (e : Cell) : (cells hg e.1 e.2).d.factorization q<3 := by
      change (remainder _).factorization q<3; rw [remainder_digit]; omega
    exact (show _=_ by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (cap s),Nat.mod_eq_of_lt (cap t)] using modEq)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem plane_menu {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ p : ℕ, p.Prime ∧ ¬p∣6 ∧ ∀ s t : Cell,
      digit (cells hg s.1 s.2) p=digit (cells hg t.1 t.2) p ↔ (cells hg s.1 s.2).d=(cells hg t.1 t.2).d := by
  obtain ⟨p,hp,good,⟨u,hu⟩⟩ := good_exists hg
  have missing : ∃ v : Cell, v∉mask hg p := by
    by_contra! h
    have small := four_hits hg hp good
    rw [Finset.eq_univ_of_forall h] at small
    exact (by decide : ¬(Finset.univ : Finset Cell).card≤4) small
  obtain ⟨v,hv⟩ := missing
  have diff : digit (cells hg u.1 u.2) p≠digit (cells hg v.1 v.2) p :=
    fun h => hv ((mem_mask hg hp v).mpr (h ▸ (mem_mask hg hp u).mp hu))
  exact ⟨p,hp,good,fun s t => ⟨distinguish hg plane hp diff,fun h => by simp only [digit,h]⟩⟩

/-- The nonzero 3-digit determines the reduced ratio modulo 9 through its
representative alone: the fourth power picks the sign congruent to 1 mod 3. -/
def unitTag (d : ℕ) : ZMod 9 := ((d/3:ℕ):ZMod 9)^4

set_option maxHeartbeats 6000000 in
theorem ternary_tag (x : ShiftRep) (h : 3∣x.d) :
    (x.a:ZMod 9)=unitTag x.d*x.b ∧ IsUnit (x.b:ZMod 9) := by
  have unit := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (x.den_unit Nat.prime_three h)).symm
  have u27 : IsUnit (x.b:ZMod 27) := (ZMod.isUnit_iff_coprime ..).mpr (unit.pow_right 3)
  refine ⟨?_,(ZMod.isUnit_iff_coprime ..).mpr (unit.pow_right 2)⟩
  let v : ZMod 27 := ((u27.unit⁻¹ : (ZMod 27)ˣ) : ZMod 27)
  have cancel : (x.b:ZMod 27)*v=1 := by rw [←u27.unit_spec]; exact u27.unit.mul_inv
  let m := x.d/3
  have dm : x.d=3*m := (Nat.mul_div_cancel' h).symm
  have eq := x.reduction 27
  rw [dm,Nat.cast_mul] at eq
  have norm : ((x.a:ZMod 27)*v)^3+2=3*m*((x.z:ZMod 27)*v)^3 := by
    linear_combination v^3*eq-2*((x.b:ZMod 27)^2*v^2+x.b*v+1)*cancel
  have test : ∀ a z d : ZMod 27, a^3+2=3*d*z^3 → 3*a=3*d^4 := by decide +kernel
  have read := test _ _ _ norm
  have scaled : (3:ZMod 27)*x.a=3*(m:ZMod 27)^4*x.b := by
    linear_combination (x.b:ZMod 27)*read-3*x.a*cancel
  have mEq : (3*x.a:ℕ) ≡ 3*m^4*x.b [MOD 27] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact scaled)
  have nine : x.a ≡ m^4*x.b [MOD 9] := by
    rw [mul_assoc] at mEq; dsimp [Nat.ModEq] at mEq ⊢; omega
  simpa only [Nat.cast_mul,Nat.cast_pow,unitTag,m] using (ZMod.natCast_eq_natCast_iff ..).mpr nine

theorem corner_odd {g : Grid ℤ} (hg : g∈candidates) :
    ∃ i j : I, i≠1 ∧ j≠1 ∧ ¬2∣(cells hg i j).d := by
  by_contra! no
  obtain ⟨_,_,_,_,flat⟩ := residues hg Nat.prime_two
  have even (i j : I) (hi : i≠1) (hj : j≠1) :
      numMod 2 hg i j=0 ∧ denMod 2 hg i j=1 := by
    let x := cells hg i j
    have d : 2∣x.d := no i j hi hj
    have eq := x.reduction 2
    rw [(ZMod.natCast_eq_zero_iff ..).mpr d] at eq
    have a : (x.a:ZMod 2)^3=0 := by simpa only [show (2:ZMod 2)=0 by decide,zero_mul,add_zero] using eq
    have b := x.den_unit Nat.prime_two d
    have bn : (x.b:ZMod 2)≠0 := fun h => b ((ZMod.natCast_eq_zero_iff ..).mp h)
    have one : (x.b:ZMod 2)^3=1 := (by decide : ∀ n : ZMod 2, n≠0 → n^3=1) _ bn
    exact ⟨by simpa only [numMod,N,Nat.cast_pow,x] using a,by simpa only [denMod,D,Nat.cast_pow,x] using one⟩
  have a := even 0 0 (by decide) (by decide)
  have b := even 0 2 (by decide) (by decide)
  have c := even 2 0 (by decide) (by decide)
  have d := even 2 2 (by decide) (by decide)
  simp [Flat,a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2] at flat

#print axioms distinguish
#print axioms plane_menu
#print axioms ternary_tag
#print axioms corner_odd



theorem tag_lines {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    let T i j := unitTag (cells hg i j).d
    (∀ i, T i 0*T i 2=T i 1) ∧ (∀ j, T 0 j*T 2 j=T 1 j) := by
  have tr (i j : I) := ternary_tag (cells hg i j) (show 3∣(cells hg i j).d by
    have non : digit (cells hg i j) 3≠0 := by rw [plane_three hg plane]; decide
    simpa [mask] using (mem_mask hg Nat.prime_three (i,j)).mpr non)
  have line {c : I → ShiftRep} (h : ProductLine c) (tagged : ∀ j, (c j).a=(unitTag (c j).d*(c j).b:ZMod 9) ∧ IsUnit ((c j).b:ZMod 9)) :
      unitTag (c 0).d*unitTag (c 2).d=unitTag (c 1).d := by
    have e := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at e; rw [(tagged 0).1,(tagged 1).1,(tagged 2).1] at e
    apply (((tagged 0).2.mul (tagged 1).2).mul (tagged 2).2).mul_left_cancel
    linear_combination e
  refine ⟨fun i => line (row_product hg i) (tr i),fun j => ?_⟩
  have h := line (row_product (transposed hg) j) (fun k => by simpa only [cells_transpose hg] using tr k j)
  simpa only [cells_transpose hg] using h

/-- A common class 6 off the mask would give only two distinct 2-digits.
The multiplication laws modulo 9 would then make all four corners even. -/
theorem exclude_six {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg))
    {S : Finset Cell} (cap : S.card≤4) (six : ∀ e : Cell, e∉S → (cells hg e.1 e.2).d=6) : False := by
  classical
  obtain ⟨i,j,hi,hj,odd⟩ := corner_odd hg
  obtain ⟨u,miss⟩ : ∃ e : Cell, e∉S := by
    by_contra! h; rw [Finset.eq_univ_of_forall h] at cap; exact (by decide : ¬(Finset.univ : Finset Cell).card≤4) cap
  let c (e : Cell) := cells hg e.1 e.2
  have class2 (e : Cell) : digit (c e) 2=if 2∣(c e).d then 1 else 0 := by
    unfold digit; split_ifs with even
    · have h := Nat.prime_two.factorization_pos_of_dvd (c e).d_ne even
      have lim : (c e).d.factorization 2<2 := by
        by_contra! bad
        exact (c e).small_powers.1 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (c e).d_ne).mpr bad)
      rw [show (c e).d.factorization 2=1 by omega]; rfl
    · rw [Nat.factorization_eq_zero_of_not_dvd even]; rfl
  have eu : 2∣(c u).d := by change 2∣(cells hg u.1 u.2).d; rw [six u miss]; decide
  have no : ¬2∣(c (i,j)).d := odd
  have diff : digit (c u) 2≠digit (c (i,j)) 2 := by rw [class2,class2,if_pos eu,if_neg no]; decide
  let bit (i j : I) := decide (¬2∣(c (i,j)).d)
  let t := unitTag (c (i,j)).d
  let V (i j : I) : ZMod 9 := if bit i j then t else 7
  have tr (a b : I) : unitTag (cells hg a b).d=V a b := by
    change unitTag (c (a,b)).d=_
    by_cases h : 2∣(c (a,b)).d
    · have eq := distinguish hg plane Nat.prime_two diff (s:=(a,b)) (t:=u)
        (show digit (c (a,b)) 2=digit (c u) 2 by rw [class2,class2,if_pos eu,if_pos h])
      change (c (a,b)).d=(c u).d at eq
      have unmarked : bit a b=false := decide_eq_false (not_not_intro h)
      simp only [V,unmarked,Bool.false_eq_true,if_false,eq]
      change unitTag (cells hg u.1 u.2).d=7; rw [six u miss]; decide
    · have eq := distinguish hg plane Nat.prime_two diff (s:=(a,b)) (t:=(i,j))
        (show digit (c (a,b)) 2=digit (c (i,j)) 2 by rw [class2,class2,if_neg no,if_neg h])
      change (c (a,b)).d=(c (i,j)).d at eq
      have marked : bit a b=true := decide_eq_true h
      simp only [V,marked,if_true,eq,t]
  have finite : ∀ f : Grid Bool, ∀ t : ZMod 9, let V i j := if f i j then t else (7:ZMod 9)
      (Finset.univ.filter (fun e : Cell => f e.1 e.2)).card≤4 →
      (∀ i, V i 0*V i 2=V i 1) → (∀ j, V 0 j*V 2 j=V 1 j) →
      ∀ i j : I, i≠1 → j≠1 → f i j=false := by decide +kernel
  obtain ⟨r,k⟩ := tag_lines hg plane
  have small : (Finset.univ.filter (fun e : Cell => bit e.1 e.2)).card≤4 := by
    apply (Finset.card_le_card _).trans cap
    intro e mem
    by_contra notin
    have d := six e notin
    simpa [bit,c,d] using (Finset.mem_filter.mp mem).2
  have z := finite bit t small (fun a => by change V _ _*V _ _=V _ _; rw [←tr,←tr,←tr]; exact r a)
    (fun b => by change V _ _*V _ _=V _ _; rw [←tr,←tr,←tr]; exact k b) i j hi hj
  have yes : bit i j=true := decide_eq_true no
  exact Bool.noConfusion (yes.symm.trans z)

theorem fixed_three {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ S : Finset Cell, S.card≤4 ∧
      (∀ p : ℕ, p.Prime → ¬p∣6 → (mask hg p).Nonempty → mask hg p=S) ∧
      (∀ e : Cell, e∉S → (cells hg e.1 e.2).d=3) ∧
      (∀ i, ∃ j, (i,j)∈S) ∧ (∀ j, ∃ i, (i,j)∈S) ∧
      (S.card=3 ∨ (∃ r c : I, (r=1 ↔ c=1) ∧ S=opposite r c) ∨ S=diagonal 0 ∨ S=diagonal 2) := by
  obtain ⟨S,d,h,masks,small,r,c,pattern⟩ := plane_patterns hg plane
  obtain ⟨p,hp,good,active⟩ := good_exists hg
  have cap := four_hits hg hp good
  rw [masks p hp good active] at cap
  rcases h with rfl|rfl
  · exact ⟨S,cap,masks,small,r,c,pattern⟩
  · exact (exclude_six hg plane cap small).elim

#print axioms tag_lines
#print axioms exclude_six
#print axioms fixed_three



/-- An additive table of cube values with four exact shifted zeros.
Translation by p gives valuation exactly one at these four positions. -/
def seed (i j : I) : ℤ := ![-105,-210,-70] i + ![0,126,90] j

def shiftNumerator (W : Grid ℤ) (i j : I) :=
  W (lo i) (lo j)*W (hi i) (hi j)+2*W (lo i) (hi j)*W (hi i) (lo j)

def slope (i j : I) := 3*(seed (lo i) (lo j)+seed (hi i) (hi j))

theorem seed_certificate : ∀ i j : I,
    (seed i j≠0 ∧ (seed i j).natAbs<100000) ∧
    (shiftNumerator seed i j=0 ↔ (i,j)∈diagonal 0) ∧
    (shiftNumerator seed i j).natAbs<100000 ∧ slope i j≠0 ∧ (slope i j).natAbs<100000 := by
  decide +kernel

theorem shift_translate (t : ℤ) (i j : I) :
    shiftNumerator (fun a b => seed a b+t) i j=shiftNumerator seed i j+t*(slope i j+3*t) := by
  unfold shiftNumerator slope seed; ring

theorem unit_cube_lift {p : ℕ} (hp : p.Prime) (inert : p%3=2) (n : ℕ) {x : ℤ}
    (unit : ¬(p:ℤ)∣x) : ∃ t : ZMod (p^(n+1)), t^3=x := by
  let m := p^(n+1)
  have neq : Nat.totient m%3≠0 := by
    dsimp [m]; rw [Nat.totient_prime_pow hp (by omega)]
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with l|r
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow l)
      omega
    · have := hp.two_le; omega
  obtain ⟨E,k,hE⟩ : ∃ E k : ℕ, 3*E=1+m.totient*k := by
    rcases (by omega : m.totient%3=1 ∨ m.totient%3=2) with h|h
    · exact ⟨(1+m.totient*2)/3,2,by omega⟩
    · exact ⟨(1+m.totient)/3,1,by omega⟩
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a,b,eq⟩ := (((Prime.coprime_iff_not_dvd pp).mpr unit).pow_left (m:=n+1)).symm
  have zero : ((p:ℤ)^(n+1):ZMod m)=0 := by exact_mod_cast ZMod.natCast_self m
  have hu : IsUnit (x:ZMod m) := by
    refine IsUnit.of_mul_eq_one (a:ZMod m) ?_
    have h := congrArg (Int.cast : ℤ → ZMod m) eq
    push_cast at h zero; rw [zero,mul_zero,add_zero,mul_comm] at h; exact h
  obtain ⟨u,ux⟩ := hu
  have power : (u:ZMod m)^m.totient=1 := by rw [←Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  refine ⟨(u:ZMod m)^E,?_⟩
  change ((u:ZMod m)^E)^3=(x:ZMod m)
  rw [←pow_mul,mul_comm E 3,hE,pow_add,pow_one,pow_mul,power,one_pow,mul_one,ux]

/-- At arbitrarily large individual primes the exceptional diagonal is
realized simultaneously on all six bands by a full additive table of cubes
to every prescribed prime-power precision. -/
theorem local_diagonal (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p%3=2 ∧ ∃ W : Grid ℤ,
      (∀ i j, W i j+W 0 0=W i 0+W 0 j) ∧ (∀ i j, ¬(p:ℤ)∣W i j) ∧
      (∀ n : ℕ, ∃ roots : Grid (ZMod (p^(n+1))), ∀ i j, (roots i j)^3=W i j) ∧
      ∀ i j, ((p:ℤ)∣shiftNumerator W i j ↔ (i,j)∈diagonal 0) ∧ ¬(p:ℤ)^2∣shiftNumerator W i j := by
  obtain ⟨p,large,hp,cls⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 100000) (q:=3) (a:=2) (by decide) (by decide)
  have big := (le_max_right B 100000).trans_lt large
  let W (i j : I) := seed i j+(p:ℤ)
  have small {t : ℤ} (nz : t≠0) (lt : t.natAbs<100000) : ¬(p:ℤ)∣t := fun dvd =>
    (lt.trans big).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.ofNat_dvd_left.mp dvd))
  have units (i j : I) : ¬(p:ℤ)∣W i j := by
    intro d
    exact small (seed_certificate i j).1.1 (seed_certificate i j).1.2 ((dvd_add_left (dvd_refl (p:ℤ))).mp d)
  have inert : p%3=2 := cls
  refine ⟨p,(le_max_left ..).trans_lt large,hp,inert,W,fun i j => by dsimp [W,seed]; ring,units,?_,?_⟩
  · intro n
    classical
    exact ⟨fun i j => Classical.choose (unit_cube_lift hp inert n (units i j)),
      fun i j => Classical.choose_spec (unit_cube_lift hp inert n (units i j))⟩
  · intro i j
    rw [show shiftNumerator W i j=_ from shift_translate (p:ℤ) i j]
    obtain ⟨_,mark,cap,sn,sc⟩ := seed_certificate i j
    have d := (dvd_add_left (b:=shiftNumerator seed i j) (dvd_mul_right (p:ℤ) (slope i j+3*p)))
    have supp : (p:ℤ)∣shiftNumerator seed i j ↔ (i,j)∈diagonal 0 := by
      constructor
      · intro h; by_contra miss; exact small (fun z => miss (mark.mp z)) cap h
      · intro h; rw [mark.mpr h]; exact dvd_zero _
    refine ⟨d.trans supp,?_⟩
    intro sq
    have first := (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans sq
    have eq := mark.mpr (supp.mp (d.mp first))
    rw [eq,zero_add,pow_two] at sq
    have pd := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)).mp sq
    exact small sn sc ((dvd_add_left (dvd_mul_left (p:ℤ) 3)).mp pd)

#print axioms seed_certificate
#print axioms shift_translate
#print axioms unit_cube_lift
#print axioms local_diagonal



def signAt (i : I) : ℤ := if i=1 then -1 else 1
def cutWeight (r c : I → Bool) (e : Cell) : ℤ :=
  ((if r e.1 then 1 else 0)-(if c e.2 then 1 else 0))*signAt e.1*signAt e.2

/-- A component of the bipartite graph of marked cells gives a signed
multiplicative relation supported entirely on the unmarked cells. -/
theorem valuation_cut (r c : I → Bool) (V : Grid ℤ) (row : ∀ i, V i 0+V i 2=V i 1)
    (col : ∀ j, V 0 j+V 2 j=V 1 j) :
    ∑ e : Cell, cutWeight r c e*V e.1 e.2=0 := by
  let R (i : I) : ℤ := if r i then 1 else 0
  let C (j : I) : ℤ := if c j then 1 else 0
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,cutWeight,signAt,
    show (0:I)≠1 by decide,show (2:I)≠1 by decide,if_false,if_true]
  linear_combination R 0*(row 0)-R 1*(row 1)+R 2*(row 2)-C 0*(col 0)+C 1*(col 1)-C 2*(col 2)

open WholeSquareSixShiftBands (readValue isolating_prime count_large log_large signed_unique)

open WholeSquareSixShiftArithmetic (B E Y point two_B chord_chart neg_chart)
open WholeSquareSixShiftClassification (avoiding_vertical reading)
open WholeSquareSixShiftCanonical (heightLaw)

/-- Reduced rational coordinates for the same bounded indices already used
in the tripling classification. The initial point is 2B. -/
def affineSmall : ℕ → ℚ×ℚ
  | 0 => (-15/16,183/64)
  | k+1 =>
    let (x,y) := affineSmall k
    let m := (6-y)/(3-x)
    let u := m^2-x-3
    (u,m*(x-u)-y)

theorem affineSmall_chart (k : ℕ) : ∃ h : (affineSmall k).2^2=(affineSmall k).1^3+9,
    ((k:ℤ)+2) • B=point (affineSmall k).1 (affineSmall k).2 h := by
  induction k with
  | zero => exact ⟨by norm_num [affineSmall],by simpa only [Nat.cast_zero,zero_add,affineSmall] using two_B⟩
  | succ k ih =>
    obtain ⟨eq,atPoint⟩ := ih
    have ne := avoiding_vertical heightLaw (k:=k+2) (by omega) eq (by exact_mod_cast atPoint)
    obtain ⟨h,add⟩ := chord_chart eq (a:=3) (b:=6) (by norm_num) ne
    refine ⟨h,?_⟩
    rw [show ((k+1:ℕ):ℤ)+2=((k:ℤ)+2)+1 by omega,add_zsmul,one_zsmul,atPoint]
    exact add

def smallY (n : ℤ) := if n.natAbs=1 then (6:ℚ) else (affineSmall (n.natAbs-2)).2
def smallRead (n : ℤ) := ((if n<0 then -smallY n else smallY n)-3)/3

theorem smallRead_eq {n : ℤ} (nz : n≠0) : readValue n=smallRead n := by
  have unsigned : Y ((n.natAbs:ℤ) • B)=smallY n := by
    by_cases one : n.natAbs=1
    · simp [smallY,one,B,Y,point]
    · have low : 2≤n.natAbs := by have := Int.natAbs_pos.mpr nz; omega
      obtain ⟨h,eq⟩ := affineSmall_chart (n.natAbs-2)
      have idx : ((n.natAbs-2:ℕ):ℤ)+2=(n.natAbs:ℤ) := by omega
      rw [idx] at eq
      rw [eq,smallY,if_neg one]; rfl
  have negY (P : E.Point) : Y (-P)= -Y P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have eq := ExclusiveDiagonalReduction.eqn_c h.1
      change Y (-point x y eq)= -y
      rw [neg_chart]; rfl
  rw [reading heightLaw n nz]
  unfold smallRead
  by_cases hn : n<0
  · rw [Int.natCast_natAbs,abs_of_neg hn,neg_zsmul,negY] at unsigned
    rw [if_pos hn,←unsigned,neg_neg]
  · rw [Int.natCast_natAbs,abs_of_nonneg (by omega)] at unsigned
    rw [if_neg hn,unsigned]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem old_interval {n : ℤ} (mod3 : n%3=1) (bound : n.natAbs≤15)
    (lo : 0<readValue n) (hi : readValue n<1) : n= -14 := by
  obtain ⟨i,idx⟩ := WholeSquareSixShiftBands.choose_index bound mod3
  have test : ∀ j : Fin 10, let k := WholeSquareSixShiftBands.index j
      0<smallRead k → smallRead k<1 → k= -14 := by decide +kernel
  rw [smallRead_eq (by omega : n≠0)] at lo hi
  exact idx ▸ test i (idx ▸ lo) (idx ▸ hi)

#print axioms affineSmall_chart
#print axioms smallRead_eq
#print axioms old_interval



theorem fraction_prime {x : ℚ} (lo : 0<x) (hi : x<1) : ∃ p : ℕ, p.Prime ∧ padicValRat p x≠0 := by
  have den : x.den≠1 := by
    intro one
    have eq : (x.num:ℚ)=x := by simpa [one] using x.num_div_den
    have h : x.num<1 := by exact_mod_cast eq.trans_lt hi
    have h' := Rat.num_pos.mpr lo
    omega
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd den
  let : Fact p.Prime := ⟨hp⟩
  have num : ¬(p:ℤ)∣x.num := fun h =>
    hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp h) pd)
  have pos : 1≤padicValNat p x.den := (padicValNat_dvd_iff_le x.den_pos.ne').mp (by simpa using pd)
  refine ⟨p,hp,?_⟩
  rw [padicValRat_def,padicValInt.eq_zero_of_not_dvd num]; omega

/-- Distinct positive class-3 readings strictly below one have independent
valuation columns. Only the original ten bounded indices enter this test. -/
theorem signed_readings {A : Finset ℤ} {w : ℤ → ℤ}
    (valid : ∀ k∈A, k%3=1 ∧ 0<readValue k ∧ readValue k<1)
    (rel : ∀ p : ℕ, p.Prime → ∑ k∈A, w k*padicValRat p (readValue k)=0) :
    ∀ k∈A, w k=0 := by
  classical
  intro k ka
  by_contra nz
  let T := A.filter (fun a => w a≠0)
  obtain ⟨n,nt,top⟩ := Finset.exists_max_image T Int.natAbs ⟨k,Finset.mem_filter.mpr ⟨ka,nz⟩⟩
  obtain ⟨na,wn⟩ := Finset.mem_filter.mp nt
  obtain ⟨mod3,lo,hi⟩ := valid n na
  have isolation : ∃ p : ℕ, p.Prime ∧ padicValRat p (readValue n)≠0 ∧
      ∀ j∈T, j≠n → padicValRat p (readValue j)=0 := by
    by_cases large : 16≤n.natAbs
    · obtain ⟨h,hh,arith⟩ := WholeSquareSixShiftClassification.orbit.height
      obtain ⟨D⟩ := arith n mod3 large
      obtain ⟨p,hp,v,other⟩ := isolating_prime hh large (log_large large) (count_large large) D
      refine ⟨p,hp,v,fun j jt ne => other j (valid j (Finset.mem_filter.mp jt).1).1
        ((top j jt).lt_of_ne (fun eq => ne (signed_unique (valid j (Finset.mem_filter.mp jt).1).1 mod3 eq)))⟩
    · obtain ⟨p,hp,nv⟩ := fraction_prime lo hi
      have n14 := old_interval mod3 (by omega) lo hi
      refine ⟨p,hp,nv,fun j jt ne => False.elim (ne ?_)⟩
      obtain ⟨jm,jl,jh⟩ := valid j (Finset.mem_filter.mp jt).1
      exact (old_interval jm ((top j jt).trans (by omega)) jl jh).trans n14.symm
  obtain ⟨p,hp,val,other⟩ := isolation
  have s := rel p hp
  rw [Finset.sum_eq_single_of_mem n na] at s
  · exact mul_ne_zero wn val s
  · intro j ja ne
    by_cases zero : w j=0
    · rw [zero,zero_mul]
    · rw [other j (Finset.mem_filter.mpr ⟨ja,zero⟩) ne,mul_zero]

theorem cut_arithmetic {g : Grid ℤ} (hg : g∈candidates) (r c : I → Bool)
    (three : ∀ e : Cell, cutWeight r c e≠0 → (cells hg e.1 e.2).d=3) (f : ℚ → ℤ) :
    ∑ e : Cell, cutWeight r c e*f ((ratio g e.1 e.2)^3)=0 := by
  classical
  let w := cutWeight r c
  let T := Finset.univ.filter (fun e : Cell => w e≠0)
  let X (e : Cell) := (ratio g e.1 e.2)^3
  have parametrized (e : Cell) : ∃ n : ℤ, ∀ _ : e∈T, n%3=1 ∧ readValue n=X e := by
    by_cases em : e∈T
    · let d := cells hg e.1 e.2
      have read := d.read
      change d.ratio^3+2=(d.d:ℚ)*((d.z:ℚ)/d.b)^3 at read
      rw [show d.d=3 from three e (Finset.mem_filter.mp em).2,show d.ratio=ratio g e.1 e.2 from rep_ratio ..] at read
      obtain ⟨n,h⟩ := WholeSquareSixShiftClassification.orbit.parametrize _ ⟨_,by exact_mod_cast read⟩
      exact ⟨n,fun _ => h⟩
    · exact ⟨1,fun h => (em h).elim⟩
  choose n atIndex using parametrized
  let A := T.image n
  let W (k : ℤ) := ∑ e∈T, if n e=k then w e else 0
  have group (F : ℤ → ℤ) : ∑ k∈A, W k*F k=∑ e∈T, w e*F (n e) := by
    simp only [W,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e em
    rw [Finset.sum_eq_single_of_mem (n e) (Finset.mem_image_of_mem n em)]
    · simp
    · intro k _ ne; rw [if_neg ne.symm,zero_mul]
  have eval (F : ℚ → ℤ) : ∑ k∈A, W k*F (readValue k)=∑ e : Cell, w e*F (X e) := by
    rw [group (fun k => F (readValue k))]
    calc ∑ e∈T, w e*F (readValue (n e)) = ∑ e∈T, w e*F (X e) :=
           Finset.sum_congr rfl (fun e em => by rw [(atIndex e em).2])
         _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun e _ miss => by
           have z : w e=0 := not_ne_iff.mp (fun h => miss (Finset.mem_filter.mpr ⟨Finset.mem_univ e,h⟩))
           rw [z,zero_mul])
  have valid (k : ℤ) (ka : k∈A) : k%3=1 ∧ 0<readValue k ∧ readValue k<1 := by
    obtain ⟨e,em,rfl⟩ := Finset.mem_image.mp ka
    obtain ⟨m,rd⟩ := atIndex e em
    obtain ⟨pos,small⟩ := WholeSquareMixedCubicBand.ratio_range hg e.1 e.2
    exact ⟨m,rd ▸ pow_pos pos 3,rd ▸ pow_lt_one₀ pos.le small (by decide : 3≠0)⟩
  have rel (p : ℕ) (hp : p.Prime) : ∑ k∈A, W k*padicValRat p (readValue k)=0 := by
    let : Fact p.Prime := ⟨hp⟩
    have row {k : Grid ℤ} (hk : k∈candidates) (i : I) :
        padicValRat p ((ratio k i 0)^3)+padicValRat p ((ratio k i 2)^3)=padicValRat p ((ratio k i 1)^3) := by
      rw [←padicValRat.mul (pow_ne_zero 3 (WholeSquareMixedCubicBand.ratio_range hk i 0).1.ne')
        (pow_ne_zero 3 (WholeSquareMixedCubicBand.ratio_range hk i 2).1.ne'),←mul_pow,mul_comm (ratio k i 0),ratio_mul hk]
    exact (eval (padicValRat p)).trans (valuation_cut r c (fun i j => padicValRat p ((ratio g i j)^3)) (row hg) (fun j => by simpa only [ratio_transpose] using row (transposed hg) j))
  change ∑ e : Cell, w e*f (X e)=0
  rw [←eval f]
  exact Finset.sum_eq_zero (fun k ka => by rw [signed_readings valid rel k ka,zero_mul])

def spine (reverse : Bool) : Finset Cell := Finset.univ.filter fun e =>
  if reverse then e.1.val+e.2.val=2 else e.1=e.2

theorem balanced_table : ∀ S : Finset Cell,
    (∀ i, ∃ j, (i,j)∈S) → (∀ j, ∃ i, (i,j)∈S) →
    (S.card=3 ∨ (∃ r c : I, (r=1 ↔ c=1) ∧ S=opposite r c) ∨ S=diagonal 0 ∨ S=diagonal 2) →
    (∀ r c : I → Bool, (∀ e∈S, cutWeight r c e=0) → ∑ e : Cell, cutWeight r c e=0) →
    S=spine false ∨ S=spine true ∨ S=diagonal 0 ∨ S=diagonal 2 := by
  intro S rows cols shape balanced
  let axis (t : I) (keep : Bool) (i : I) : Bool := if keep then decide (i=t) else decide (i≠t)
  have cert : ∀ U : Finset Cell, (∀ i, ∃ j, (i,j)∈U) → (∀ j, ∃ i, (i,j)∈U) →
      (U.card=3 ∨ (∃ r c : I, (r=1 ↔ c=1) ∧ U=opposite r c) ∨ U=diagonal 0 ∨ U=diagonal 2) →
      (U=spine false ∨ U=spine true ∨ U=diagonal 0 ∨ U=diagonal 2) ∨
      ∃ (i j : I) (k : Bool), (∀ e∈U, cutWeight (axis i true) (axis j k) e=0) ∧
        (∑ e : Cell, cutWeight (axis i true) (axis j k) e)≠0 := by
    dsimp only [axis]; decide +kernel
  rcases cert S rows cols shape with good|⟨i,j,k,zeros,non⟩
  · exact good
  · exact (non (balanced _ _ zeros)).elim

/-- Balancing the signed multiplicities of the actual class-3 values leaves
two permutation masks and two diagonal masks. The long-long cell is isolated. -/
theorem plane_four {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ S : Finset Cell, (∀ p : ℕ, p.Prime → ¬p∣6 → (mask hg p).Nonempty → mask hg p=S) ∧
      (∀ e : Cell, e∉S → (cells hg e.1 e.2).d=3) ∧
      (S=spine false ∨ S=spine true ∨ S=diagonal 0 ∨ S=diagonal 2) := by
  obtain ⟨S,_,masks,fixed,rows,cols,pattern⟩ := fixed_three hg plane
  refine ⟨S,masks,fixed,balanced_table S rows cols pattern (fun r c hz => ?_)⟩
  have eq := cut_arithmetic hg r c (fun e nz => fixed e (fun h => nz (hz e h))) (fun _ => 1)
  simpa only [mul_one] using eq

#print axioms fraction_prime
#print axioms signed_readings
#print axioms cut_arithmetic
#print axioms balanced_table
#print axioms plane_four



def centerAxis (i : I) := decide (i=1)

/-- The four arms are class-3 rectangles. Their two unordered pairs of
cross ratios agree over the rationals. -/
theorem center_arms {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    (∀ e : Cell, (e∈opposite 1 1) → (cells hg e.1 e.2).d=3) ∧
    ((ratio g 1 0=ratio g 0 1 ∧ ratio g 1 2=ratio g 2 1) ∨
     (ratio g 1 0=ratio g 2 1 ∧ ratio g 1 2=ratio g 0 1)) := by
  obtain ⟨S,_,fixed,shapes⟩ := plane_four hg plane
  have off : ∀ s : Finset Cell, (s=spine false ∨ s=spine true ∨ s=diagonal 0 ∨ s=diagonal 2) →
      ∀ e∈opposite 1 1, e∉s := by decide +kernel
  have three (e : Cell) (h : e∈opposite 1 1) := fixed e (off S shapes e h)
  have cut : ∀ e : Cell, cutWeight centerAxis centerAxis e≠0 → e∈opposite 1 1 := by decide
  refine ⟨three,?_⟩
  let X (i j : I) := (ratio g i j)^3
  have first : X 1 0=X 0 1 ∨ X 1 0=X 2 1 := by
    by_contra! h
    let f (z : ℚ) : ℤ := if z=X 1 0 then 1 else 0
    have eq := cut_arithmetic hg centerAxis centerAxis (fun e nz => three e (cut e nz)) f
    have expand (F : Grid ℤ) : (∑ e : Cell, cutWeight centerAxis centerAxis e*F e.1 e.2)=F 0 1+F 2 1-F 1 0-F 1 2 := by
      rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_three,cutWeight,centerAxis,signAt,show (2:I)≠1 by decide] <;> ring
    have tally := (expand (fun i j => f (X i j))).symm.trans eq
    have bad : f (X 1 0)=1 := if_pos rfl
    have no1 : f (X 0 1)=0 := if_neg h.1.symm
    have no2 : f (X 2 1)=0 := if_neg h.2.symm
    rw [bad,no1,no2] at tally
    have nonneg : 0≤f (X 1 2) := by dsimp [f]; split_ifs <;> omega
    omega
  have pos (i j : I) := (WholeSquareMixedCubicBand.ratio_range hg i j).1.ne'
  have r := ratio_mul hg 1
  have k : ratio g 2 1*ratio g 0 1=ratio g 1 1 := by simpa only [ratio_transpose] using ratio_mul (transposed hg) 1
  have mul := r.trans k.symm
  rcases first with a|a
  · have eq := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective a
    refine Or.inl ⟨eq,?_⟩
    rw [eq] at mul; exact mul_right_cancel₀ (pos 0 1) mul
  · have eq := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective a
    refine Or.inr ⟨eq,?_⟩
    rw [eq,mul_comm (ratio g 2 1)] at mul; exact mul_right_cancel₀ (pos 2 1) mul

/-- The two surviving rational equalities are exactly the even or odd
transversal-product ties of the original grid. -/
theorem plane_tie {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    (ratio g 2 0=ratio g 0 2 ∧ WholeSquareCyclicGrowth.b g=WholeSquareCyclicGrowth.c g) ∨
    (ratio g 2 2=ratio g 0 0 ∧ WholeSquareCyclicGrowth.x g=WholeSquareCyclicGrowth.y g) := by
  have k (j : I) : ratio g 2 j*ratio g 0 j=ratio g 1 j := by simpa only [ratio_transpose] using ratio_mul (transposed hg) j
  have pos (i j : I) := (WholeSquareMixedCubicBand.ratio_range hg i j).1.ne'
  have root (i j : I) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  rcases (center_arms hg plane).2 with ⟨a,_⟩|⟨a,_⟩
  · rw [←k,←ratio_mul hg] at a
    have eq := mul_right_cancel₀ (pos 0 0) a
    refine Or.inl ⟨eq,?_⟩
    change (g 0 1:ℚ)*g 1 2/(g 0 2*g 1 1)=(g 1 0:ℚ)*g 2 1/(g 1 1*g 2 0) at eq
    field_simp [root] at eq
    change g 0 2*g 1 0*g 2 1=g 2 0*g 0 1*g 1 2
    apply Int.cast_injective (α:=ℚ); push_cast
    linear_combination -eq
  · rw [←k,←ratio_mul hg] at a
    rw [mul_comm (ratio g 2 0)] at a
    have eq := (mul_right_cancel₀ (pos 2 0) a).symm
    refine Or.inr ⟨eq,?_⟩
    change (g 0 0:ℚ)*g 1 1/(g 0 1*g 1 0)=(g 1 1:ℚ)*g 2 2/(g 1 2*g 2 1) at eq
    field_simp [root] at eq
    change g 0 1*g 1 0*g 2 2=g 0 0*g 1 2*g 2 1
    apply Int.cast_injective (α:=ℚ); push_cast
    linear_combination -eq

/-- Every plane is confined to the equal-cross-ratio locus of two distinct
class-3 rectangles. This is an equality over the rationals. -/
theorem repeated_ratio {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    ∃ e f : Cell, e≠f ∧ (cells hg e.1 e.2).d=3 ∧ (cells hg f.1 f.2).d=3 ∧ ratio g e.1 e.2=ratio g f.1 f.2 := by
  obtain ⟨fixed,matches'⟩ := center_arms hg plane
  rcases matches' with ⟨same,_⟩|⟨same,_⟩
  · exact ⟨(1,0),(0,1),by decide,fixed _ (by decide),fixed _ (by decide),same⟩
  · exact ⟨(1,0),(2,1),by decide,fixed _ (by decide),fixed _ (by decide),same⟩

#print axioms valuation_cut
#print axioms repeated_ratio
#print axioms center_arms
#print axioms plane_tie



theorem even_shift (x : ShiftRep) : 2∣x.d ↔ 2∣x.a := by
  have test : ∀ a b d z : ZMod 4, a^3+2*b^3=d*z^3 → ¬(2*a=0 ∧ 2*b=0) → (2*d=0 ↔ 2*a=0) := by decide
  have parity (n : ℕ) : 2*(n:ZMod 4)=0 ↔ 2∣n := by
    have e : (((2*n:ℕ):ZMod 4)=0) ↔ 4∣2*n := ZMod.natCast_eq_zero_iff .. 
    push_cast at e; rw [e]; omega
  rw [←parity,←parity]
  exact test _ _ _ _ (x.reduction 4) (fun h => x.no_common Nat.prime_two ((parity _).mp h.1) ((parity _).mp h.2))

theorem plane_odd {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) : ∀ i j, ¬2∣(cells hg i j).d := by
  let c := cells hg
  have arm := (center_arms hg plane).1
  have d0 : (c 1 0).d=3 := arm (1,0) (by decide)
  have d2 : (c 1 2).d=3 := arm (1,2) (by decide)
  have odd0 : ¬2∣(c 1 0).d := by rw [d0]; decide
  have odd2 : ¬2∣(c 1 2).d := by rw [d2]; decide
  have center : ¬2∣(c 1 1).d := by
    intro even
    have a1 := (even_shift _).mp even
    have b1 := (c 1 1).den_unit Nat.prime_two even
    have d : 2∣(c 1 2).a*(c 1 0).a*(c 1 1).b := by
      rw [show (c 1 2).a*(c 1 0).a*(c 1 1).b=_ from row_product hg 1]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a1 _) _
    rcases Nat.prime_two.dvd_mul.mp d with o|o
    · rcases Nat.prime_two.dvd_mul.mp o with a|a
      · exact odd2 ((even_shift _).mpr a)
      · exact odd0 ((even_shift _).mpr a)
    · exact b1 o
  have zero {i j : I} (h : ¬2∣(c i j).d) : digit (c i j) 2=0 := by
    unfold digit; rw [Nat.factorization_eq_zero_of_not_dvd h]; rfl
  intro i j even
  have non := (mem_mask hg Nat.prime_two (i,j)).mp (by simpa [mask] using even)
  have diff : digit (c i j) 2≠digit (c 1 0) 2 := by rw [zero odd0]; exact non
  have eq := distinguish hg plane Nat.prime_two (u:=(i,j)) (v:=(1,0)) diff (s:=(1,1)) (t:=(1,0))
    ((zero center).trans (zero odd0).symm)
  obtain ⟨S,masks,_,shapes⟩ := plane_four hg plane
  obtain ⟨p,hp,good,active⟩ := good_exists hg
  have inside : (1,1)∈S := by rcases shapes with h|h|h|h <;> rw [h] <;> decide
  have divisor : p∣(c 1 1).d := by simpa [mask,c] using (show (1,1)∈mask hg p by rw [masks p hp good active]; exact inside)
  change (c 1 1).d=(c 1 0).d at eq
  rw [eq,d0] at divisor
  exact good (divisor.trans (by decide))

def degree (s : I → Bool) : ℕ := (if s 2 then 1 else 0)+(if s 0 then 1 else 0)+(if s 1 then 1 else 0)

theorem line_power (c : I → ShiftRep) (s : I → Bool) (bound : degree s<3) {d : ℕ} (nz : d≠0)
    (odd : ∀ j, ¬2∣(c j).d) (three : ∀ j, 3∣(c j).d)
    (supp : ∀ p : ℕ, p.Prime → ¬p∣6 → ∀ j, p∣(c j).d ↔ p∣d ∧ s j=true) :
    lineClass c=(goodRad d)^degree s := by
  apply Nat.eq_of_factorization_eq (part_pos _ (· % 3) (by decide)).ne' (pow_ne_zero _ (goodRad_ne _))
  intro p
  by_cases hp : p.Prime
  · change (remainder (bandRad (c 2) (c 0) (c 1))).factorization p=((goodRad d)^degree s).factorization p
    rw [remainder_digit,Nat.factorization_pow,Finsupp.smul_apply,goodRad_digit d p hp nz]
    simp only [bandRad,Nat.factorization_mul (mul_ne_zero (primeRad_ne _) (primeRad_ne _)) (primeRad_ne _),
      Nat.factorization_mul (primeRad_ne _) (primeRad_ne _),Finsupp.add_apply,
      primeRad_digit _ _ hp (c 2).d_ne,primeRad_digit _ _ hp (c 0).d_ne,primeRad_digit _ _ hp (c 1).d_ne]
    by_cases good : p∣6
    · rcases hp.dvd_mul.mp (show p∣2*3 from good) with two|tr
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two] at *; simp [odd]
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp tr] at *; simp [three]
    · by_cases pd : p∣d
      · simp only [supp p hp good,pd,good,not_false_eq_true,and_self,true_and,if_true,smul_eq_mul,mul_one]
        exact Nat.mod_eq_of_lt bound
      · simp [supp p hp good,pd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Every band is exactly P or P² according to its marked degree.
All five gcds on the center row or column are P. -/
theorem exact_crossings {g : Grid ℤ} (hg : g∈candidates) (plane : Plane (cells hg)) :
    let P := goodRad (cells hg 1 1).d
    1<P ∧ (∀ i j, P∣crossing hg i j) ∧ (∀ j, crossing hg 1 j=P ∧ crossing hg j 1=P) ∧
    (∀ i, (lineClass (cells hg i)=P ∨ lineClass (cells hg i)=P^2) ∧
      (lineClass (cells (transposed hg) i)=P ∨ lineClass (cells (transposed hg) i)=P^2)) ∧
    P<(cells hg 1 1).b^3 ∧ (P:ℤ)<(g 2 2)^6 := by
  classical
  let d := (cells hg 1 1).d
  let P := goodRad d
  obtain ⟨S,masks,_,shapes⟩ := plane_four hg plane
  let r (i j : I) := decide ((i,j)∈S)
  let t (j i : I) := r i j
  have table : ∀ U : Finset Cell, (U=spine false ∨ U=spine true ∨ U=diagonal 0 ∨ U=diagonal 2) →
      let f (i j : I) := decide ((i,j)∈U)
      (1,1)∈U ∧ degree (f 1)=1 ∧ degree (fun i => f i 1)=1 ∧
      ∀ i, (degree (f i)=1 ∨ degree (f i)=2) ∧ (degree (fun j => f j i)=1 ∨ degree (fun j => f j i)=2) := by decide +kernel
  obtain ⟨center,rm,cm,ds⟩ := table S shapes
  have supp (p : ℕ) (hp : p.Prime) (good : ¬p∣6) (i j : I) : p∣(cells hg i j).d ↔ p∣d ∧ r i j=true := by
    have dv (a b : I) : p∣(cells hg a b).d ↔ (a,b)∈mask hg p := by simp [mask]
    change _ ↔ p∣(cells hg 1 1).d ∧ decide ((i,j)∈S)=true
    rw [dv,dv,decide_eq_true_eq]
    by_cases present : (mask hg p).Nonempty
    · rw [masks p hp good present]; simp [center]
    · simp [Finset.not_nonempty_iff_eq_empty.mp present]
  have three (i j : I) : 3∣(cells hg i j).d := by
    have v : digit (cells hg i j) 3≠0 := by rw [plane_three hg plane]; decide
    simpa [mask] using (mem_mask hg Nat.prime_three (i,j)).mpr v
  have row (i : I) : lineClass (cells hg i)=P^degree (r i) := line_power _ _ (by have := (ds i).1; change degree (r i)=1 ∨ degree (r i)=2 at this; omega)
    (cells hg 1 1).d_ne (plane_odd hg plane i) (three i) (fun p hp good j => supp p hp good i j)
  have col (j : I) : lineClass (cells (transposed hg) j)=P^degree (t j) := by
    apply line_power _ _ (by have := (ds j).2; change degree (t j)=1 ∨ degree (t j)=2 at this; omega) (cells hg 1 1).d_ne
    · intro i; rw [cells_transpose]; exact plane_odd hg plane i j
    · intro i; rw [cells_transpose]; exact three i j
    · intro p hp good i; rw [cells_transpose]; exact supp p hp good i j
  have menu (i : I) : (lineClass (cells hg i)=P ∨ lineClass (cells hg i)=P^2) ∧
      (lineClass (cells (transposed hg) i)=P ∨ lineClass (cells (transposed hg) i)=P^2) := by
    obtain ⟨rdeg,cdeg⟩ := ds i
    change degree (r i)=1 ∨ degree (r i)=2 at rdeg
    change degree (t i)=1 ∨ degree (t i)=2 at cdeg
    rw [row,col]
    constructor
    · rcases rdeg with h|h <;> simp [h]
    · rcases cdeg with h|h <;> simp [h]
  have middleR : lineClass (cells hg 1)=P := by rw [row,show degree (r 1)=1 from rm,pow_one]
  have middleC : lineClass (cells (transposed hg) 1)=P := by rw [col,show degree (t 1)=1 from cm,pow_one]
  have divides {v : ℕ} (h : v=P ∨ v=P^2) : P∣v := h.elim (fun e => e ▸ dvd_refl _) (fun e => e ▸ dvd_pow_self _ (by decide))
  have all (i j : I) : P∣crossing hg i j := Nat.dvd_gcd (divides (menu i).1) (divides (menu j).2)
  have exactg (j : I) : crossing hg 1 j=P ∧ crossing hg j 1=P := by
    unfold crossing
    rw [middleR,middleC]
    exact ⟨Nat.gcd_eq_left (divides (menu j).2),Nat.gcd_eq_right (divides (menu j).1)⟩
  obtain ⟨p,prime,good,active⟩ := good_exists hg
  have divd : p∣d := by
    simpa [mask,d] using (show (1,1)∈mask hg p by rw [masks p prime good active]; exact center)
  have pd : p∣P := Nat.dvd_of_factorization_pos (by
    change (goodRad d).factorization p≠0; rw [goodRad_digit _ _ prime (cells hg 1 1).d_ne,if_pos ⟨divd,good⟩]; decide)
  have gt := prime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (goodRad_ne d)) pd)
  have hp3 : 3*P∣d := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) (goodRad_ne _)) (cells hg 1 1).d_ne).mp
    intro p; by_cases pp : p.Prime
    · rw [Nat.factorization_mul (by decide : 3≠0) (goodRad_ne _),Finsupp.add_apply,goodRad_digit _ _ pp (cells hg 1 1).d_ne]
      by_cases p3 : p=3
      · subst p; simp [Nat.prime_three.factorization_self]; exact pp.factorization_pos_of_dvd (cells hg 1 1).d_ne (three 1 1)
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => p3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left pp.ne_one)),zero_add]
        split_ifs with h
        · exact pp.factorization_pos_of_dvd (cells hg 1 1).d_ne h.1
        · omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  obtain ⟨size,denom⟩ := class_height hg 1 1
  have bh : P<(cells hg 1 1).b^3 := by have := Nat.le_of_dvd (Nat.pos_of_ne_zero (cells hg 1 1).d_ne) hp3; change d<3*(cells hg 1 1).b^3 at size; omega
  have z : ((cells hg 1 1).b:ℤ)^3≤((g 2 2)^2)^3 := pow_le_pow_left₀ (by positivity) denom 3
  exact ⟨gt,all,exactg,menu,bh,(show (P:ℤ)<((cells hg 1 1).b:ℤ)^3 by exact_mod_cast bh).trans_le (z.trans_eq (by ring))⟩

#print axioms even_shift
#print axioms plane_odd
#print axioms line_power
#print axioms exact_crossings


#print axioms four_patterns
#print axioms path_table
#print axioms path_only_diagonal
#print axioms opposite_center
#print axioms plane_patterns

#print axioms plane_three

#print axioms mem_mask
#print axioms kernel_line
#print axioms fiber_one
#print axioms plane_masks
#print axioms plane_shape

#print axioms three_nine
#print axioms small_tag
#print axioms small_line
#print axioms good_exists

#print axioms residues
#print axioms four_hits

#print axioms rectangle_relation
#print axioms cube_ratio
#print axioms integral_relations
#print axioms complete_line
#print axioms five_positions
#print axioms table_lines
#print axioms table_certificate
end OMA.SemiMagicCubes.WholeSquareSixShiftGlobal

