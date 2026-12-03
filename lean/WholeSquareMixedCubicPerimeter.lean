import WholeSquareMixedCubicGrid
import WholeSquareTwistMenuDescentStripEscape
import WholeSquareTwistMenuDescent

/-! Mixed cube classes of a rational eight-root perimeter. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicPerimeter

open ResearchClaims
open WholeSquareMixedCubicBand (lo hi InMenu)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareTwistCouplingEscape (Strip D FaltingsInput Recurrent digit many_primes private_gap full_completions_finite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open scoped BigOperators

abbrev I := Fin 3
abbrev Cell := I × I

def anchors (b : ℚ) : Fin 2 → ℚ := ![b,1]
def gaps (b x : ℚ) : I → ℚ := ![D b x,D 1 x,b^3-1]
def mixed (X Z : ℚ) (i j : I) := gaps 9 X i * gaps 10 Z j
def missing (X Z : ℚ) := X^3+Z^3-1

abbrev roots := WholeSquareTwistMenuDescentStrip.eightRoots

def values (X Z : ℚ) : Grid ℚ :=
  fun i j => (![1,9^3,X^3] : I → ℚ) i + (![1,10^3,Z^3] : I → ℚ) j - 1

def vertical (f : Grid ℚ) (i : I) := f (hi i) 0-f (lo i) 0
def horizontal (f : Grid ℚ) (j : I) := f 0 (hi j)-f 0 (lo j)

def Additive (f : Grid ℚ) : Prop :=
  ∀ i j, f i j+f 0 0=f i 0+f 0 j

theorem perimeter_gaps (X Z : ℚ) :
    Additive (values X Z) ∧ vertical (values X Z) = gaps 9 X ∧
      horizontal (values X Z) = gaps 10 Z ∧ values X Z 2 2=missing X Z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    simp only [values, Matrix.cons_val_zero]
    ring
  · funext i
    fin_cases i <;> norm_num [vertical,values,gaps,lo,hi,D,Matrix.cons_val_two]
  · funext j
    fin_cases j <;> norm_num [horizontal,values,gaps,lo,hi,D,Matrix.cons_val_two]
  · norm_num [values,missing,Matrix.cons_val_two]

private theorem cb : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

theorem eight_cells {X Y Z W : ℚ} (xl : 12 < X) (xu : X < 20)
    (zl : 22 < Z) (xy : Y^3=X^3+999) (zw : W^3=Z^3+728) :
    (∀ i j, 0 < values X Z i j) ∧ (values X Z).Injective2 ∧
    ∀ i j, (i,j) ≠ ((2,2):Cell) →
      0 < roots X Y Z W i j ∧ (roots X Y Z W i j)^3=values X Z i j := by
  have xcl := cb xl
  have xcu := cb xu
  have zcl := cb zl
  norm_num at xcl xcu zcl
  have XY : X < Y := cb.lt_iff_lt.mp (by linarith only [xy])
  have ZW : Z < W := cb.lt_iff_lt.mp (by linarith only [zw])
  have pos (i j : I) : 0 < values X Z i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [values,Matrix.cons_val_two] <;> linarith only [xcl,zcl]
  refine ⟨pos,?_,?_⟩
  · intro i k j l eq
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      first
      | exact ⟨rfl,rfl⟩
      | (exfalso
         norm_num [values,Matrix.cons_val_two] at eq <;>
           linarith only [eq,xcl,xcu,zcl])
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim |
      (constructor
       · norm_num [roots,WholeSquareTwistMenuDescentStrip.eightRoots,
           Matrix.cons_val_two] <;> linarith only [xl,zl,XY,ZW]
       · norm_num [roots,WholeSquareTwistMenuDescentStrip.eightRoots,values,
           Matrix.cons_val_two,xy,zw] <;> ring)

def UnitOutside (B : Finset ℕ) (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p∉B → padicValRat p q=0

theorem finite_unit_support {T : Set ℚ} (ft : T.Finite) :
    ∃ B : Finset ℕ, ∀ t ∈ T, UnitOutside B t := by
  classical
  let f (t : ℚ) := t.num.natAbs.primeFactors ∪ t.den.primeFactors
  refine ⟨ft.toFinset.biUnion f,?_⟩
  intro t ht p hp off
  have : Fact p.Prime := ⟨hp⟩
  have no : p∉f t := fun h => off (Finset.mem_biUnion.mpr ⟨t,ft.mem_toFinset.mpr ht,h⟩)
  by_cases z : t=0
  · simp [z]
  have tn : t.num≠0 := by
    intro e
    apply z
    rw [←Rat.num_div_den t,e,Int.cast_zero,zero_div]
  have un : ¬ (p:ℤ) ∣ t.num := by
    intro d
    exact no (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp,Int.ofNat_dvd_left.mp d,Int.natAbs_ne_zero.mpr tn⟩))
  have ud : ¬ (p:ℤ) ∣ (t.den:ℤ) := by
    intro d
    exact no (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,Int.natCast_dvd_natCast.mp d,t.den_ne_zero⟩))
  have en : (t.num:ℚ)≠0 := by exact_mod_cast tn
  have ed : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  conv_lhs => rw [←Rat.num_div_den t]
  rw [padicValRat.div en ed,←Int.cast_natCast,padicValRat.of_int,padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd un,padicValInt.eq_zero_of_not_dvd ud]
  norm_num

theorem outside_menu {T : Set ℚ} {B : Finset ℕ} (support : ∀ t∈T, UnitOutside B t)
    {p : ℕ} (hp : p.Prime) (out : p∉B) {q : ℚ} (qn : q≠0)
    (v : padicValRat p q % 3 ≠ 0) : ¬InMenu T q := by
  rintro ⟨t,tm,u,un,e⟩
  have : Fact p.Prime := ⟨hp⟩
  have tn : t≠0 := by
    intro z
    simp [z] at e
    exact qn e
  apply v
  rw [e,padicValRat.mul tn (pow_ne_zero _ un),support t tm p hp out,padicValRat.pow]
  push_cast
  omega

def CubeAt (p : ℕ) (q : ℚ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∃ w : ℚ_[p], w^3=(q:ℚ_[p])

def CubesAt (S : Finset ℕ) (q : ℚ) : Prop := ∀ p∈S, p.Prime → CubeAt p q

/-- The two open-neighborhood recurrence inputs, applied successively.
B₀ excludes bad primes for the fixed seed, including both moving gaps
of the second rational seed used at the first witness primes. -/
def StripNeighbourhoods (B₀ : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, ∃ U : Set ℚ, U.Nonempty ∧ Recurrent U (anchors 9) ∧
    (∀ X∈U, 12<X ∧ X<20 ∧ Strip 999 X) ∧
    ∀ X∈U, ∀ P : Finset ℕ,
      (∀ p∈P, p.Prime ∧ p∉B₀ ∧ ∃ i : Fin 2, digit (anchors 9) X p i≠0) →
      ∃ V : Set ℚ, V.Nonempty ∧ Recurrent V (anchors 10) ∧
        ∀ Z∈V, 22<Z ∧ Z<30 ∧ Strip 728 Z ∧ CubesAt (S∪P) (missing X Z) ∧
          ∀ p∈P, ∀ j, padicValRat p (gaps 10 Z j)=0

private def slot (i : Fin 2) (j : I) : Fin 6 := ⟨3*i.val+j.val, by omega⟩
private def label (k : Fin 6) : Fin 2 := if k.val<3 then 0 else 1

private theorem slot_label (i : Fin 2) (j : I) : label (slot i j)=i := by
  fin_cases i <;> fin_cases j <;> decide

theorem slot_unique (i k : Fin 2) (j l : I) (h : slot i j=slot k l) : i=k ∧ j=l := by
  have e : 3*i.val+j.val=3*k.val+l.val := congrArg Fin.val h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem fixed_or_moving (i : I) : i=2 ∨ ∃ k : Fin 2, i=k.castSucc := by
  fin_cases i
  · exact Or.inr ⟨0,rfl⟩
  · exact Or.inr ⟨1,rfl⟩
  · exact Or.inl rfl

/-- The selected witness at each nonfixed card. The value at the
fixed card is unused. -/
def assigned (p : Fin 6 → ℕ) (q : Fin 2 → ℕ) (x : Cell) :=
  (![fun j => p (slot 0 j),fun j => p (slot 1 j),![q 0,q 1,q 0]] : Grid ℕ) x.1 x.2

private theorem assigned_row (p : Fin 6 → ℕ) (q : Fin 2 → ℕ) (k : Fin 2) (j : I) :
    assigned p q (k.castSucc,j)=p (slot k j) := by fin_cases k <;> rfl

private theorem assigned_col (p : Fin 6 → ℕ) (q : Fin 2 → ℕ) (k : Fin 2) :
    assigned p q (2,k.castSucc)=q k := by fin_cases k <;> rfl

theorem distinct_witnesses {p : Fin 6 → ℕ} {q : Fin 2 → ℕ}
    (pi : Function.Injective p) (qi : Function.Injective q)
    (disj : ∀ k l, q k ≠ p l) :
    Set.InjOn (assigned p q) {x : Cell | x ≠ (2,2)} := by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk eq
  have roles (i j : I) (ne : (i,j) ≠ ((2,2):Cell)) :
      (∃ o : Fin 2, (i,j)=(o.castSucc,j)) ∨
      (∃ o : Fin 2, (i,j)=(2,o.castSucc)) := by
    rcases fixed_or_moving i with rfl|⟨o,rfl⟩
    · rcases fixed_or_moving j with rfl|⟨o,rfl⟩
      · exact (ne rfl).elim
      · exact Or.inr ⟨o,rfl⟩
    · exact Or.inl ⟨o,rfl⟩
  rcases roles i j hi with ⟨a,rx⟩|⟨a,rx⟩ <;>
    rcases roles k l hk with ⟨b,ry⟩|⟨b,ry⟩ <;> rw [rx,ry] at eq ⊢
  · rw [assigned_row,assigned_row] at eq
    obtain ⟨ab,jl⟩ := slot_unique _ _ _ _ (pi eq)
    rw [ab,jl]
  · rw [assigned_row,assigned_col] at eq
    exact (disj _ _ eq.symm).elim
  · rw [assigned_col,assigned_row] at eq
    exact (disj _ _ eq).elim
  · rw [assigned_col,assigned_col] at eq
    rw [qi eq]

theorem gap_digit (b x : ℚ) (p : ℕ) (k : Fin 2) :
    padicValRat p (gaps b x k.castSucc)%3=digit (anchors b) x p k := by
  fin_cases k <;> rfl

theorem gaps_pos {b x : ℚ} (b1 : 1 < b) (bx : b < x) (i : I) : 0 < gaps b x i := by
  fin_cases i
  · exact sub_pos.mpr (cb bx)
  · exact sub_pos.mpr (cb (b1.trans bx))
  · change 0 < b^3-1
    have e := cb b1
    norm_num at e
    linarith

theorem digit_to_mixed {p : ℕ} (hp : p.Prime) {A B : ℚ}
    (an : A≠0) (bn : B≠0) (a : padicValRat p A%3≠0)
    (b : padicValRat p B=0) :
    padicValRat p (A*B)%3≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  rwa [padicValRat.mul an bn,b,add_zero]

/-- Three private witness slots for each moving row gap, and one slot
for each moving column gap on the remaining row. -/
theorem nine_labels {X Z : ℚ} (xp : 9<X) (zp : 10<Z)
    {B : Finset ℕ} (p : Fin 6 → ℕ) (q : Fin 2 → ℕ)
    (pv : ∀ k, (p k).Prime ∧ p k∉B ∧ digit (anchors 9) X (p k) (label k)≠0)
    (qh : ∀ k, (q k).Prime ∧ q k∉B ∧ digit (anchors 10) Z (q k) k≠0)
    (pch : ∀ k j, padicValRat (p k) (gaps 10 Z j)=0)
    (qcv : ∀ k i, padicValRat (q k) (gaps 9 X i)=0) :
    mixed X Z 2 2=727272 ∧ ∀ i j, (i,j)≠((2,2):Cell) →
      let r := assigned p q (i,j)
      r.Prime ∧ r∉B ∧ padicValRat r (mixed X Z i j)%3≠0 := by
  refine ⟨by norm_num [mixed,gaps,Matrix.cons_val_two],?_⟩
  intro i j ne
  rcases fixed_or_moving i with h|⟨k,rfl⟩
  · subst i
    rcases fixed_or_moving j with h|⟨k,rfl⟩
    · exact (ne (by rw [h])).elim
    · dsimp only
      rw [assigned_col]
      obtain ⟨pp,out,dd⟩ := qh k
      refine ⟨pp,out,?_⟩
      rw [mixed,mul_comm]
      exact digit_to_mixed pp (gaps_pos (by norm_num) zp _).ne'
        (gaps_pos (by norm_num) xp _).ne' (by rwa [gap_digit]) (qcv k 2)
  · dsimp only
    rw [assigned_row]
    obtain ⟨pp,out,dd⟩ := pv (slot k j)
    rw [slot_label] at dd
    refine ⟨pp,out,?_⟩
    exact digit_to_mixed pp (gaps_pos (by norm_num) xp _).ne'
      (gaps_pos (by norm_num) zp _).ne' (by rwa [gap_digit]) (pch _ j)

private theorem active (b x : ℚ) (b1 : 1<b) (bx : b<x) (k : Fin 2) :
    D (anchors b k) x≠0 := by
  fin_cases k
  · exact (sub_pos.mpr (cb bx)).ne'
  · exact (sub_pos.mpr (cb (b1.trans bx))).ne'

private theorem anchor_pos (b : ℚ) (bp : 0<b) (k : Fin 2) : 0<anchors b k := by
  fin_cases k
  · exact bp
  · exact zero_lt_one

theorem rational_perimeter_escape (F : FaltingsInput) (SF : ShiftFiniteness)
    {B₀ : Finset ℕ} (adelic : StripNeighbourhoods B₀)
    (S K : Finset ℕ) {T : Set ℚ} (ft : T.Finite) :
    ∃ X Y Z W : ℚ, ∃ witness : Cell → ℕ,
      Set.InjOn witness {x : Cell | x≠(2,2)} ∧
      (∀ i j, 0<values X Z i j) ∧ (values X Z).Injective2 ∧ Additive (values X Z) ∧
      (∀ i j, (i,j)≠((2,2):Cell) →
        0<roots X Y Z W i j ∧ (roots X Y Z W i j)^3=values X Z i j) ∧
      CubesAt S (missing X Z) ∧ (¬∃ z : ℚ, z^3=missing X Z) ∧
      mixed X Z 2 2=727272 ∧
      (∀ i j, (i,j)≠((2,2):Cell) →
        ¬InMenu T (mixed X Z i j) ∧
        let p := witness (i,j)
        p.Prime ∧ p∉(S∪K) ∧ padicValRat p (mixed X Z i j)%3≠0) := by
  obtain ⟨C,cunit⟩ := finite_unit_support ft
  let B := (S∪K) ∪ (B₀∪C)
  obtain ⟨U,un,ur,uv,right⟩ := adelic S
  have ux : ∀ X∈U, Strip 999 X ∧ ∀ k, D (anchors 9 k) X≠0 := by
    intro X hX
    exact ⟨(uv X hX).2.2,active 9 X (by norm_num) (by linarith only [(uv X hX).1])⟩
  obtain ⟨X,hX,p,pi,pv⟩ := many_primes F (by norm_num : (0:ℚ)<999)
    (anchor_pos 9 (by norm_num)) un ux ur B label
  let P := Finset.univ.image p
  have pm : ∀ r∈P, r.Prime ∧ r∉B₀ ∧ ∃ i : Fin 2, digit (anchors 9) X r i≠0 := by
    intro r hr
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(pv k).1,fun e => (pv k).2.1 (Finset.mem_union_right _ (Finset.mem_union_left _ e)),
      label k,(pv k).2.2⟩
  obtain ⟨V,vn,vr,vv⟩ := right X hX P pm
  have vz : ∀ Z∈V, Strip 728 Z ∧ ∀ k, D (anchors 10 k) Z≠0 := by
    intro Z hZ
    exact ⟨(vv Z hZ).2.2.1,active 10 Z (by norm_num) (by linarith only [(vv Z hZ).1])⟩
  obtain ⟨G,gu⟩ := finite_unit_support (Set.finite_range (gaps 9 X))
  obtain ⟨Z₀,h₀,q,qi,q₀⟩ := many_primes F (by norm_num : (0:ℚ)<728)
    (anchor_pos 10 (by norm_num)) vn vz vr (B∪(P∪G)) (fun k : Fin 2 => k)
  let Q := Finset.univ.image q
  have infinite := vr Z₀ h₀ Q
  have xl := (uv X hX).1
  have xp : 9<X := by linarith only [xl]
  let full := {Z : ℚ | Strip 728 Z ∧ ∃ z : ℚ, z^3=missing X Z}
  have ff : full.Finite := full_completions_finite SF xp
  obtain ⟨Z,⟨hZ,hfreeze⟩,off⟩ :
      ∃ Z ∈ {Z ∈ V | ∀ r∈Q, digit (anchors 10) Z r=digit (anchors 10) Z₀ r}, Z∉full := by
    by_contra! h
    exact infinite (ff.subset h)
  obtain ⟨Y,xy⟩ := (uv X hX).2.2
  obtain ⟨W,zw⟩ := (vv Z hZ).2.2.1
  have zl := (vv Z hZ).1
  have zp : 10<Z := by linarith only [zl]
  obtain ⟨pos,inj,eight⟩ := eight_cells xl (uv X hX).2.1 zl xy zw
  have qh (k : Fin 2) : (q k).Prime ∧ q k∉B ∧ digit (anchors 10) Z (q k) k≠0 := by
    have e := congrFun (hfreeze _ (Finset.mem_image_of_mem q (Finset.mem_univ k))) k
    exact ⟨(q₀ k).1,fun a => (q₀ k).2.1 (Finset.mem_union_left _ a),e ▸ (q₀ k).2.2⟩
  have pch (k : Fin 6) (j : I) : padicValRat (p k) (gaps 10 Z j)=0 :=
    (vv Z hZ).2.2.2.2 _ (Finset.mem_image_of_mem p (Finset.mem_univ k)) j
  have qcv (k : Fin 2) (i : I) : padicValRat (q k) (gaps 9 X i)=0 :=
    gu _ ⟨i,rfl⟩ _ (q₀ k).1
      (fun a => (q₀ k).2.1 (Finset.mem_union_right _ (Finset.mem_union_right _ a)))
  obtain ⟨core,others⟩ := nine_labels xp zp p q pv qh pch qcv
  have disj (k : Fin 2) (l : Fin 6) : q k≠p l := by
    intro e
    exact (q₀ k).2.1 (Finset.mem_union_right _ (Finset.mem_union_left _
      (e ▸ Finset.mem_image_of_mem p (Finset.mem_univ l))))
  refine ⟨X,Y,Z,W,assigned p q,distinct_witnesses pi qi disj,
    pos,inj,(perimeter_gaps X Z).1,eight,?_,
    fun hc => off ⟨(vz Z hZ).1,hc⟩,core,?_⟩
  · intro r hr prime
    exact (vv Z hZ).2.2.2.1 r (Finset.mem_union_left _ hr) prime
  · intro i j ne
    obtain ⟨rp,out,dd⟩ := others i j ne
    have nz : mixed X Z i j≠0 :=
      mul_ne_zero (gaps_pos (by norm_num) xp _).ne' (gaps_pos (by norm_num) zp _).ne'
    exact ⟨outside_menu cunit rp
      (fun a => out (Finset.mem_union_right _ (Finset.mem_union_right _ a))) nz dd,
      rp,(fun a => out (Finset.mem_union_left _ a)),dd⟩

/-- The oriented difference of the two opposite-parity transversal
products of cube values which intersect at (i,j). -/
def edgeValue (f : Grid ℚ) (i j : I) :=
  f i j*(f (lo i) (hi j)*f (hi i) (lo j)-f (lo i) (lo j)*f (hi i) (hi j))

theorem edge_value {f : Grid ℚ} (ha : Additive f) (i j : I) :
    edgeValue f i j=f i j*(vertical f i*horizontal f j) := by
  have e (r c : I) : f r c=f r 0+f 0 c-f 0 0 := by
    linarith only [ha r c]
  unfold edgeValue vertical horizontal
  rw [e (lo i) (hi j),e (hi i) (lo j),e (lo i) (lo j),e (hi i) (hi j)]
  ring

def sixGap (f : Grid ℚ) := (∏ i, vertical f i)*(∏ j, horizontal f j)
def resultant (f : Grid ℚ) := ∏ i, ∏ j, edgeValue f i j

/-- All nine ordinary mixed labels multiply to a cube before any
rational roots are required. The transversal differences retain the
extra class of the product of the nine cube values. -/
theorem nine_products {f : Grid ℚ} (ha : Additive f) :
    (∏ i, ∏ j, vertical f i*horizontal f j)=sixGap f^3 ∧
    resultant f=(∏ i, ∏ j, f i j)*sixGap f^3 := by
  constructor
  · simp only [sixGap,Fin.prod_univ_three]
    ring
  · simp only [resultant,edge_value ha,sixGap,Fin.prod_univ_three]
    ring

theorem class_sums (v h : I → ZMod 3) (σ : Equiv.Perm I) :
    (∀ i, (∑ j, (v i+h j))=∑ j, h j) ∧
    (∀ j, (∑ i, (v i+h j))=∑ i, v i) ∧
    (∑ i, (v i+h (σ i)))=(∑ i, v i)+(∑ j, h j) ∧
    (∑ i, ∑ j, (v i+h j))=0 := by
  have cancel (t : ZMod 3) : t+t+t=0 := by revert t; decide
  have row (i : I) : (∑ j, (v i+h j))=∑ j, h j := by
    rw [Finset.sum_add_distrib,Fin.sum_univ_three,cancel,zero_add]
  have col (j : I) : (∑ i, (v i+h j))=∑ i, v i := by
    rw [Finset.sum_add_distrib]
    simp only [Fin.sum_univ_three,cancel,add_zero]
  refine ⟨row,col,?_,?_⟩
  · rw [Finset.sum_add_distrib,Equiv.sum_comp]
  · simp only [row,Fin.sum_univ_three,cancel]

/-- With the eight known rational cubes, the resultant cube test is
equivalent to rational cubeness of the actual ninth value. -/
theorem resultant_cube_iff {f g : Grid ℚ} (ha : Additive f)
    (eight : ∀ i j, (i,j)≠((2,2):Cell) → (g i j)^3=f i j)
    (all : ∀ i j, f i j≠0) (delta : sixGap f≠0) :
    (∃ z : ℚ, z^3=resultant f) ↔ ∃ z : ℚ, z^3=f 2 2 := by
  let k := (g 0 0*g 0 1*g 0 2)*(g 1 0*g 1 1*g 1 2)*(g 2 0*g 2 1)
  have e : (∏ i, ∏ j, f i j)=f 2 2*k^3 := by
    simp only [Fin.prod_univ_three,←eight 0 0 (by decide),←eight 0 1 (by decide),
      ←eight 0 2 (by decide),←eight 1 0 (by decide),←eight 1 1 (by decide),
      ←eight 1 2 (by decide),←eight 2 0 (by decide),←eight 2 1 (by decide),k]
    ring
  have ep : (∏ i, ∏ j, f i j)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => all i j))
  have kn : k≠0 := by
    intro z
    rw [e,z] at ep
    simp at ep
  have r : resultant f=f 2 2*(k*sixGap f)^3 := by
    rw [(nine_products ha).2,e]
    ring
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z/(k*sixGap f),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero kn delta))]
    exact h.trans r
  · rintro ⟨z,h⟩
    exact ⟨z*(k*sixGap f),by rw [mul_pow,h,←r]⟩

/-- The exact locus on one fixed first strip where the ninth cube can
add a global restriction. It is finite with the genus-two input. -/
theorem fixed_arm_full_finite (SF : ShiftFiniteness) {X : ℚ} (xp : 9<X) :
    {Z : ℚ | Strip 728 Z ∧ ∃ N : ℚ, N^3=missing X Z}.Finite :=
  full_completions_finite SF xp

/-- The same four-branch genus-two input for a translate whose offset
is distinct from both branch values of the second strip. -/
def NinthFiniteness : Prop :=
  ∀ a c : ℚ, 728 < a → c ≠ 0 →
    {t : ℚ | ∃ z : ℚ, c^2*z^3=t*(t+728)*(t+a)^2}.Finite

theorem finite_supported_ninth (F : NinthFiniteness) {X : ℚ} (xp : 9 < X) (B : Finset ℕ) :
    {Z : ℚ | Strip 728 Z ∧ missing X Z ≠ 0 ∧
      WholeSquareTwistCouplingEscape.supported B (missing X Z)}.Finite := by
  let a := X^3-1
  have ap : 728 < a := by
    have e := cb xp
    norm_num at e
    dsimp [a]
    linarith only [e]
  have finite (c : ℚ) (cn : c≠0) :
      {Z : ℚ | Strip 728 Z ∧ raw c (missing X Z)}.Finite := by
    apply Set.Finite.of_injOn (f:=fun Z : ℚ => Z^3) (ht:=F a c ap cn)
    · rintro Z ⟨⟨W,hw⟩,q,_,hq⟩
      have e : Z^3+a=c*q^3 := by
        dsimp [a,missing] at hq ⊢
        linarith only [hq]
      refine ⟨Z*W*q^2,?_⟩
      rw [e,←hw]
      ring
    · exact cb.injective.injOn
  obtain ⟨T,ft,menu⟩ := WholeSquareTwistCouplingProducts.finite_classes B
  let T' := {c ∈ T | c ≠ 0}
  have ft' : T'.Finite := ft.subset (fun _ h => h.1)
  apply (ft'.biUnion (fun c hc => finite c hc.2)).subset
  rintro Z ⟨strip,nn,sup⟩
  obtain ⟨c,mt,q,qn,eq⟩ := menu _ nn sup
  have cn : c≠0 := by
    intro z
    simp [z] at eq
    exact nn eq
  exact Set.mem_iUnion₂.mpr ⟨c,⟨mt,cn⟩,strip,q,qn,eq⟩

private theorem positive_ninth_val {p : ℕ} [Fact p.Prime] {a z : ℚ}
    (an : a≠0) (zn : z≠0) (nn : z^3+a≠0) (au : padicValRat p a=0)
    (v : padicValRat p (z^3+a)%3≠0) : 0 < padicValRat p (z^3+a) := by
  have zv : padicValRat p z=0 := by
    by_contra ne
    have pow_ne : padicValRat p (z^3) ≠ padicValRat p a := by
      rw [padicValRat.pow,au]
      push_cast
      omega
    have va := padicValRat.add_eq_min nn (pow_ne_zero _ zn) an pow_ne
    rw [padicValRat.pow,au] at va
    push_cast at va
    rcases le_total (3*padicValRat p z) 0 with l|l
    · rw [min_eq_left l] at va
      omega
    · rw [min_eq_right l] at va
      omega
  have va := padicValRat.min_le_padicValRat_add (p:=p) nn
  rw [padicValRat.pow,zv,au,mul_zero,min_self] at va
  omega

/-- At a fresh prime with nonzero ninth digit, the six gaps can all
remain units. The underlying detection uses the missing value itself. -/
theorem ninth_digit_invisible {p : ℕ} [Fact p.Prime] {X Y Z : ℚ}
    (xp : 9<X) (zp : 10<Z) (eq : Y^3=X^3+999)
    (ux : padicValRat p X=0) (uy : padicValRat p Y=0)
    (u : ∀ i, padicValRat p (gaps 9 X i)=0) (f : padicValRat p (999:ℚ)=0)
    (v : padicValRat p (missing X Z)%3≠0) :
    (∀ j, padicValRat p (gaps 10 Z j)=0) ∧
      ∀ i j, padicValRat p (mixed X Z i j)=0 := by
  let a := X^3-1
  have px : 0<X := by linarith only [xp]
  have nx := px.ne'
  have nz : Z≠0 := (by linarith only [zp] : 0<Z).ne'
  have ny : Y≠0 := by
    intro z
    rw [z,zero_pow (by decide : (3:ℕ)≠0)] at eq
    linarith only [eq,pow_pos px 3]
  have ap : 0<a := gaps_pos (by norm_num : (1:ℚ)<9) xp 1
  have en : missing X Z=Z^3+a := by dsimp [missing,a]; ring
  have nn : missing X Z≠0 := by rw [en]; positivity
  have vp : 0 < padicValRat p (missing X Z) := by
    rw [en] at v ⊢
    exact positive_ninth_val ap.ne' nz (en ▸ nn) (u 1) v
  have gapunit {r : ℚ} (rn : r≠0) (ru : padicValRat p r=0)
      {h : ℚ} (hn : h≠0) (ee : h=missing X Z-r^3) : padicValRat p h=0 := by
    have u' : padicValRat p (-r^3)=0 := by rw [padicValRat.neg,padicValRat.pow,ru,mul_zero]
    have en' : missing X Z + -r^3 ≠ 0 := by rwa [←sub_eq_add_neg,←ee]
    rw [ee,sub_eq_add_neg,padicValRat.add_eq_min en' nn
      (neg_ne_zero.mpr (pow_ne_zero _ rn)) (by rw [u']; exact vp.ne'),u',min_eq_right vp.le]
  have hh (j : I) := (gaps_pos (by norm_num : (1:ℚ)<10) zp j).ne'
  have hz : ∀ j, padicValRat p (gaps 10 Z j)=0 := by
    intro j
    fin_cases j
    · apply gapunit ny uy (hh _)
      dsimp [gaps,D,missing]
      linear_combination eq
    · apply gapunit nx ux (hh _)
      dsimp [gaps,D,missing]
      ring
    · norm_num [gaps,Matrix.cons_val_two] <;> exact f
  refine ⟨hz,fun i j => ?_⟩
  rw [mixed,padicValRat.mul (gaps_pos (by norm_num) xp _).ne' (hh _),u i,hz j,add_zero]

/-- The extra place can be chosen after any already frozen finite
set of digits, by working on the corresponding infinite second strip. -/
theorem private_ninth_on_strip (F : NinthFiniteness) {X Y : ℚ} (xp : 9 < X)
    (eq : Y^3=X^3+999) {U : Set ℚ} (inf : U.Infinite)
    (uv : ∀ Z∈U, 10 < Z ∧ Strip 728 Z) (S : Finset ℕ) :
    ∃ Z∈U, ∃ p : ℕ, p.Prime ∧ p∉S ∧ padicValRat p (missing X Z)%3≠0 ∧
      ∀ i j, padicValRat p (mixed X Z i j)=0 := by
  let L : Set ℚ := Set.range (gaps 9 X) ∪ {X,Y,999}
  have fin : L.Finite := (Set.finite_range _).union
    (((Set.finite_singleton (999:ℚ)).insert Y).insert X)
  obtain ⟨G,gu⟩ := finite_unit_support fin
  let bad := {Z : ℚ | Strip 728 Z ∧ missing X Z≠0 ∧
    WholeSquareTwistCouplingEscape.supported (S∪G) (missing X Z)}
  have bf : bad.Finite := finite_supported_ninth F xp (S∪G)
  obtain ⟨Z,hZ,off⟩ : ∃ Z∈U, Z∉bad := by
    by_contra! h
    exact inf (bf.subset h)
  have nn : missing X Z≠0 := by
    have x := cb xp
    have z := cb (uv Z hZ).1
    norm_num at x z
    dsimp [missing]
    linarith only [x,z]
  obtain ⟨p,hp,pout,pd⟩ :
      ∃ p : ℕ, p.Prime ∧ p∉(S∪G) ∧ padicValRat p (missing X Z)%3≠0 := by
    by_contra! h
    exact off ⟨(uv Z hZ).2,nn,h⟩
  have : Fact p.Prime := ⟨hp⟩
  have unit (t : ℚ) (ht : t∈L) : padicValRat p t=0 :=
    gu t ht p hp (fun e => pout (Finset.mem_union_right _ e))
  refine ⟨Z,hZ,p,hp,fun e => pout (Finset.mem_union_left _ e),pd,?_⟩
  apply (ninth_digit_invisible xp (uv Z hZ).1 eq
    (unit X (Or.inr (by simp))) (unit Y (Or.inr (by simp)))
    (fun i => unit _ (Or.inl ⟨i,rfl⟩)) (unit 999 (Or.inr (by simp))) pd).2

#print axioms perimeter_gaps
#print axioms eight_cells
#print axioms finite_unit_support
#print axioms outside_menu
#print axioms slot_unique
#print axioms distinct_witnesses
#print axioms gap_digit
#print axioms gaps_pos
#print axioms digit_to_mixed
#print axioms nine_labels
#print axioms rational_perimeter_escape
#print axioms edge_value
#print axioms nine_products
#print axioms class_sums
#print axioms resultant_cube_iff
#print axioms fixed_arm_full_finite
#print axioms finite_supported_ninth
#print axioms ninth_digit_invisible
#print axioms private_ninth_on_strip

end OMA.SemiMagicCubes.WholeSquareMixedCubicPerimeter
