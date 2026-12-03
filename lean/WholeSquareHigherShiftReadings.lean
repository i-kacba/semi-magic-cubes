import WholeSquareSixShiftGlobal
import WitnessFixedSumFactor
import WholeSquareRectangleTorus

/-! A rational test for the fixed diagonal readings outside the valuation plane.

The three taxicab decompositions give actual root cross ratios satisfying
the product and determinant equations. Their eighteen oriented shifts have
private valuation coordinates. A separate rank-three array tests the support
and multiplicity conditions at all its support primes at once. The closing
lifting criterion describes the additional rational axis conditions imposed
by a sorted additive array of nine cubes. -/
namespace OMA.SemiMagicCubes.WholeSquareHigherShiftReadings
open ResearchClaims
open WholeSquareMixedCubicBand (ratio)
open WholeSquareSixShiftGlobal (Cell detRelation)
open WholeSquareSixShiftShared (representative remainder_digit rep_ratio)
open WholeSquareSixShiftClassification (digit)
open WholeSquareParityRectangleShift (ShiftRep)
open scoped BigOperators

abbrev I := Fin 3
abbrev Reading := Cell × Bool

/-- The six permutations of the branch points of the cross-ratio line. -/
def anharmonic (X Y : ℚ) : Prop :=
  Y=X ∨ Y=X⁻¹ ∨ Y=1-X ∨ Y=(1-X)⁻¹ ∨ Y=X/(X-1) ∨ Y=(X-1)/X

theorem admissible {q y : ℚ} (qp : 0<q) (ql : q<1) :
    anharmonic (q^3) (y^3) ↔ y=q ∨ y=q⁻¹ := by
  have n := qp.ne'
  have lo : q^3<1 := pow_lt_one₀ qp.le ql (by decide)
  have no (s : ℚ) (e : s^3=1-q^3) : False := by
    have sn : s≠0 := by rintro rfl; norm_num at e; linarith
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) q s 1 n sn one_ne_zero
      (by linear_combination e)
  have negCube : (-q)^3= -(q^3) := by ring
  have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  constructor
  · rintro (h|h|h|h|h|h)
    · exact Or.inl (mono h)
    · exact Or.inr (mono (h.trans (inv_pow ..).symm))
    · exact (no y h).elim
    · exact (no y⁻¹ (by rw [inv_pow,h,inv_inv])).elim
    · have yn : y≠0 := by
        intro z; rw [z,zero_pow (by decide)] at h
        exact (div_ne_zero (pow_ne_zero _ n) (sub_ne_zero.mpr lo.ne)) h.symm
      apply False.elim (no (-q/y) ?_)
      rw [div_pow,h,negCube]
      field_simp [n,sub_ne_zero.mpr lo.ne]; ring
    · apply False.elim (no (-q*y) ?_)
      rw [mul_pow,h,negCube]
      field_simp [n]; ring
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (inv_pow ..))

def rawRoots : Grid ℤ := !![167,228,255; 1,1,1; 436,423,414]
def control : Grid ℤ := fun i j => ![1,1000,10] i * ![1,2,4] j * rawRoots i j
def q (e : Cell) := ratio control e.1 e.2
def directed (s : Reading) : ℚ := if s.2 then (q s.1)⁻¹ else q s.1

theorem taxicab : ∀ j : I, rawRoots 0 j^3+rawRoots 2 j^3=87539319 := by decide +kernel

theorem control_order : (∀ i j, 0<control i j) ∧
    (∀ i j k, j<k → control i j<control i k) ∧ (∀ j i k, i<k → control i j<control k j) ∧
    (∀ e f : Cell, control e.1 e.2=control f.1 f.2 → e=f) ∧ Int.gcd (control 0 0) (control 0 1)=1 ∧
    control 1 1^3+control 0 0^3 ≠ control 1 0^3+control 0 1^3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem ratio_laws : (∀ e, 0<q e ∧ q e<1) ∧
    (∀ i, q (i,2)*q (i,0)=q (i,1)) ∧ (∀ j, q (2,j)*q (0,j)=q (1,j)) ∧
    detRelation (q (2,2)^3) (q (2,0)^3) (q (0,2)^3) (q (0,0)^3) := by
  refine ⟨?_,?_,?_,?_⟩ <;> (try unfold detRelation) <;> decide +kernel

theorem directed_positive (s : Reading) : 0<directed s := by
  unfold directed
  split <;> simp [inv_pos, (ratio_laws.1 s.1).1]

noncomputable def rep (s : Reading) := representative (directed s) (directed_positive s)
def numerator (s : Reading) := (directed s).num.natAbs^3+2*(directed s).den^3
def witness (s : Reading) : ℕ := if s.2 then
  (!![59699,2971,251;71,1373,31247470898051;239,1889,17] : Grid ℕ) s.1.1 s.1.2 else
  (!![109,461,1871;179,14254973466667,137;25261,37820213,28362167] : Grid ℕ) s.1.1 s.1.2

def chain : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(3,2,[(2,1)]),
  (5,2,[(2,2)]),
  (7,3,[(2,1),(3,1)]),
  (11,2,[(2,1),(5,1)]),
  (13,2,[(2,2),(3,1)]),
  (17,3,[(2,4)]),
  (19,2,[(2,1),(3,2)]),
  (23,5,[(2,1),(11,1)]),
  (29,2,[(2,2),(7,1)]),
  (31,3,[(2,1),(3,1),(5,1)]),
  (41,6,[(2,3),(5,1)]),
  (43,3,[(2,1),(3,1),(7,1)]),
  (53,2,[(2,2),(13,1)]),
  (59,2,[(2,1),(29,1)]),
  (71,7,[(2,1),(5,1),(7,1)]),
  (83,2,[(2,1),(41,1)]),
  (89,3,[(2,3),(11,1)]),
  (109,6,[(2,2),(3,3)]),
  (131,2,[(2,1),(5,1),(13,1)]),
  (137,3,[(2,3),(17,1)]),
  (151,6,[(2,1),(3,1),(5,2)]),
  (157,5,[(2,2),(3,1),(13,1)]),
  (163,2,[(2,1),(3,4)]),
  (179,2,[(2,1),(89,1)]),
  (239,7,[(2,1),(7,1),(17,1)]),
  (251,6,[(2,1),(5,3)]),
  (263,5,[(2,1),(131,1)]),
  (281,3,[(2,3),(5,1),(7,1)]),
  (337,10,[(2,4),(3,1),(7,1)]),
  (373,2,[(2,2),(3,1),(31,1)]),
  (421,2,[(2,2),(3,1),(5,1),(7,1)]),
  (461,2,[(2,2),(5,1),(23,1)]),
  (499,7,[(2,1),(3,1),(83,1)]),
  (1373,2,[(2,2),(7,3)]),
  (1571,2,[(2,1),(5,1),(157,1)]),
  (1579,3,[(2,1),(3,1),(263,1)]),
  (1871,14,[(2,1),(5,1),(11,1),(17,1)]),
  (1889,3,[(2,5),(59,1)]),
  (1997,2,[(2,2),(499,1)]),
  (2971,10,[(2,1),(3,3),(5,1),(11,1)]),
  (5393,3,[(2,4),(337,1)]),
  (25261,7,[(2,2),(3,1),(5,1),(421,1)]),
  (38959,3,[(2,1),(3,1),(43,1),(151,1)]),
  (59699,2,[(2,1),(19,1),(1571,1)]),
  (2025869,2,[(2,2),(13,1),(38959,1)]),
  (2036941,14,[(2,2),(3,1),(5,1),(17,1),(1997,1)]),
  (9455053,2,[(2,2),(3,1),(499,1),(1579,1)]),
  (28362167,5,[(2,1),(7,1),(2025869,1)]),
  (37820213,2,[(2,2),(9455053,1)]),
  (202183571,7,[(2,1),(5,1),(23,1),(163,1),(5393,1)]),
  (14254973466667,13,[(2,1),(3,1),(53,1),(59,1),(373,1),(2036941,1)]),
  (31247470898051,2,[(2,1),(5,2),(11,1),(281,1),(202183571,1)])]

theorem prime_witness (s : Reading) : (witness s).Prime := by
  have checked : OMA.WitnessFixedSum.prattChain [2] chain=true := by decide +kernel
  have members : ∀ s : Reading, ∃ t ∈ chain, t.1=witness s := by
    intro s
    have hit : ∀ j : Reading, chain.any (fun t => t.1==witness j)=true := by decide +kernel
    obtain ⟨t,mem,eq⟩ := List.any_eq_true.mp (hit s)
    exact ⟨t,mem,beq_iff_eq.mp eq⟩
  obtain ⟨t,mem,e⟩ := members s
  rw [←e]
  exact OMA.WitnessFixedSum.prattChain_prime (known:=[2]) (by simp [Nat.prime_two]) checked t mem

theorem private_table :
    (∀ s : Reading, 3<witness s ∧ 0<numerator s ∧ witness s ∣ numerator s ∧
      ¬witness s^2 ∣ numerator s) ∧
    (∀ s t : Reading, s≠t → ¬witness s ∣ numerator t) ∧
    (∀ e f : Cell, e≠f → (numerator (e,false)).gcd (numerator (f,false)) ∣ 6) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem private_digit (s t : Reading) :
    digit (rep t) (witness s)=if s=t then 1 else 0 := by
  let p := witness s
  have hp := prime_witness s
  change ((WholeSquareSixShiftShared.remainder (numerator t)).factorization p:ZMod 3)=_
  rw [remainder_digit]
  by_cases eq : s=t
  · subst t
    obtain ⟨_,pos,d,n⟩ := private_table.1 s
    have h := hp.factorization_pos_of_dvd pos.ne' d
    have upper := mt (hp.pow_dvd_iff_le_factorization pos.ne').2 n
    have v : (numerator s).factorization p=1 := by dsimp [p]; omega
    rw [v,if_pos rfl]; decide
  · have miss := private_table.2.1 s t eq
    rw [Nat.factorization_eq_zero_of_not_dvd miss,if_neg eq]; decide

/-- All 18 valuation vectors are independent, including the nine inverse readings. -/
theorem independent (weights : Reading → ZMod 3)
    (rel : ∀ p : ℕ, p.Prime → ∑ s, weights s*digit (rep s) p=0) :
    ∀ s, weights s=0 := by
  intro s
  have eq := rel (witness s) (prime_witness s)
  simpa [private_digit] using eq

theorem singleton_masks {p : ℕ} (good : ¬p∣6) {e f : Cell}
    (a : p∣(rep (e,false)).d) (b : p∣(rep (f,false)).d) : e=f := by
  by_contra ne
  have dvd (x : Cell) (h : p∣(rep (x,false)).d) : p∣numerator (x,false) := by
    have hn := (private_table.1 (x,false)).2.1.ne'
    change p∣WholeSquareSixShiftShared.remainder (numerator (x,false)) at h
    exact h.trans ⟨_,WholeSquareSixShiftShared.decompose _ hn⟩
  exact good ((Nat.dvd_gcd (dvd e a) (dvd f b)).trans (private_table.2.2 e f ne))

def OnTwist (d x : ℚ) : Prop := ∃ y : ℚ, x^3+2=d*y^3

theorem twist_digit {p : ℕ} [Fact p.Prime] {d : ℚ} {x : ℚ} (xp : 0<x) (h : OnTwist d x) :
    (padicValRat p d : ZMod 3)=digit (representative x xp) p := by
  obtain ⟨w,W⟩ := h
  let c := representative x xp
  have R := c.read
  change c.ratio^3+2=(c.d:ℚ)*((c.z:ℚ)/c.b)^3 at R
  rw [show c.ratio=x from rep_ratio ..] at R
  have nz : x^3+2≠0 := by positivity
  have prod := W.symm.trans R
  have wn := left_ne_zero_of_mul (W ▸ nz)
  have ws := right_ne_zero_of_mul (W ▸ nz)
  have dn := left_ne_zero_of_mul (R ▸ nz)
  have zs := right_ne_zero_of_mul (R ▸ nz)
  have v := congrArg (padicValRat p) prod
  rw [padicValRat.mul wn ws,padicValRat.mul dn zs,padicValRat.pow,padicValRat.pow,
    padicValRat.of_nat,←Nat.factorization_def _ (Fact.out : p.Prime)] at v
  have eq := congrArg (fun x : ℤ => (x:ZMod 3)) v
  push_cast at eq
  simpa [digit,c,show (3:ZMod 3)=0 by decide] using eq

/-- An exact test at any rank. On a triple, compare its three cube-free
representatives. The common representative itself gives the diagonal twist. -/
theorem common_twist_iff {ι : Type*} (x : ι → ℚ) (pos : ∀ i, 0<x i) (base : ι) :
    (∃ d : ℚ, ∀ i, OnTwist d (x i)) ↔
      ∀ i, (representative (x i) (pos i)).d=(representative (x base) (pos base)).d := by
  let c (i : ι) := representative (x i) (pos i)
  constructor
  · rintro ⟨d,h⟩ i
    apply Nat.eq_of_factorization_eq (c i).d_ne (c base).d_ne
    intro p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      have eq := (twist_digit (p:=p) (pos i) (h i)).symm.trans
        (twist_digit (pos base) (h base))
      have val := congrArg ZMod.val eq
      change ((WholeSquareSixShiftShared.remainder _).factorization p : ZMod 3).val =
        ((WholeSquareSixShiftShared.remainder _).factorization p : ZMod 3).val at val
      change (WholeSquareSixShiftShared.remainder _).factorization p =
        (WholeSquareSixShiftShared.remainder _).factorization p
      simp only [remainder_digit,ZMod.val_natCast,Nat.mod_mod] at val ⊢
      exact val
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h
    refine ⟨((c base).d : ℚ),?_⟩
    intro i
    refine ⟨((c i).z:ℚ)/(c i).b,?_⟩
    have read := (c i).read
    rw [show (c i).ratio=x i from rep_ratio ..,show (c i).d=(c base).d from h i] at read
    exact read

theorem one_reading_per_twist {s t : Reading} {d : ℚ}
    (a : OnTwist d (directed s)) (b : OnTwist d (directed t)) : s=t := by
  by_contra ne
  let : Fact (witness s).Prime := ⟨prime_witness s⟩
  have h := (twist_digit (p:=witness s) (directed_positive s) a).symm.trans
    (twist_digit (directed_positive t) b)
  change digit (rep s) (witness s)=digit (rep t) (witness s) at h
  rw [private_digit,private_digit,if_pos rfl,if_neg ne] at h
  exact one_ne_zero h

theorem no_anharmonic_pair {e f : Cell} {u v d : ℚ} (eu : anharmonic (q e^3) (u^3))
    (fv : anharmonic (q f^3) (v^3)) (hu : OnTwist d u) (hv : OnTwist d v) : e=f := by
  have point (s : Cell) (x : ℚ) (h : anharmonic (q s^3) (x^3)) : ∃ t : Bool, directed (s,t)=x := by
    rcases (admissible (ratio_laws.1 s).1 (ratio_laws.1 s).2).1 h with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨i,rfl⟩ := point e u eu
  obtain ⟨j,rfl⟩ := point f v fv
  exact congrArg Prod.fst (one_reading_per_twist hu hv)


/- A separate rank-three test. Its classes are rational integers and its nine
readings below live in one finite ring. No simultaneous rational readings of
these particular classes are asserted. -/

def a17 : Grid ℕ := !![0,0,2; 0,2,0; 1,0,1]
def b53 : Grid ℕ := !![0,2,0; 2,0,1; 0,1,0]
def label (e : Cell) := 3 * 17^(a17 e.1 e.2) * 53^(b53 e.1 e.2)
def coord (e : Cell) : I → ZMod 3 := ![1, a17 e.1 e.2, b53 e.1 e.2]

theorem label_valuations (e : Cell) (p : ℕ) :
    ((label e).factorization p : ZMod 3) =
      (if p=3 then coord e 0 else 0) + (if p=17 then coord e 1 else 0) +
      (if p=53 then coord e 2 else 0) := by
  have P : Nat.Prime 17 := by decide
  have Q : Nat.Prime 53 := by decide
  simp only [label, Nat.factorization_mul (by positivity : 3*17^(a17 e.1 e.2)≠0)
    (pow_ne_zero _ (by decide : (53:ℕ)≠0)),
    Nat.factorization_mul (by decide : (3:ℕ)≠0) (pow_ne_zero _ (by decide : (17:ℕ)≠0)),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,
    Nat.prime_three.factorization,P.factorization,Q.factorization,Finsupp.single_apply]
  by_cases h : p=3 <;> by_cases k : p=17 <;> by_cases l : p=53 <;>
    simp_all [coord,eq_comm]

/-- Every label is in the span of these three labels. Independence below
uses the same three coordinates as the exhaustive valuation formula. -/
theorem rank_three_basis :
    (∀ e : Cell, ∃ a b c : ZMod 3, ∀ k : I, coord e k =
      a*coord (0,0) k + b*coord (2,0) k + c*coord (1,2) k) ∧
    (∀ a b c : ZMod 3, (∀ k : I, a*coord (0,0) k + b*coord (2,0) k +
      c*coord (1,2) k=0) → a=0 ∧ b=0 ∧ c=0) := by
  constructor <;> decide +kernel

theorem rank_three_incidence :
    (∀ e f k : Cell, (∀ i, coord e i=coord f i) → (∀ i, coord f i=coord k i) →
      e=f ∨ f=k ∨ e=k) ∧
    ((Finset.univ.image label).card=5) ∧
    ((Finset.univ.filter fun e : Cell => a17 e.1 e.2≠0).card=4) ∧
    ((Finset.univ.filter fun e : Cell => b53 e.1 e.2≠0).card=4) ∧
    (∀ e : Cell, a17 e.1 e.2=0 ∨ b53 e.1 e.2=0) ∧
    (∀ i : I, ∃ j k x y : I, coord (i,j) x * coord (i,k) y ≠
      coord (i,j) y * coord (i,k) x) ∧
    (∀ j : I, ∃ i k x y : I, coord (i,j) x * coord (k,j) y ≠
      coord (i,j) y * coord (k,j) x) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def modulus := 8*27*17^3*53^3
def localQ : Grid ℕ :=
  !![2812244401,13813221601,155185412977;
     45520449553,132433987393,46998798481;
     130584977497,20758333969,127861873705]
def localY : Grid ℕ :=
  !![69134160961,9834070249,155418176089;
     73795202497,107725656025,46284669677;
     99974553617,4190591189,46658530145]
def residue (i j : I) := (localQ i j : ZMod modulus)

/-- All nine shifts, the six lines and the cubed determinant hold at once
modulo 8·27·17³·53³. Both good primes have the exact announced exponents. -/
theorem rank_three_residues :
    (∀ i j, (localQ i j).Coprime modulus ∧ (localY i j).Coprime modulus ∧
      (residue i j)^3+2=(label (i,j):ZMod modulus)*(localY i j:ZMod modulus)^3) ∧
    (∀ i, residue i 2*residue i 0=residue i 1) ∧
    (∀ j, residue 2 j*residue 0 j=residue 1 j) ∧
    detRelation (residue 2 2^3) (residue 2 0^3) (residue 0 2^3) (residue 0 0^3) ∧
    (∀ i j, 17^(a17 i j)∣localQ i j^3+2 ∧ ¬17^(a17 i j+1)∣localQ i j^3+2 ∧
      53^(b53 i j)∣localQ i j^3+2 ∧ ¬53^(b53 i j+1)∣localQ i j^3+2) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (try unfold detRelation) <;> decide +kernel

/- Rational lifting of the rectangle data. -/

def cross (B : Grid ℚ) (i j k l : I) := B i j * B k l / (B i l * B k j)
def anchor (B : Grid ℚ) (i j : I) := cross B 0 0 i j

theorem anchor_axes {B : Grid ℚ} (bp : ∀ i j, 0<B i j) :
    (∀ i, anchor B i 0=1) ∧ (∀ j, anchor B 0 j=1) := by
  constructor <;> intro i <;> unfold anchor cross <;> field_simp [(bp _ _).ne']

theorem anchor_cross {B : Grid ℚ} (bp : ∀ i j, 0<B i j) (i j k l : I) :
    cross (anchor B) i j k l=cross B i j k l := by
  unfold anchor cross
  field_simp [(bp _ _).ne']

theorem all_rectangle_iff {B g : Grid ℚ} (bp : ∀ i j, 0<B i j) (gp : ∀ i j, 0<g i j) :
    (∀ i j k l, cross g i j k l=cross B i j k l) ↔ anchor g=anchor B := by
  constructor
  · intro h; funext i j; exact h 0 0 i j
  · intro h i j k l
    rw [←anchor_cross gp, h, anchor_cross bp]

/-- The four complement equations test the rational lift. The axis order
and the nine distinct sums specify exactly the sorted, distinct locus. -/
theorem full_lift_iff {B : Grid ℚ} (bp : ∀ i j, 0<B i j) :
    (∃ g : Grid ℚ, SortedRootGrid g ∧ g 0 0=1 ∧ ∀ i j k l, cross g i j k l=cross B i j k l) ↔
    ∃ R C : I → ℚ, R 0=1 ∧ C 0=1 ∧ StrictMono R ∧ StrictMono C ∧
      (fun i j => R i^3 + C j^3).Injective2 ∧
      ∀ i j, i≠0 → j≠0 → 1-(anchor B i j)^3 =
        WholeSquareRectangleTorus.complement (R i) * WholeSquareRectangleTorus.complement (C j) := by
  have powMono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  constructor
  · rintro ⟨g,good,one,ratios⟩
    obtain ⟨inj,gp,rows,cols,add⟩ := good
    have H := (all_rectangle_iff bp gp).1 ratios
    refine ⟨fun i => g i 0,g 0,one,one,cols 0,rows 0,?_,?_⟩
    · intro i j k l eq
      apply inj
      apply powMono.injective
      linarith only [add i k,add j l,eq]
    · intro i j _ _
      rw [←H]
      unfold anchor cross
      rw [one,one_mul,mul_comm (g 0 j)]
      apply (WholeSquareRectangleTorus.complement_iff (gp i 0).ne' (gp 0 j).ne').2
      simpa only [one,one_pow] using add i j
  · rintro ⟨R,C,R0,C0,Rm,Cm,inj,eq⟩
    have rp (i : I) : 0<R i := by
      have := Rm.monotone (Fin.zero_le i); linarith only [R0,this]
    have cp (j : I) : 0<C j := by
      have := Cm.monotone (Fin.zero_le j); linarith only [C0,this]
    have axes := anchor_axes bp
    let g (i j : I) := anchor B i j * (R i * C j)
    have gp (i j : I) : 0<g i j :=
      mul_pos (div_pos (mul_pos (bp _ _) (bp _ _)) (mul_pos (bp _ _) (bp _ _))) (mul_pos (rp i) (cp j))
    have r (i : I) : g i 0=R i := by simp [g,axes.1,C0]
    have c (j : I) : g 0 j=C j := by simp [g,axes.2,R0]
    have one : g 0 0=1 := (r 0).trans R0
    have quot (i j : I) : g i j/(R i*C j)=anchor B i j := by
      exact mul_div_cancel_right₀ _ (mul_pos (rp i) (cp j)).ne'
    have ar (i j : I) : g i j^3+1=R i^3+C j^3 := by
      apply (WholeSquareRectangleTorus.complement_iff (rp i).ne' (cp j).ne').1
      rw [quot]
      by_cases hi : i=0
      · subst i; simp [axes.2,R0,WholeSquareRectangleTorus.complement]
      by_cases hj : j=0
      · subst j; simp [axes.1,C0,WholeSquareRectangleTorus.complement]
      exact eq i j hi hj
    refine ⟨g,⟨?_,gp,?_,?_,?_⟩,one,(all_rectangle_iff bp gp).2 ?_⟩
    · intro i j k l h
      apply inj
      simp only [←ar,h]
    · intro i j k jk
      apply powMono.lt_iff_lt.mp
      linarith only [ar i j,ar i k,powMono (Cm jk)]
    · intro j i k ik
      apply powMono.lt_iff_lt.mp
      linarith only [ar i j,ar k j,powMono (Rm ik)]
    · intro i j; simpa only [one,one_pow,r,c] using ar i j
    · funext i j
      unfold anchor cross
      rw [one,one_mul,c,r,mul_comm (C j)]
      exact quot i j

#print axioms admissible
#print axioms taxicab
#print axioms control_order
#print axioms ratio_laws
#print axioms directed_positive
#print axioms prime_witness
#print axioms private_table
#print axioms private_digit
#print axioms independent
#print axioms singleton_masks
#print axioms twist_digit
#print axioms common_twist_iff
#print axioms one_reading_per_twist
#print axioms no_anharmonic_pair
#print axioms label_valuations
#print axioms rank_three_basis
#print axioms rank_three_incidence
#print axioms rank_three_residues
#print axioms anchor_axes
#print axioms anchor_cross
#print axioms all_rectangle_iff
#print axioms full_lift_iff
end OMA.SemiMagicCubes.WholeSquareHigherShiftReadings

