import WholeSquareArrangementRationalCurves
import WholeSquareArrangementCubicStationaryData

/-! Exact positive coefficient test for cubics supported at the three marks. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementCubicStationary

open WholeSquareArrangementConics (Cell Row Box boxes Holds holds_combine support)

/-- The nonzero coefficient bits in order `s³,s²t,st²,t³`. -/
def labels : List ℕ := [1,2,3,4,6,7,8,12,14,15]

def coeff (n : ℕ) (d : Fin 4) : ℤ :=
  match n with
  | 1 => (![1,0,0,0] : Fin 4 → ℤ) d
  | 2 => (![0,1,0,0] : Fin 4 → ℤ) d
  | 3 => (![1,1,0,0] : Fin 4 → ℤ) d
  | 4 => (![0,0,1,0] : Fin 4 → ℤ) d
  | 6 => (![0,1,1,0] : Fin 4 → ℤ) d
  | 7 => (![1,2,1,0] : Fin 4 → ℤ) d
  | 8 => (![0,0,0,1] : Fin 4 → ℤ) d
  | 12 => (![0,0,1,1] : Fin 4 → ℤ) d
  | 14 => (![0,1,2,1] : Fin 4 → ℤ) d
  | 15 => (![1,3,3,1] : Fin 4 → ℤ) d
  | _ => 0

def pack (a b c d : ℕ) : ℕ := a+16*b+256*c+4096*d

def nibble (n : ℕ) (i : ℕ) : ℕ := (n >>> (4*i)) % 16

def labelAt (n : ℕ) (i : Cell) : ℕ := nibble n i.val

def matched (n : ℕ) : Bool :=
  (nibble n 0 ||| nibble n 3) == (nibble n 1 ||| nibble n 2)

def coefficientRow (n : ℕ) (d : Fin 4) : Row := fun i =>
  if i.val>3 then 0 else (if i=0 ∨ i=3 then 1 else -1)*coeff (labelAt n i) d

def weight (n : ℕ) (d : Fin 4) : ℤ := (((n >>> (16+6*d.val)) % 64 : ℕ):ℤ)-31

def comb (n : ℕ) (r : Row) (d : Fin 4) : Row := fun i =>
  r i+weight n d*coefficientRow (n%65536) d i

def witness (n : ℕ) : Row := (List.finRange 4).foldl (comb n) (fun _ => 0)

private theorem witness_holds (n : ℕ) {w : Cell → ℝ}
    (rows : ∀ d, Holds w (coefficientRow (n%65536) d)) : Holds w (witness n) := by
  have stage (ds : List (Fin 4)) (r : Row) (h : Holds w r) : Holds w (ds.foldl (comb n) r) := by
    induction ds generalizing r with
    | nil => exact h
    | cons d ds ih =>
      apply ih
      have e : comb n r d = WholeSquareArrangementConics.combine 1 (weight n d) r
          (coefficientRow (n%65536) d) := by
        funext i
        simp [comb,WholeSquareArrangementConics.combine]
      rw [e]
      exact holds_combine h (rows d) 1 (weight n d)
  exact stage _ _ (by simp [Holds])

def signed (r : Row) : Bool := !(support r).isEmpty &&
  ((support r).all (fun i => 0<r i) || (support r).all (fun i => r i<0))

def repeated (n : ℕ) (r : Row) : Bool :=
  match support r with
  | [i,j] => labelAt n i == labelAt n j && r i+r j == 0
  | _ => false

def bad (n : ℕ) : Bool := signed (witness n) || repeated (n%65536) (witness n)

private theorem support_mem (r : Row) (i : Cell) : i ∈ support r ↔ r i≠0 := by
  simp [support]

private theorem sum_support (r : Row) (w : Cell → ℝ) :
    ∑ i, (r i:ℝ)*w i = ∑ i ∈ (support r).toFinset, (r i:ℝ)*w i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  have z : r i=0 := by by_contra hn; exact h (List.mem_toFinset.mpr ((support_mem r i).mpr hn))
  simp [z]

private theorem signed_contradiction {r : Row} {w : Cell → ℝ} (pos : ∀ i, 0<w i)
    (row : Holds w r) (s : signed r) : False := by
  have h : (support r).isEmpty=false ∧
      ((support r).all (fun i => 0<r i) = true ∨ (support r).all (fun i => r i<0)=true) := by
    simpa [signed,Bool.and_eq_true,Bool.or_eq_true] using s
  have ne : (support r).toFinset.Nonempty := by
    cases e : support r with
    | nil => simp [e] at h
    | cons i is => exact ⟨i,List.mem_toFinset.mpr (by simp)⟩
  unfold Holds at row
  rw [sum_support] at row
  rcases h.2 with pp|nn
  · have hh (i : Cell) (hi : i ∈ (support r).toFinset) : 0<(r i:ℝ)*w i := by
      have hh : 0<r i := of_decide_eq_true (List.all_eq_true.mp pp _ (List.mem_toFinset.mp hi))
      exact mul_pos (by exact_mod_cast hh) (pos i)
    exact (Finset.sum_pos hh ne).ne' row
  · have hh (i : Cell) (hi : i ∈ (support r).toFinset) : (r i:ℝ)*w i<0 := by
      have hh : r i<0 := of_decide_eq_true (List.all_eq_true.mp nn _ (List.mem_toFinset.mp hi))
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hh) (pos i)
    exact (Finset.sum_neg hh ne).ne row

private theorem repeated_contradiction (n : ℕ) {r : Row} {w : Cell → ℝ}
    (distinct : ∀ i j, i≠j → i.val≤3 → j.val≤3 → labelAt n i=labelAt n j → w i≠w j)
    (width : ∀ i, r i≠0 → i.val≤3) (row : Holds w r) (s : repeated n r) : False := by
  unfold repeated at s
  split at s
  · rename_i i j hij
    have same : labelAt n i=labelAt n j ∧ r i+r j=0 := by simpa using s
    have hi : r i≠0 := (support_mem r i).mp (by rw [hij]; simp)
    have hj : r j≠0 := (support_mem r j).mp (by rw [hij]; simp)
    have hne : i≠j := by
      have h : (support r).Nodup := (List.nodup_finRange _).filter _
      simpa [hij] using h
    have sum : (r i:ℝ)*w i+(r j:ℝ)*w j=0 := by
      unfold Holds at row
      rw [sum_support,hij] at row
      simpa [Finset.sum_insert,hne] using row
    have neg : (r j:ℝ)=-(r i:ℝ) := by exact_mod_cast (show r j= -r i by omega)
    rw [neg,neg_mul,←sub_eq_add_neg,←mul_sub] at sum
    exact distinct i j hne (width i hi) (width j hj) same.1
      (sub_eq_zero.mp ((mul_eq_zero.mp sum).resolve_left (by exact_mod_cast hi)))
  · contradiction

private theorem witness_width (n : ℕ) (i : Cell) (hi : i.val>3) : witness n i=0 := by
  have step (ds : List (Fin 4)) (r : Row) (h : r i=0) : (ds.foldl (comb n) r) i=0 := by
    induction ds generalizing r with
    | nil => exact h
    | cons d ds ih =>
      apply ih
      simp [comb,coefficientRow,hi,h]
  exact step _ _ rfl

/-- Each packed obstruction is an exact consequence of the four polynomial
coefficient equations on a rectangle. -/
theorem bad_sound (n : ℕ) (w : Cell → ℝ) (pos : ∀ i, 0<w i)
    (distinct : ∀ i j, i≠j → i.val≤3 → j.val≤3 → labelAt (n%65536) i=labelAt (n%65536) j → w i≠w j)
    (rows : ∀ d, Holds w (coefficientRow (n%65536) d)) (h : bad n) : False := by
  have row := witness_holds _ rows
  rcases Bool.or_eq_true_iff.mp h with s|r
  · exact signed_contradiction pos row s
  · exact repeated_contradiction _ distinct
      (fun i hn => le_of_not_gt (fun hi => hn (witness_width n i hi))) row r


private theorem label_bound {a : ℕ} (h : a ∈ labels) : a<16 := by
  simp [labels] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem pack_positions (a b c d : ℕ) (ha : a<16) (hb : b<16) (hc : c<16) (hd : d<16) :
    nibble (pack a b c d) 0=a ∧ nibble (pack a b c d) 1=b ∧
    nibble (pack a b c d) 2=c ∧ nibble (pack a b c d) 3=d := by
  simp only [nibble,pack,Nat.shiftRight_eq_div_pow]
  norm_num
  omega

private theorem coefficient_bits : ∀ (a : Fin 16) (d : Fin 4), a.val ∈ labels →
    0≤coeff a.val d ∧ a.val.testBit d.val=decide (coeff a.val d≠0) := by decide +kernel

private theorem coefficient_bits_nat {a : ℕ} (h : a ∈ labels) (d : Fin 4) :
    0≤coeff a d ∧ a.testBit d.val=decide (coeff a d≠0) :=
  coefficient_bits ⟨a,label_bound h⟩ d h

private theorem matched_of_equations {a b c d : ℕ} (ha : a ∈ labels) (hb : b ∈ labels)
    (hc : c ∈ labels) (hd : d ∈ labels) {x y z w : ℝ} (px : 0<x) (py : 0<y)
    (pz : 0<z) (pw : 0<w)
    (eq : ∀ k, (coeff a k:ℝ)*x+(coeff d k:ℝ)*w=(coeff b k:ℝ)*y+(coeff c k:ℝ)*z) :
    matched (pack a b c d) := by
  obtain ⟨ea,eb,ec,ed⟩ := pack_positions _ _ _ _ (label_bound ha) (label_bound hb) (label_bound hc) (label_bound hd)
  simp only [matched,ea,eb,ec,ed,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  by_cases small : i<4
  · let k : Fin 4 := ⟨i,small⟩
    have aa := coefficient_bits_nat ha k; have bb := coefficient_bits_nat hb k
    have cc := coefficient_bits_nat hc k; have dd := coefficient_bits_nat hd k
    change (a.testBit k.val || d.testBit k.val)=(b.testBit k.val || c.testBit k.val)
    rw [aa.2,bb.2,cc.2,dd.2]
    have e := eq k
    by_cases A : coeff a k=0 <;> by_cases B : coeff b k=0 <;>
      by_cases C : coeff c k=0 <;> by_cases D : coeff d k=0 <;>
      simp only [A,B,C,D,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.or_false] <;> try rfl
    all_goals
      have hx : (0:ℝ)≤(coeff a k:ℝ)*x := mul_nonneg (by exact_mod_cast aa.1) px.le
      have hy : (0:ℝ)≤(coeff b k:ℝ)*y := mul_nonneg (by exact_mod_cast bb.1) py.le
      have hz : (0:ℝ)≤(coeff c k:ℝ)*z := mul_nonneg (by exact_mod_cast cc.1) pz.le
      have hw : (0:ℝ)≤(coeff d k:ℝ)*w := mul_nonneg (by exact_mod_cast dd.1) pw.le
      exfalso
      first
      | have hp : (0:ℝ)<(coeff a k:ℝ)*x := mul_pos (by exact_mod_cast lt_of_le_of_ne aa.1 (Ne.symm A)) px
        simp [B,C] at e
        linarith only [e,hp,hw]
      | have hp : (0:ℝ)<(coeff d k:ℝ)*w := mul_pos (by exact_mod_cast lt_of_le_of_ne dd.1 (Ne.symm D)) pw
        simp [B,C] at e
        linarith only [e,hp,hx]
      | have hp : (0:ℝ)<(coeff b k:ℝ)*y := mul_pos (by exact_mod_cast lt_of_le_of_ne bb.1 (Ne.symm B)) py
        simp [A,D] at e
        linarith only [e,hp,hz]
      | have hp : (0:ℝ)<(coeff c k:ℝ)*z := mul_pos (by exact_mod_cast lt_of_le_of_ne cc.1 (Ne.symm C)) pz
        simp [A,D] at e
        linarith only [e,hp,hy]
  · have H : 16 ≤ 2^i := calc
      16=2^4 := by decide
      _≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((label_bound ha).trans_le H),
      Nat.testBit_eq_false_of_lt ((label_bound hb).trans_le H),
      Nat.testBit_eq_false_of_lt ((label_bound hc).trans_le H),
      Nat.testBit_eq_false_of_lt ((label_bound hd).trans_le H)]

def expected (a : ℕ) : List ℕ := labels.flatMap fun b => labels.flatMap fun c =>
  (labels.map (pack a b c)).filter fun k => matched k && !(localPatterns.contains k)

def tableOK (a : ℕ) (t : List ℕ) : Bool := (t.map (· % 65536)==expected a) && t.all bad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked1 : tableOK 1 bad1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked2 : tableOK 2 bad2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked3 : tableOK 3 bad3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked4 : tableOK 4 bad4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked6 : tableOK 6 bad6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked7 : tableOK 7 bad7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked8 : tableOK 8 bad8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked12 : tableOK 12 bad12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked14 : tableOK 14 bad14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked15 : tableOK 15 bad15 := by decide +kernel

private theorem tables {a : ℕ} (ha : a∈labels) : ∃ t, tableOK a t := by
  simp [labels] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨bad1,checked1⟩
  · exact ⟨bad2,checked2⟩
  · exact ⟨bad3,checked3⟩
  · exact ⟨bad4,checked4⟩
  · exact ⟨bad6,checked6⟩
  · exact ⟨bad7,checked7⟩
  · exact ⟨bad8,checked8⟩
  · exact ⟨bad12,checked12⟩
  · exact ⟨bad14,checked14⟩
  · exact ⟨bad15,checked15⟩

private theorem find_witness {a b c d : ℕ} (ha : a∈labels) (hb : b∈labels) (hc : c∈labels)
    (hd : d∈labels) (hm : matched (pack a b c d)) (no : pack a b c d ∉ localPatterns) :
    ∃ n, n%65536=pack a b c d ∧ bad n := by
  obtain ⟨t,check⟩ := tables ha
  have eq : t.map (· % 65536)=expected a := eq_of_beq (Bool.and_eq_true_iff.mp check).1
  have tf := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2
  have h : pack a b c d ∈ expected a := by
    unfold expected
    apply List.mem_flatMap.mpr
    refine ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,List.mem_filter.mpr ⟨?_,?_⟩⟩⟩
    · exact List.mem_map.mpr ⟨d,hd,rfl⟩
    · rw [hm,Bool.true_and]
      simp [no]
  have h' : pack a b c d ∈ t.map (· % 65536) := eq.symm ▸ h
  obtain ⟨n,nt,nk⟩ := List.mem_map.mp h'
  exact ⟨n,nk,tf _ nt⟩

private def pattern (col : Cell → ℕ) (b : Box) : ℕ :=
  pack (col b.1) (col b.2.1) (col b.2.2.1) (col b.2.2.2)

private def corners (b : Box) (i : Cell) : Cell :=
  if i=1 then b.2.1 else if i=2 then b.2.2.1 else if i=3 then b.2.2.2 else b.1

private theorem corners_inj : ∀ (b : Box), b ∈ boxes → ∀ i j,
    i.val≤3 → j.val≤3 → corners b i=corners b j → i=j := by
  intro b hb
  simp only [boxes,List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem pattern_label (col : Cell → ℕ) (b : Box) (types : ∀ i,col i∈labels)
    (i : Cell) (hi : i.val≤3) : labelAt (pattern col b) i=col (corners b i) := by
  obtain ⟨e0,e1,e2,e3⟩ := pack_positions _ _ _ _ (label_bound (types b.1)) (label_bound (types b.2.1))
    (label_bound (types b.2.2.1)) (label_bound (types b.2.2.2))
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  all_goals contradiction

/-- Exact positivity and distinctness force a rectangle into the list
of 202 allowed four-tuples of cubic types. -/
theorem allowed_of_box (col : Cell → ℕ) (am : Cell → ℝ) (types : ∀ i,col i∈labels)
    (pos : ∀ i,0<am i) (distinct : ∀ i j, i≠j → col i=col j → am i≠am j)
    (b : Box) (hb : b∈boxes)
    (rect : ∀ k, (coeff (col b.1) k:ℝ)*am b.1+(coeff (col b.2.2.2) k:ℝ)*am b.2.2.2 =
      (coeff (col b.2.1) k:ℝ)*am b.2.1+(coeff (col b.2.2.1) k:ℝ)*am b.2.2.1) :
    pattern col b ∈ localPatterns := by
  by_contra no
  have hm := matched_of_equations (types b.1) (types b.2.1) (types b.2.2.1) (types b.2.2.2)
    (pos b.1) (pos b.2.1) (pos b.2.2.1) (pos b.2.2.2) rect
  obtain ⟨n,nk,hn⟩ := find_witness (types b.1) (types b.2.1) (types b.2.2.1) (types b.2.2.2) hm no
  let w : Cell → ℝ := am ∘ corners b
  apply bad_sound n w (fun e => pos _) _ _ hn
  · intro i j ij hi hj typeeq
    have nk' : n%65536=pattern col b := nk
    rw [nk',pattern_label col b types i hi,pattern_label col b types j hj] at typeeq
    exact distinct _ _ (fun h => ij (corners_inj b hb i j hi hj h)) typeeq
  · intro k
    have e0 := pattern_label col b types 0 (by decide)
    have e1 := pattern_label col b types 1 (by decide)
    have e2 := pattern_label col b types 2 (by decide)
    have e3 := pattern_label col b types 3 (by decide)
    have nk' : n%65536=pattern col b := nk
    rw [nk']
    unfold Holds
    let used : Finset Cell := {0,1,2,3}
    have trim : (∑ i, (coefficientRow (pattern col b) k i:ℝ)*w i) =
        ∑ i ∈ used, (coefficientRow (pattern col b) k i:ℝ)*w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have gt : i.val>3 := by fin_cases i <;> simp [used] at hi ⊢
      simp [coefficientRow,gt]
    rw [trim]
    have hm0 : (0:Cell) ∉ ({1,2,3}:Finset Cell) := by decide
    have hm1 : (1:Cell) ∉ ({2,3}:Finset Cell) := by decide
    have hm2 : (2:Cell) ∉ ({3}:Finset Cell) := by decide
    have p0 : coefficientRow (pattern col b) k 0=coeff (col b.1) k := by
      change 1*coeff (labelAt (pattern col b) 0) k=coeff (col b.1) k
      rw [e0,one_mul]
      rfl
    have p1 : coefficientRow (pattern col b) k 1= -(coeff (col b.2.1) k) := by
      change (-1)*coeff (labelAt (pattern col b) 1) k= -(coeff (col b.2.1) k)
      rw [e1,neg_one_mul]
      rfl
    have p2 : coefficientRow (pattern col b) k 2= -(coeff (col b.2.2.1) k) := by
      change (-1)*coeff (labelAt (pattern col b) 2) k= -(coeff (col b.2.2.1) k)
      rw [e2,neg_one_mul]
      rfl
    have p3 : coefficientRow (pattern col b) k 3=coeff (col b.2.2.2) k := by
      change 1*coeff (labelAt (pattern col b) 3) k=coeff (col b.2.2.2) k
      rw [e3,one_mul]
      rfl
    have w0 : w 0=am b.1 := rfl
    have w1 : w 1=am b.2.1 := rfl
    have w2 : w 2=am b.2.2.1 := rfl
    have w3 : w 3=am b.2.2.2 := rfl
    change (∑ i ∈ ({0,1,2,3}:Finset Cell), (coefficientRow (pattern col b) k i:ℝ)*w i)=0
    rw [Finset.sum_insert hm0,Finset.sum_insert hm1,Finset.sum_insert hm2,Finset.sum_singleton,
      p0,p1,p2,p3,w0,w1,w2,w3,Int.cast_neg,Int.cast_neg]
    linear_combination rect k


private def grid (a b c d : ℕ) : Cell → ℕ :=
  ![nibble a 0,nibble a 1,nibble b 1,nibble a 2,nibble a 3,nibble b 3,
    nibble c 2,nibble c 3,nibble d 3]

private def endpoint (u : Cell → ℕ) (k : ℕ) : Bool :=
  (List.finRange 9).any (fun e => !(u e).testBit k) &&
  (List.finRange 9).any (fun e => (u e).testBit k)

private def search (z : ℕ) : Bool :=
  (localPatterns.filter (fun a => nibble a 0 == z)).any fun a =>
  (localPatterns.filter (fun b => nibble b 0 == z && nibble b 2 == nibble a 2)).any fun b =>
  (localPatterns.filter (fun c => nibble c 0 == z && nibble c 1 == nibble a 1)).any fun c =>
  (localPatterns.filter (fun d => nibble d 0 == z && nibble d 1 == nibble b 1 &&
    nibble d 2 == nibble c 2)).any fun d =>
  let u := grid a b c d
  endpoint u 0 && endpoint u 3 && boxes.all (fun e => localPatterns.contains (pattern u e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched1 : search 1=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched2 : search 2=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched3 : search 3=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched4 : search 4=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched6 : search 6=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched7 : search 7=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched8 : search 8=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched12 : search 12=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched14 : search 14=false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem searched15 : search 15=false := by decide +kernel

private theorem search_empty {a : ℕ} (h : a ∈ labels) : search a=false := by
  simp [labels] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact searched1
  · exact searched2
  · exact searched3
  · exact searched4
  · exact searched6
  · exact searched7
  · exact searched8
  · exact searched12
  · exact searched14
  · exact searched15

/-- The locally admissible patterns cannot cover a grid whose first and
last cubic coefficients both have a nonempty proper zero set. -/
theorem no_stationary_pattern (u : Cell → ℕ) (types : ∀ i,u i∈labels)
    (first : endpoint u 0) (last : endpoint u 3)
    (all : ∀ e∈boxes, pattern u e ∈ localPatterns) : False := by
  let a := pattern u (0,1,3,4)
  let b := pattern u (0,2,3,5)
  let c := pattern u (0,1,6,7)
  let d := pattern u (0,2,6,8)
  have al : a∈localPatterns := all _ (by simp [boxes])
  have bl : b∈localPatterns := all _ (by simp [boxes])
  have cl : c∈localPatterns := all _ (by simp [boxes])
  have dl : d∈localPatterns := all _ (by simp [boxes])
  have ae : nibble a 0=u 0 ∧ nibble a 1=u 1 ∧ nibble a 2=u 3 ∧ nibble a 3=u 4 :=
    pack_positions _ _ _ _ (label_bound (types 0)) (label_bound (types 1))
      (label_bound (types 3)) (label_bound (types 4))
  have be : nibble b 0=u 0 ∧ nibble b 1=u 2 ∧ nibble b 2=u 3 ∧ nibble b 3=u 5 :=
    pack_positions _ _ _ _ (label_bound (types 0)) (label_bound (types 2))
      (label_bound (types 3)) (label_bound (types 5))
  have ce : nibble c 0=u 0 ∧ nibble c 1=u 1 ∧ nibble c 2=u 6 ∧ nibble c 3=u 7 :=
    pack_positions _ _ _ _ (label_bound (types 0)) (label_bound (types 1))
      (label_bound (types 6)) (label_bound (types 7))
  have de : nibble d 0=u 0 ∧ nibble d 1=u 2 ∧ nibble d 2=u 6 ∧ nibble d 3=u 8 :=
    pack_positions _ _ _ _ (label_bound (types 0)) (label_bound (types 2))
      (label_bound (types 6)) (label_bound (types 8))
  have recon : grid a b c d=u := by
    funext j
    fin_cases j
    · exact ae.1
    · exact ae.2.1
    · exact be.2.1
    · exact ae.2.2.1
    · exact ae.2.2.2
    · exact be.2.2.2
    · exact ce.2.2.1
    · exact ce.2.2.2
    · exact de.2.2.2
  have found : search (u 0) := by
    unfold search
    apply List.any_eq_true.mpr
    refine ⟨a,List.mem_filter.mpr ⟨al,by simp [ae.1]⟩,?_⟩
    apply List.any_eq_true.mpr
    refine ⟨b,List.mem_filter.mpr ⟨bl,by simp [be.1,be.2.2.1,ae.2.2.1]⟩,?_⟩
    apply List.any_eq_true.mpr
    refine ⟨c,List.mem_filter.mpr ⟨cl,by simp [ce.1,ce.2.1,ae.2.1]⟩,?_⟩
    apply List.any_eq_true.mpr
    refine ⟨d,List.mem_filter.mpr ⟨dl,by simp [de.1,de.2.1,de.2.2.1,be.2.1,ce.2.2.1]⟩,?_⟩
    have hb : boxes.all (fun e => localPatterns.contains (pattern u e)) :=
      List.all_eq_true.mpr fun e he => List.contains_iff_mem.mpr (all e he)
    rw [recon]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨first,last⟩,hb⟩
  rw [search_empty (types 0)] at found
  contradiction

/-- The cubic section model with all its zeros at the three marks misses
any physical point in the positive marked chart. -/
theorem stationary_excluded (col : Cell → ℕ) (am : Cell → ℝ) (types : ∀ i,col i∈labels)
    (first : endpoint col 0) (last : endpoint col 3)
    (pos : ∀ i,0<am i) (distinct : ∀ i j, i≠j → col i=col j → am i≠am j)
    (rect : ∀ b∈boxes, ∀ k, (coeff (col b.1) k:ℝ)*am b.1+(coeff (col b.2.2.2) k:ℝ)*am b.2.2.2 =
      (coeff (col b.2.1) k:ℝ)*am b.2.1+(coeff (col b.2.2.1) k:ℝ)*am b.2.2.1) : False :=
  no_stationary_pattern col types first last (fun b hb => allowed_of_box col am types pos distinct b hb (rect b hb))

end OMA.SemiMagicCubes.WholeSquareArrangementCubicStationary

open OMA.SemiMagicCubes.WholeSquareArrangementCubicStationary
#print axioms pack_positions
#print axioms bad_sound
#print axioms allowed_of_box
#print axioms no_stationary_pattern
#print axioms stationary_excluded
