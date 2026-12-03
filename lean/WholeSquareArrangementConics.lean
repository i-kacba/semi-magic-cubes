import WholeSquareArrangementLines

/-! The three branch values of a low-genus conic lift and its exact finite certificate. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementConics

abbrev Cell := Fin 9
abbrev Row := Cell → ℤ
abbrev Box := Cell × Cell × Cell × Cell
abbrev Record := ℕ × ℕ × List (ℕ × ℤ)

/-- Corners in the order NW, NE, SW, SE, with row-major cell indices. -/
def boxes : List Box :=
  [(0,1,3,4),(0,2,3,5),(1,2,4,5),(0,1,6,7),(0,2,6,8),(1,2,7,8),
    (3,4,6,7),(3,5,6,8),(4,5,7,8)]

def anchored : List Box := [(0,1,3,4),(0,2,3,5),(0,1,6,7),(0,2,6,8)]

def bit (m : ℕ) (e : Cell) : Bool := m.testBit e.val

def cleanBox (m : ℕ) (b : Box) : Bool :=
  (bit m b.1).toNat+(bit m b.2.1).toNat+(bit m b.2.2.1).toNat+(bit m b.2.2.2).toNat != 3

def valid (m : ℕ) : Bool := decide (0 < m ∧ m < 511) && boxes.all (cleanBox m)

def maskList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 20, 21, 24, 27, 28, 32, 33, 34, 35, 36, 40, 42, 45, 48, 49, 54, 56, 63, 64, 65, 66, 68, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 96, 97, 98, 100, 112, 113, 118, 128, 129, 130, 132, 133, 136, 137, 138, 140, 144, 145, 146, 148, 149, 160, 161, 162, 164, 168, 170, 173, 192, 195, 196, 216, 219, 220, 224, 227, 228, 256, 257, 258, 259, 260, 264, 265, 266, 268, 272, 273, 274, 276, 280, 283, 284, 288, 289, 290, 291, 292, 320, 322, 325, 336, 338, 341, 360, 362, 365, 384, 385, 390, 392, 393, 398, 432, 433, 438, 448, 455, 504]

private theorem all_masks : (List.range 512).filter valid = maskList := by decide +kernel

def code (a b c : ℕ) (e : Cell) : ℕ :=
  (bit a e).toNat+2*(bit b e).toNat+4*(bit c e).toNat

def covers (a b c : ℕ) : Bool := (a ||| b ||| c) == 511 && (a &&& b &&& c) == 0

def indicator (i e : Cell) : ℤ := if e=i then 1 else 0

def flag (m : ℕ) (e : Cell) : ℤ := if bit m e then 0 else 1

def row (m : ℕ) (b : Box) : Row := fun e =>
  (indicator b.1 e+indicator b.2.2.2 e-indicator b.2.1 e-indicator b.2.2.1 e)*flag m e

def equations (a b c : ℕ) : List Row := [a,b,c].flatMap fun m => anchored.map (row m)

def Holds {F : Type*} [Ring F] (x : Cell → F) (r : Row) : Prop :=
  ∑ e, (r e : F)*x e = 0

def combine (k l : ℤ) (p q : Row) : Row := fun e => k*p e+l*q e

theorem holds_combine {F : Type*} [CommRing F] {x : Cell → F} {p q : Row}
    (hp : Holds x p) (hq : Holds x q) (k l : ℤ) : Holds x (combine k l p q) := by
  simp only [Holds,combine,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  unfold Holds at hp hq
  rw [hp,hq,mul_zero,mul_zero,add_zero]

def support (r : Row) : List Cell := (List.finRange 9).filter fun e => r e != 0

def conflict (a b c : ℕ) (r : Row) : Bool :=
  match support r with
  | [_] => true
  | [i,j] => code a b c i == code a b c j &&
      (decide (0 < r i*r j) || r i+r j == 0)
  | _ => false

def witness (rows : List Row) (w : List (ℕ × ℤ)) : Row :=
  w.foldl (fun r q => match rows[q.1]? with
    | none => r
    | some p => combine 1 q.2 r p) (fun _ => 0)

private theorem witness_sound (rows : List Row) (w : List (ℕ × ℤ)) {x : Cell → ℂ}
    (h : ∀ p ∈ rows, Holds x p) : Holds x (witness rows w) := by
  have stage (w : List (ℕ × ℤ)) (r : Row) (hr : Holds x r) :
      Holds x (w.foldl (fun z q => match rows[q.1]? with
        | none => z
        | some p => combine 1 q.2 z p) r) := by
    induction w generalizing r with
    | nil => exact hr
    | cons q qs ih =>
      apply ih
      change Holds x (match rows[q.1]? with
        | none => r
        | some p => combine 1 q.2 r p)
      split
      · exact hr
      · rename_i p hp
        exact holds_combine hr (h p (List.mem_of_getElem? hp)) _ _
  apply stage
  simp [Holds]

def representatives : List ℕ := [1,3,7,10,14,27,63,78,84,118]

def keys (a : ℕ) : List (ℕ × ℕ) :=
  let bs := maskList.filter (a < ·)
  bs.flatMap fun b => (bs.filter (fun c => decide (b<c) && covers a b c)).map (b, ·)

def tableCheck (a : ℕ) (table : List Record) : Bool :=
  (table.map (fun v => (v.1,v.2.1)) == keys a) && table.all fun v =>
    conflict a v.1 v.2.1 (witness (equations a v.1 v.2.1) v.2.2)

/-- Finite certificate covering each normalized smallest mask. -/
def Complete : Prop := ∀ a ∈ representatives, ∃ t : List Record,
  t.map (fun v => (v.1,v.2.1)) = keys a ∧
  ∀ v ∈ t, conflict a v.1 v.2.1 (witness (equations a v.1 v.2.1) v.2.2)

theorem mask_mem {m : ℕ} (h : valid m) : m ∈ maskList := by
  have hh : decide (0 < m ∧ m < 511) = true :=
    (show decide (0 < m ∧ m < 511) = true ∧ boxes.all (cleanBox m) = true from
      by simpa only [valid,Bool.and_eq_true] using h).1
  have b : m < 511 := (of_decide_eq_true hh : 0 < m ∧ m < 511).2
  rw [← all_masks]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),h⟩

attribute [local irreducible] maskList

private theorem keys_mem {a b c : ℕ} (hb : valid b) (hc : valid c)
    (hab : a<b) (hbc : b<c) (h : covers a b c) : (b,c) ∈ keys a := by
  let bs : List ℕ := maskList.filter (a < ·)
  have bm : b ∈ bs := List.mem_filter.mpr ⟨mask_mem hb,decide_eq_true hab⟩
  have cm : c ∈ bs := List.mem_filter.mpr ⟨mask_mem hc,decide_eq_true (hab.trans hbc)⟩
  have cf : c ∈ bs.filter (fun z => decide (b<z) && covers a b z) :=
    List.mem_filter.mpr ⟨cm,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hbc,h⟩⟩
  change (b,c) ∈ bs.flatMap (fun x => (bs.filter (fun y => decide (x<y) && covers a x y)).map (x, ·))
  exact List.mem_flatMap.mpr ⟨b,bm,List.mem_map_of_mem cf⟩

/-- The data table is checked for its exact keys and for each row witness. -/
theorem all_checked (cert : Complete) {a b c : ℕ} (ha : a ∈ representatives) (hb : valid b) (hc : valid c)
    (hab : a<b) (hbc : b<c) (h : covers a b c) {x : Cell → ℂ}
    (rows : ∀ p ∈ equations a b c, Holds x p) : ∃ r : Row, Holds x r ∧ conflict a b c r := by
  have ha' : ∃ t : List Record,
      t.map (fun v => (v.1,v.2.1)) = keys a ∧
      ∀ v ∈ t, conflict a v.1 v.2.1 (witness (equations a v.1 v.2.1) v.2.2) := cert a ha
  obtain ⟨t,tkeys,twit⟩ := ha'
  have k : (b,c) ∈ keys a := keys_mem hb hc hab hbc h
  have mapped : (b,c) ∈ t.map (fun v : Record => (v.1,v.2.1)) := tkeys.symm ▸ k
  obtain ⟨w,wm,we⟩ := List.mem_map.mp mapped
  have hb' : w.1=b := congrArg Prod.fst we
  have hc' : w.2.1=c := congrArg Prod.snd we
  have bad := twit w wm
  rw [hb',hc'] at bad
  exact ⟨witness (equations a b c) w.2.2,witness_sound _ _ rows,bad⟩

/-- The projective binary chart sends the three branch points to
`[0:1]`, `[1:0]`, `[1:-1]`. Codes are the three-bit zero masks. -/
def quadratic {F : Type*} [CommRing F] (k : ℕ) (s t : F) : F :=
  match k with
  | 1 => s^2
  | 2 => t^2
  | 3 => -s*t
  | 4 => (s+t)^2
  | 5 => s*(s+t)
  | 6 => t*(s+t)
  | _ => 0

def masked {F : Type*} [Zero F] (m : ℕ) (x : Cell → F) : Cell → F :=
  fun e => if bit m e then 0 else x e

def rectangle {F : Type*} [Add F] (v : Cell → F) (b : Box) : Prop :=
  v b.1+v b.2.2.2=v b.2.1+v b.2.2.1

private theorem delta_sum {F : Type*} [Ring F] (y : Cell → F) (i : Cell) :
    ∑ e, (indicator i e:F)*y e=y i := by
  simp [indicator,apply_ite]

theorem holds_row_iff {F : Type*} [CommRing F] (m : ℕ) (x : Cell → F) (b : Box) :
    Holds x (row m b) ↔ rectangle (masked m x) b := by
  unfold Holds rectangle
  have mask (e : Cell) : (flag m e:F)*x e=masked m x e := by
    cases h : bit m e <;> simp [h,masked,flag]
  simp only [row,Int.cast_mul,Int.cast_sub,Int.cast_add,mul_assoc,
    sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,delta_sum,mask]
  constructor <;> intro h <;> linear_combination h

private theorem support_mem (r : Row) (i : Cell) : i ∈ support r ↔ r i≠0 := by
  simp [support]

private theorem sum_support {F : Type*} [CommRing F] (r : Row) (x : Cell → F) :
    ∑ e, (r e:F)*x e = ∑ e ∈ (support r).toFinset, (r e:F)*x e := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  have z : r i=0 := by
    by_contra hn
    exact h (List.mem_toFinset.mpr ((support_mem r i).mpr hn))
  simp [z]

/-- A one-cell relation forces a zero. Two cells of the same type share
an entire quadratic factor, so a sign conflict or equality transfers
to the nine values at the physical point, even over complex parameters. -/
theorem conflict_sound {a b c : ℕ} (p : Cell → ℝ) (x : Cell → ℂ) (s t : ℂ)
    (atPoint : ∀ i, (p i:ℂ)=x i*quadratic (code a b c i) s t)
    (pos : ∀ i, 0<p i) (distinct : Function.Injective p)
    (r : Row) (rel : Holds x r) (bad : conflict a b c r) : False := by
  unfold Holds at rel
  rw [sum_support] at rel
  unfold conflict at bad
  split at bad
  · rename_i i h
    have nz : r i≠0 := (support_mem r i).mp (by rw [h]; simp)
    rw [h] at rel
    have z : (r i:ℂ)*x i=0 := by simpa using rel
    have xi := (mul_eq_zero.mp z).resolve_left (by exact_mod_cast nz)
    have hp := atPoint i
    rw [xi,zero_mul] at hp
    exact (pos i).ne' (by exact_mod_cast hp)
  · rename_i i j h
    have hn : i≠j := by
      have hd : (support r).Nodup := (List.nodup_finRange _).filter _
      simpa [h] using hd
    have hbad : code a b c i=code a b c j ∧ (0<r i*r j ∨ r i+r j=0) := by
      simpa using bad
    obtain ⟨key,signs⟩ := hbad
    rw [h] at rel
    simp [Finset.sum_insert,hn] at rel
    have left := atPoint i
    have right := atPoint j
    rw [← key] at right
    have eq : (r i:ℂ)*(p i:ℂ)+(r j:ℂ)*(p j:ℂ)=0 := by
      rw [left,right]
      linear_combination (quadratic (code a b c i) s t)*rel
    have rr : (r i:ℝ)*p i+(r j:ℝ)*p j=0 := by exact_mod_cast eq
    rcases signs with sg|sg
    · have hpos : (0:ℝ)<(r i:ℝ)*(r j:ℝ) := by exact_mod_cast sg
      rcases (mul_pos_iff.mp hpos) with hpos|hneg
      · exact (add_pos (mul_pos hpos.1 (pos i)) (mul_pos hpos.2 (pos j))).ne' rr
      · exact (add_neg (mul_neg_of_neg_of_pos hneg.1 (pos i))
          (mul_neg_of_neg_of_pos hneg.2 (pos j))).ne rr
    · have ni : r i≠0 := (support_mem r i).mp (by rw [h]; simp)
      have sg' : (r j:ℝ)=-(r i:ℝ) := by exact_mod_cast (show r j= -r i by omega)
      rw [sg',neg_mul,← sub_eq_add_neg,← mul_sub] at rr
      have px := sub_eq_zero.mp ((mul_eq_zero.mp rr).resolve_left (by exact_mod_cast ni))
      exact hn (distinct px)
  · contradiction

/-- All three normalized branch evaluations are constrained by the
same 12 additive rectangle relations. -/
theorem normalized_conic_excluded (cert : Complete) {a b c : ℕ} (ha : a ∈ representatives) (hb : valid b) (hc : valid c)
    (hab : a<b) (hbc : b<c) (cover : covers a b c)
    (x : Cell → ℂ) (s t : ℂ) (p : Cell → ℝ)
    (atPoint : ∀ e, (p e:ℂ)=x e*quadratic (code a b c e) s t)
    (pos : ∀ e, 0<p e) (distinct : Function.Injective p)
    (rect : ∀ m ∈ [a,b,c], ∀ b' ∈ anchored, rectangle (masked m x) b') : False := by
  have hr : ∀ r ∈ equations a b c, Holds x r := by
    intro r h
    obtain ⟨m,hm,ho⟩ := List.mem_flatMap.mp h
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp ho
    exact (holds_row_iff m x b').mpr (rect m hm b' hb')
  obtain ⟨r,h,bad⟩ := all_checked cert ha hb hc hab hbc cover hr
  exact conflict_sound p x s t atPoint pos distinct r h bad


/-- The order conditions at the three marked points in the chosen binary
chart. For a double zero the constant and linear terms vanish. -/
def contact {F : Type*} [CommRing F] (k : ℕ) (a b c : F) : Prop :=
  match k with
  | 1 => c=0 ∧ b=0
  | 2 => a=0 ∧ b=0
  | 3 => c=0 ∧ a=0
  | 4 => a-b+c=0 ∧ b-2*c=0
  | 5 => c=0 ∧ a-b+c=0
  | 6 => a=0 ∧ a-b+c=0
  | _ => False

theorem third_contact_chart {F : Type*} [CommRing F] (a b c u : F) :
    a+b*(u-1)+c*(u-1)^2=(a-b+c)+(b-2*c)*u+c*u^2 := by ring

theorem six_forms {F : Type*} [Field F] {k : ℕ} (a b c : F) (h : contact k a b c) :
    ∃ x : F, ∀ s t : F, a*s^2+b*s*t+c*t^2=x*quadratic k s t := by
  have range : k<7 := by
    by_contra! hbig
    obtain ⟨j,rfl⟩ : ∃ j, k=j+7 := ⟨k-7,by omega⟩
    exact h
  interval_cases k
  · exact h.elim
  · obtain ⟨rfl,rfl⟩ := h; exact ⟨a,fun s t => by simp [quadratic]⟩
  · obtain ⟨rfl,rfl⟩ := h; exact ⟨c,fun s t => by simp [quadratic]⟩
  · obtain ⟨rfl,rfl⟩ := h; exact ⟨-b,fun s t => by simp only [quadratic]; ring⟩
  · obtain ⟨h₁,h₂⟩ := h
    refine ⟨c,fun s t => ?_⟩
    simp only [quadratic]
    linear_combination s^2*h₁ + (s^2+s*t)*h₂
  · obtain ⟨rfl,h⟩ := h
    exact ⟨b,fun s t => by simp only [quadratic]; linear_combination s^2*h⟩
  · obtain ⟨rfl,h⟩ := h
    exact ⟨c,fun s t => by simp only [quadratic]; linear_combination -s*t*h⟩

/-- Combine the rank bound from degree-zero residue vectors on the rational
normalization with Riemann--Hurwitz and the conic hyperplane degree. -/
theorem low_genus_conic_necessary (b rank g rootDegree : ℕ) (low : g≤1)
    (rk : rank≤b-1) (RH : 3*(2*(g:ℤ)-2)=(3:ℤ)^rank*(-6+2*b))
    (deg : 2*3^rank=3*rootDegree) (plane : rootDegree≠2) :
    b=3 ∧ g=1 ∧ rank=2 ∧ rootDegree=6 := by
  have r2 : 2≤rank := by
    by_contra! h
    interval_cases rank <;> norm_num at deg <;> omega
  have bc : b≤3 := by
    have E := WholeSquareArrangementLines.low_genus_image b 0 g (3^rank) (by positivity) low
      (by push_cast; simpa using RH)
    omega
  have b3 : b=3 := by omega
  subst b
  exact ⟨rfl, WholeSquareArrangementLines.conic_three_branch _ _ _
    ⟨by omega,by omega⟩ (by simpa using RH) deg plane⟩


/-- The six scaled forms take value zero on the designated branch mask
and one off it, using the three specified affine representatives. -/
theorem branch_evaluations {F : Type*} [CommRing F] {a b c : ℕ} (covered : covers a b c)
    (e : Cell) :
    quadratic (code a b c e) (0:F) 1=(if bit a e then 0 else 1) ∧
    quadratic (code a b c e) (1:F) 0=(if bit b e then 0 else 1) ∧
    quadratic (code a b c e) (1:F) (-1)=(if bit c e then 0 else 1) := by
  have h : (a ||| b ||| c)=511 ∧ (a &&& b &&& c)=0 := by
    simpa [covers] using covered
  have full : (511:ℕ).testBit e.val=true := by fin_cases e <;> decide
  have zero : (0:ℕ).testBit e.val=false := by simp
  have left := congrArg (fun n : ℕ => n.testBit e.val) h.1
  have right := congrArg (fun n : ℕ => n.testBit e.val) h.2
  simp only [Nat.testBit_or,full] at left
  simp only [Nat.testBit_and,zero] at right
  change ((bit a e || bit b e) || bit c e)=true at left
  change ((bit a e && bit b e) && bit c e)=false at right
  cases ea : bit a e <;> cases eb : bit b e <;> cases ec : bit c e <;>
    simp [ea,eb,ec] at left right <;> norm_num [ea,eb,ec,code,quadratic]

private theorem valid_of_rectangles {F : Type*} [AddZeroClass F] {m : ℕ}
    (hm : 0 < m ∧ m < 511) {x : Cell → F} (nz : ∀ e, x e≠0)
    (rect : ∀ b' ∈ boxes, rectangle (masked m x) b') : valid m := by
  simp only [valid,decide_eq_true hm,Bool.true_and,List.all_eq_true]
  intro b' hb'
  have r := rect b' hb'
  cases nw : bit m b'.1 <;> cases ne : bit m b'.2.1 <;>
    cases sw : bit m b'.2.2.1 <;> cases se : bit m b'.2.2.2 <;>
    simp [nw,ne,sw,se,cleanBox]
  all_goals
    simp only [rectangle,masked,nw,ne,sw,se,Bool.false_eq_true,if_false,if_true,zero_add,add_zero] at r
  · exact nz _ r
  · exact nz _ r.symm
  · exact nz _ r.symm
  · exact nz _ r

/-- Starting with the normalized binary forms, the requisite mask checks
and additive relations follow from the three evaluations. -/
theorem conic_normal_form_excluded (cert : Complete) {a b c : ℕ} (ha : a ∈ representatives)
    (hb : 0<b ∧ b<511) (hc : 0<c ∧ c<511)
    (hab : a<b) (hbc : b<c) (h : covers a b c) (x : Cell → ℂ) (s t : ℂ)
    (p : Cell → ℝ) (val : ∀ e, (p e:ℂ)=x e*quadratic (code a b c e) s t)
    (pos : ∀ e, 0<p e) (dist : Function.Injective p)
    (rect : ∀ S T : ℂ, ∀ b' ∈ boxes, rectangle (fun e => x e*quadratic (code a b c e) S T) b') :
    False := by
  have nz (e : Cell) : x e≠0 := by
    intro h
    have z := val e
    rw [h,zero_mul] at z
    exact (pos e).ne' (by exact_mod_cast z)
  have ev₁ : (fun e => x e*quadratic (code a b c e) (0:ℂ) 1) = masked a x := by
    funext e
    rw [(branch_evaluations h e).1,masked]
    split <;> simp
  have ev₂ : (fun e => x e*quadratic (code a b c e) (1:ℂ) 0) = masked b x := by
    funext e
    rw [(branch_evaluations h e).2.1,masked]
    split <;> simp
  have ev₃ : (fun e => x e*quadratic (code a b c e) (1:ℂ) (-1)) = masked c x := by
    funext e
    rw [(branch_evaluations h e).2.2,masked]
    split <;> simp
  have at₁ := rect 0 1
  have at₂ := rect 1 0
  have at₃ := rect 1 (-1)
  rw [ev₁] at at₁
  rw [ev₂] at at₂
  rw [ev₃] at at₃
  refine normalized_conic_excluded cert ha (valid_of_rectangles hb nz at₂)
    (valid_of_rectangles hc nz at₃) hab hbc h x s t p val pos dist ?_
  intro m hm b' hbox
  have included : b' ∈ boxes := by
    simp only [anchored,List.mem_cons,List.mem_nil_iff,or_false] at hbox
    rcases hbox with rfl|rfl|rfl|rfl <;> simp [boxes]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact at₁ b' included
  · exact at₂ b' included
  · exact at₃ b' included

end OMA.SemiMagicCubes.WholeSquareArrangementConics

open OMA.SemiMagicCubes.WholeSquareArrangementConics
#print axioms holds_combine
#print axioms witness_sound
#print axioms all_checked
#print axioms holds_row_iff
#print axioms conflict_sound
#print axioms normalized_conic_excluded
#print axioms third_contact_chart
#print axioms six_forms
#print axioms low_genus_conic_necessary
#print axioms branch_evaluations
#print axioms conic_normal_form_excluded
