import RectangleSquareClasses
import EdgeProductThreeTernary
import EdgeProductThreeControls

/-! The ramified opposite-corner twists are the quartets separated by an edge
of the six-mark residue tree. The pair order is 01, 12, 02 on both axes. -/

namespace OMA.SemiMagicCubes.RectangleRamificationTree

open RectangleSquareClasses ThreeAdicPatterns ThreeAdicTree ResearchClaims

abbrev val (z : ℤ) := padicValInt 3 z

private theorem residue (s : ℚ) : diagonalAtThree s ↔ (s.num : ZMod 3)=(s.den : ZMod 3) := by
  unfold diagonalAtThree
  calc
    _ ↔ ((s.num-(s.den : ℤ) : ℤ) : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
    _ ↔ _ := by push_cast; exact sub_eq_zero

theorem cube_preserves (r : ℚ) : diagonalAtThree (r^3) ↔ diagonalAtThree r := by
  rw [residue,residue,Rat.num_pow,Rat.den_pow]
  push_cast
  have frob : ∀ a : ZMod 3, a^3=a := by decide
  rw [frob,frob]

private theorem nondiv_den {s : ℚ} (e : diagonalAtThree s) : ¬ (3 : ℤ) ∣ (s.den : ℤ) := by
  intro hd
  have cp : IsCoprime s.num (s.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using s.reduced)
  have hn : (3 : ℤ) ∣ s.num := by simpa using dvd_add e hd
  exact (Nat.prime_iff_prime_int.mp Nat.prime_three).not_isUnit (cp.isUnit_of_dvd' hn hd)

/-- A nontrivial fraction is a principal 3-adic unit exactly when subtraction
raises its valuation above the denominator valuation. -/
theorem fraction_test {s : ℚ} {A B : ℤ} (hb : B≠0) (hn : A≠B) (e : s*(B : ℚ)=A) :
    diagonalAtThree s ↔ val B < val (A-B) := by
  have den : (s.den : ℤ)≠0 := by exact_mod_cast s.den_nz
  have eq : (s.num-(s.den : ℤ))*B=(A-B)*s.den := by
    have q : ((s.num : ℚ)-s.den)*B=((A : ℚ)-B)*s.den := by
      rw [← s.mul_den_eq_num]
      linear_combination (s.den : ℚ)*e
    exact_mod_cast q
  have diff : s.num-(s.den : ℤ)≠0 := fun h =>
    (mul_ne_zero (sub_ne_zero.mpr hn) den) (by rw [← eq,h,zero_mul])
  have v := congrArg (padicValInt 3) eq
  rw [padicValInt.mul diff hb,padicValInt.mul (sub_ne_zero.mpr hn) den] at v
  constructor
  · intro h
    have unit : padicValInt 3 (s.den : ℤ)=0 := padicValInt.eq_zero_of_not_dvd (nondiv_den h)
    rw [unit,add_zero] at v
    have dvd1 : (3 : ℤ)^1 ∣ s.num-(s.den : ℤ) := by simpa [diagonalAtThree] using h
    have pos := le_val_of_dvd diff dvd1
    unfold val at *
    omega
  · intro h
    by_contra hd
    have zero : padicValInt 3 (s.num-(s.den : ℤ))=0 := padicValInt.eq_zero_of_not_dvd hd
    rw [zero,zero_add] at v
    unfold val at *
    omega

/-- The diagonal bit computed directly on the four cube values. -/
def face (V : Grid ℤ) (i k j l : Fin 3) : Bool :=
  decide (val (V i l*V k j)<val (V i j*V k l-V i l*V k j))

abbrev pair (p : Fin 3) : Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)] p

def mask (V : Grid ℤ) : ℕ := ThreeAdicTernary.mask9 fun p q =>
  face V (pair (2-p)).1 (pair (2-p)).2 (pair (2-q)).1 (pair (2-q)).2

private theorem tri {m : Fin 6 → ℤ} (hm : Function.Injective m) {i j k : Fin 6}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let a := pv m i j; let b := pv m i k; let c := pv m j k
    (a=b ∧ a≤c) ∨ (a=c ∧ a≤b) ∨ (b=c ∧ b≤a) := by
  dsimp only
  have x := pv_ultra hm ij k
  have y := pv_ultra hm ik j
  have z := pv_ultra hm jk i
  rw [pv_comm m k j] at x
  rw [pv_comm m j i] at z
  omega

private def Triple (a b c : ℕ) := (a=b ∧ a≤c) ∨ (a=c ∧ a≤b) ∨ (b=c ∧ b≤a)

private theorem quartet {a b c d e f : ℕ} (ac : Triple a c e) (ad : Triple a d f)
    (bc : Triple b c d) (be : Triple b e f) :
    d+e<a+b ↔ (c<a ∧ d<a) ∨ (c<b ∧ e<b) := by
  rcases ac with h|h|h <;> rcases ad with k|k|k <;> rcases bc with j|j|j <;>
    rcases be with l|l|l <;> omega

private def separated (N : ℕ) (i k j l : Fin 6) : Bool :=
  N.testBit i && N.testBit k && !N.testBit j && !N.testBit l

private theorem ball_iff {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree} (ht : Good m 63 t)
    {i k j l : Fin 6} (ik : i≠k) (ij : i≠j) (il : i≠l) :
    (∃ N ∈ t, separated N i k j l=true) ↔ pv m i j<pv m i k ∧ pv m i l<pv m i k := by
  constructor
  · rintro ⟨N,hn,s⟩
    obtain ⟨⟨⟨a,n,rfl⟩,_⟩,_⟩ := (ht.1 N).mp hn
    simp only [separated,Bool.and_eq_true,Bool.not_eq_true'] at s
    have far (u : Fin 6) (hu : (ball m a n).testBit u=false) : pv m i u<n := by
      by_contra! h
      have inside := ball_sub hm s.1.1.1 (le_refl n) u (mem_ball.mpr (Or.inr h))
      simp [hu] at inside
    have d := diam hm s.1.1.1 s.1.1.2 ik
    exact ⟨lt_of_lt_of_le (far _ s.1.2) d,lt_of_lt_of_le (far _ s.2) d⟩
  · rintro ⟨hj,hl⟩
    let B := ball m i (pv m i k)
    have hi : B.testBit i=true := ball_self ..
    have hk : B.testBit k=true := mem_ball.mpr (Or.inr le_rfl)
    have no (u : Fin 6) (hu : i≠u) (h : pv m i u<pv m i k) : B.testBit u=false :=
      Bool.eq_false_iff.mpr fun s => (mem_ball.mp s).elim hu.symm (not_le.mpr h)
    have root : Sub B 63 := fun j _ => (by fin_cases j <;> decide)
    exact ⟨B,(ht.1 B).mpr ⟨⟨⟨i,_,rfl⟩,i,k,ik,hi,hk⟩,root⟩,by simp [separated,hi,hk,no _ ij hj,no _ il hl]⟩

private def treeFace (t : Tree) (i k j l : Fin 6) : Bool :=
  t.any fun N => separated N i k j l || separated N j l i k

private theorem face_tree {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree} (ht : Good m 63 t)
    {i k j l : Fin 6} (ik : i≠k) (ij : i≠j) (il : i≠l) (kj : k≠j) (kl : k≠l) (jl : j≠l) :
    treeFace t i k j l=true ↔ pv m i l+pv m k j<pv m i k+pv m j l := by
  have e : treeFace t i k j l=true ↔ (∃ N ∈ t, separated N i k j l=true) ∨
      (∃ N ∈ t, separated N j l i k=true) := by
    simp only [treeFace,List.any_eq_true,Bool.or_eq_true]; aesop
  rw [e,ball_iff hm ht ik ij il,ball_iff hm ht jl ij.symm kj.symm,pv_comm m j i,pv_comm m j k]
  exact (quartet (tri hm ik ij kj) (tri hm ik il kl)
    (by simpa only [Triple,pv_comm m j i,pv_comm m l i] using tri hm jl ij.symm il.symm)
    (by simpa only [Triple,pv_comm m j k,pv_comm m l k] using tri hm jl kj.symm kl.symm)).symm

private def faceOfTree (t : Tree) (p q : Fin 3) : Bool :=
  treeFace t (rowL (pair p).1) (rowL (pair p).2) (colL (pair q).1) (colL (pair q).2)

private theorem pair_diff (p : Fin 3) : (pair p).1≠(pair p).2 := by fin_cases p <;> decide

private theorem tree_reads_values {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree}
    (ht : Good m 63 t) (p q : Fin 3) :
    faceOfTree t p q = face (fun i j => m (rowL i)-m (colL j))
      (pair p).1 (pair p).2 (pair q).1 (pair q).2 := by
  let i := rowL (pair p).1; let k := rowL (pair p).2
  let j := colL (pair q).1; let l := colL (pair q).2
  have ik : i≠k := rowL_inj (pair_diff p)
  have jl : j≠l := colL_inj (pair_diff q)
  have il : i≠l := rowL_ne_colL _ _; have kj : k≠j := rowL_ne_colL _ _
  have nz {x y : Fin 6} (hne : x≠y) : m x-m y ≠ 0 := sub_ne_zero.mpr (hm.ne hne)
  apply Bool.eq_iff_iff.mpr
  change treeFace t i k j l=true ↔ decide (_ < _)=true
  rw [face_tree hm ht ik (rowL_ne_colL _ _) il kj (rowL_ne_colL _ _) jl,decide_eq_true_eq]
  change _ ↔ val ((m i-m l)*(m k-m j)) < val ((m i-m j)*(m k-m l)-(m i-m l)*(m k-m j))
  rw [show (m i-m j)*(m k-m l)-(m i-m l)*(m k-m j)=(m i-m k)*(m j-m l) by ring]
  simp only [val,pv,padicValInt.mul (nz il) (nz kj),padicValInt.mul (nz ik) (nz jl)]
  rfl

/-- The mask list is little-endian row-major, with pair order 01, 12, 02. -/
def allowed : List ℕ := [0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,
  316,448,457,466,484,511]

private def pack (b : Fin 3 → Fin 3 → Bool) : ℕ := ThreeAdicTernary.mask9 fun i j => b (2-i) (2-j)

private theorem unpack : ∀ m : Fin 512, pack (fun i j => m.val.testBit (3*i.val+j.val))=m.val := by
  decide +kernel

/-- Row-major mask of the cells whose values are divisible by three. -/
def layout (V : Grid ℤ) := pack fun i j => decide ((3 : ℤ) ∣ V i j)

private def ramBits : Array (Fin 512) := #[0,0,0,7,0,448,56,511,0,0,0,2,0,128,16,146,0,0,0,4,0,256,32,292,73,8,64,0,1,0,0,0,0,0,0,1,0,64,8,73,292,32,256,0,4,0,0,0,146,16,128,0,2,0,0,0,511,56,448,0,7,0,0,0]
private def zeroBits : Array (Fin 512) := #[0,0,0,0,0,0,0,0,0,1,8,9,64,65,72,73,0,2,16,18,128,130,144,146,0,3,24,27,192,195,216,219,0,4,32,36,256,260,288,292,0,5,40,45,320,325,360,365,0,6,48,54,384,390,432,438,0,7,56,63,448,455,504,0]

private def readNodes (codes : Array (Fin 512)) : Tree → Fin 512
  | [] => 0
  | n::t => ⟨(codes[n]?.getD 0).val ||| (readNodes codes t).val,
    Nat.or_lt_two_pow (n:=9) (codes[n]?.getD 0).isLt (readNodes codes t).isLt⟩

private theorem read_bit (codes : Array (Fin 512)) (t : Tree) (k : ℕ) :
    (readNodes codes t).val.testBit k=t.any (fun n => (codes[n]?.getD 0).val.testBit k) := by
  induction t with
  | nil => simp [readNodes]
  | cons n t ih => simp only [readNodes,Nat.testBit_or,List.any_cons,ih]

private theorem ram_bit : ∀ (n : Fin 64) (p q : Fin 3),
    (ramBits[n.val]?.getD 0).val.testBit (3*p.val+q.val) =
      (separated n (rowL (pair p).1) (rowL (pair p).2) (colL (pair q).1) (colL (pair q).2) ||
       separated n (colL (pair q).1) (colL (pair q).2) (rowL (pair p).1) (rowL (pair p).2)) := by
  decide +kernel

private theorem zero_bit : ∀ (n : Fin 64) (i j : Fin 3),
    (zeroBits[n.val]?.getD 0).val.testBit (3*i.val+j.val) =
      ((n.val != 63) && n.val.testBit (rowL i) && n.val.testBit (colL j)) := by decide +kernel

private theorem any_eq {t : Tree} {f g : ℕ → Bool} (h : ∀ n ∈ t, f n=g n) : t.any f=t.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  aesop

private theorem small_node {m : Fin 6 → ℤ} {t : Tree} (ht : Good m 63 t) {n : ℕ} (hn : n∈t) : n<64 := by
  obtain ⟨⟨⟨a,r,rfl⟩,_⟩,_⟩ := (ht.1 n).mp hn
  exact ball_lt ..

private theorem read_ram {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree} (ht : Good m 63 t) :
    mask (fun i j => m (rowL i)-m (colL j))=(readNodes ramBits t).val := by
  let f := fun (p q : Fin 3) => face (fun i j => m (rowL i)-m (colL j))
    (pair p).1 (pair p).2 (pair q).1 (pair q).2
  change pack f=_
  refine (congrArg pack (show f=(fun p q => (readNodes ramBits t).val.testBit (3*p.val+q.val)) from ?_)).trans (unpack _)
  funext p q
  dsimp only [f]
  rw [← tree_reads_values hm ht,read_bit]
  exact any_eq fun n hn => (ram_bit ⟨n,small_node ht hn⟩ p q).symm

/-- Each row gives the cell nonunit mask and its complete list of local twist masks. -/
def joint : List (ℕ × List ℕ) := [
  (0,[511]),
  (7,[56,121,186,316,511]),
  (56,[448,457,466,484,511]),
  (63,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511]),
  (73,[146,151,186,466,511]),
  (78,[16,56,146,186]),
  (113,[128,146,448,466]),
  (118,[0,1,4,7,16,128,146,151]),
  (146,[292,295,316,484,511]),
  (149,[32,56,292,316]),
  (170,[256,292,448,484]),
  (173,[0,1,2,7,32,256,292,295]),
  (219,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511]),
  (220,[0,1,16,32,56,64,73,121]),
  (227,[0,1,8,73,128,256,448,457]),
  (228,[1,7,73,79]),
  (283,[0,2,4,7,8,64,73,79]),
  (284,[64,73,448,457]),
  (291,[8,56,73,121]),
  (292,[73,79,121,457,511]),
  (338,[4,7,292,295]),
  (341,[0,4,32,64,128,292,448,484]),
  (362,[0,4,8,16,56,256,292,316]),
  (365,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511]),
  (393,[2,7,146,151]),
  (398,[0,2,16,64,146,256,448,466]),
  (433,[0,2,8,32,56,128,146,186]),
  (438,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511]),
  (448,[7,79,151,295,511]),
  (455,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511]),
  (504,[0,1,2,4,7,8,16,32,56,64,73,79,121,128,146,151,186,256,292,295,316,448,457,466,484,511])]

def candidates (z : ℕ) := (joint.lookup z).getD []

private def topologyOK (t : Tree) : Bool :=
  let m := (readNodes ramBits t).val
  let z := (readNodes zeroBits t).val
  allowed.contains m && (!(joint.lookup z).isSome || (candidates z).contains m)

open Lean Elab Command in
elab "check_ramification_splits" : command => do
  let splits := children 63
  let mut certs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] := #[]
  for (cs,i) in splits.zipIdx do
    let name := mkIdent (Name.mkSimple s!"ramificationSplit{i}")
    elabCommand (← `(private theorem $name : (below 4 63 $(quote cs)).all topologyOK=true := by decide +kernel))
    certs := certs.push (← `(Parser.Tactic.simpLemma| $name:term))
  let name := mkIdent `split_table
  elabCommand (← `(private theorem $name : ∀ cs ∈ children 63, (below 4 63 cs).all topologyOK=true := by
    have e : children 63 = $(quote splits) := by decide +kernel
    rw [e]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,$[$certs],*]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_ramification_splits

private theorem checked_tree {t : Tree} (ht : t∈trees 5 63) : topologyOK t=true := by
  rw [trees_succ,if_neg (by decide)] at ht
  obtain ⟨cs,hcs,ht⟩ := List.mem_flatMap.mp ht
  exact List.all_eq_true.mp (split_table cs hcs) t ht

/-- All six-mark additive grids of distinct marks obey the same 26-mask bound. -/
theorem six_mark_bound (m : Fin 6 → ℤ) (hm : Function.Injective m) :
    mask (fun i j => m (rowL i)-m (colL j)) ∈ allowed := by
  obtain ⟨t,mt,ht⟩ := root_tree hm
  rw [read_ram hm ht]
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (checked_tree mt)).1

/-- The applicability to actual integral roots includes unbounded cell valuations
and does not require primitivity. -/
theorem grid_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    mask (fun i j => g i j^3) ∈ allowed := by
  have h := six_mark_bound (marks g) (marks_injective g hg.2.1 hg.2.2.1 hg.2.2.2.1)
  simpa only [marks_cell g hg.2.2.2.2] using h

/-- The certified bit for each nondegenerate face is exactly divisibility of
its squarefree twist by 3 via RectangleSquareClasses.finite_square_class. -/
theorem root_face {g : Grid ℤ} (hg : SortedRootGrid g) {i k j l : Fin 3} (ik : i≠k) (jl : j≠l) :
    diagonalAtThree (ratio (fun a b => (g a b : ℚ)) i k j l) ↔
      face (fun a b => g a b^3) i k j l = true := by
  let a := g i j; let b := g i l; let c := g k j; let d := g k l
  have bp : 0<b := hg.2.1 i l
  have cp : 0<c := hg.2.1 k j
  have mono := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective
  have ab : a^3≠b^3 := fun e => jl (hg.1 (mono e : g i j=g i l)).2
  have ac : a^3≠c^3 := fun e => ik (hg.1 (mono e : g i j=g k j)).1
  have rect : a^3+d^3=b^3+c^3 := by
    dsimp [a,b,c,d]
    linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 k l,hg.2.2.2.2 i l,hg.2.2.2.2 k j]
  have neq : a^3*d^3≠b^3*c^3 := by
    intro e
    apply mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)
    linear_combination a^3*rect-e
  rw [← cube_preserves]
  simp only [face,decide_eq_true_eq]
  apply fraction_test (mul_ne_zero (pow_ne_zero _ bp.ne') (pow_ne_zero _ cp.ne')) neq
  change (((a : ℚ)*d/((b : ℚ)*c))^3)*((b^3*c^3 : ℤ) : ℚ) = ((a^3*d^3 : ℤ) : ℚ)
  push_cast
  field_simp [show (b : ℚ)≠0 by exact_mod_cast bp.ne',show (c : ℚ)≠0 by exact_mod_cast cp.ne']

private def line (p : Fin 3) : ℕ := 7 <<< (3*p.val)
private def column (q : Fin 3) : ℕ := 73 <<< q.val

/-- Exact shape and count certificate within the earlier 50 gluing masks. -/
theorem shape_table :
    allowed.Nodup ∧ allowed.length=26 ∧ (∀ m ∈ allowed, m ∈ ramificationMasks) ∧
    ∀ m : Fin 512, (m.val ∈ allowed ↔
      m.val=0 ∨ (∃ i : Fin 9, m.val=2^i.val) ∨ (∃ i, m.val=line i) ∨
      (∃ j, m.val=column j) ∨ (∃ i j, m.val=line i ||| column j) ∨ m.val=511) := by
  decide +kernel

theorem mask_bit (V : Grid ℤ) (p q : Fin 3) :
    (mask V).testBit (3*p.val+q.val) = face V (pair p).1 (pair p).2 (pair q).1 (pair q).2 := by
  let b := fun (i j : Fin 3) => face V (pair (2-i)).1 (pair (2-i)).2 (pair (2-j)).1 (pair (2-j)).2
  have e := ThreeAdicTernary.maskPat_mask9 b (2-p) (2-q)
  fin_cases p <;> fin_cases q <;> exact e

/-- Counts of masks by Hamming weight, in order from zero through nine. -/
theorem counts : (List.range 10).map (fun k =>
    allowed.countP (fun n => (List.range 9).countP n.testBit == k)) = [1,9,0,6,0,9,0,0,0,1] := by
  decide +kernel

private theorem residue_unit (x : ℤ_[3]) : ‖x-1‖<1 ↔ PadicInt.toZMod x=1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-- Passing between a p-adic root ratio and its cube preserves the principal unit bit at 3. -/
theorem local_cube (s : ℚ_[3]) : ‖s^3-1‖<1 ↔ ‖s-1‖<1 := by
  by_cases hs : ‖s‖≤1
  · let x : ℤ_[3] := ⟨s,hs⟩
    change ‖x^3-1‖<1 ↔ ‖x-1‖<1
    rw [residue_unit,residue_unit,map_pow]
    have frob : ∀ a : ZMod 3, a^3=a := by decide
    rw [frob]
  · have far (u : ℚ_[3]) (h : 1<‖u‖) : ¬ ‖u-1‖<1 := by
      have n : ‖u‖ ≠ ‖-(1 : ℚ_[3])‖ := by simpa using h.ne'
      rw [sub_eq_add_neg,Padic.add_eq_max_of_ne n,norm_neg,norm_one,max_eq_left h.le]
      exact not_lt_of_ge h.le
    have h := lt_of_not_ge hs
    exact iff_of_false (far _ (by rw [norm_pow]; exact one_lt_pow₀ h (by decide))) (far _ h)

/-- A root ratio cubing to A/B can be tested using the two integer valuations,
including roots and denominators of arbitrary 3-adic order. -/
theorem local_face {s : ℚ_[3]} {A B : ℤ} (hb : B≠0) (hn : A≠B)
    (e : s^3*(B : ℚ_[3])=A) : ‖s-1‖<1 ↔ val B<val (A-B) := by
  have b : (B : ℚ_[3])≠0 := by exact_mod_cast hb
  have d : ((A-B : ℤ) : ℚ_[3])≠0 := by exact_mod_cast sub_ne_zero.mpr hn
  have eq : s^3-1=((A-B : ℤ) : ℚ_[3])/B := by
    apply (eq_div_iff b).mpr
    push_cast
    linear_combination e
  rw [← local_cube,eq,norm_div,div_lt_one (norm_pos_iff.mpr b),
    Padic.norm_eq_zpow_neg_valuation d,Padic.norm_eq_zpow_neg_valuation b,
    Padic.valuation_intCast,Padic.valuation_intCast]
  norm_cast
  change (3 : ℝ)^(-((val (A-B) : ℕ) : ℤ)) < 3^(-((val B : ℕ) : ℤ)) ↔ _
  rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<3),neg_lt_neg_iff, Nat.cast_lt]

/-- Each certificate records six indices into one of the six mark sets.
The low six octal digits are the indices; the remaining digit selects the set. -/
private def templates : Array (Array ℤ) := #[#[0,1,27,28,730,757],
  #[0,1,27,28,756,757],
  #[0,1,27,28,757,20440],
  #[0,1,28,730,757,20440],
  #[0,1,28,757,19711,20440],
  #[0,1,28,757,20440,551881]]

private def values (code : ℕ) (i j : Fin 3) : ℤ :=
  let marks := templates[code/8^6]?.getD #[]
  let mark := fun k : ℕ => marks[code/8^k%8]?.getD 0
  mark i + 27^5*(4*(i.val : ℤ)+1) - (mark (j.val+3)-27^5*(j.val : ℤ))

private def certificates : List (ℕ × List (ℕ × ℕ)) := [
  (0,[(511,439056)]),
  (7,[(56,701060),(121,153217),(186,178305),(316,181889),(511,706177)]),
  (56,[(448,701088),(457,153224),(466,178312),(484,181896),(511,706184)]),
  (63,[(0,1229338),(1,1483299),(2,1382947),(4,1397283),(7,1417772),(8,906252),(16,960012),(32,963596),(56,1487884),(64,906273),(73,907281),(79,864812),(121,1201674),(128,960033),(146,968209),(151,889900),(186,1226762),(256,963617),(292,964625),(295,893484),(316,1230346),(448,1487905),(457,1201681),(466,1226769),(484,1230353),(511,967705)]),
  (73,[(146,592665),(151,68321),(186,67929),(466,68377),(511,590691)]),
  (78,[(16,395978),(56,394074),(146,404168),(186,402264)]),
  (113,[(128,432280),(146,440456),(448,430362),(466,438538)]),
  (118,[(0,181273),(1,693283),(4,578595),(7,627756),(16,701452),(128,701473),(146,705561),(151,177185)]),
  (146,[(292,610585),(295,86241),(316,82265),(484,86297),(511,594275)]),
  (149,[(32,413898),(56,397658),(292,414920),(316,398680)]),
  (170,[(256,443032),(292,444040),(448,426778),(484,427786)]),
  (173,[(0,174105),(1,696867),(2,567843),(7,631340),(32,697868),(256,697889),(292,698393),(295,173601)]),
  (219,[(0,1071313),(1,1333009),(2,801378),(4,808546),(7,808217),(8,1332876),(16,801553),(32,808721),(56,800097),(64,1332897),(73,1333457),(79,809113),(121,809162),(128,801546),(146,1317658),(151,1055458),(186,1055066),(256,808714),(292,1331994),(295,1069794),(316,1065818),(448,808161),(457,809169),(466,1055514),(484,1069850),(511,799586)]),
  (220,[(0,88264),(1,612104),(16,596760),(32,611096),(56,602976),(64,611936),(73,612552),(121,87816)]),
  (227,[(0,88257),(1,612097),(8,611908),(73,612545),(128,596739),(256,611075),(448,602948),(457,87809)]),
  (228,[(1,414416),(7,283362),(73,415312),(79,284258)]),
  (283,[(0,88089),(2,596515),(4,610851),(7,602668),(8,611852),(64,611873),(73,612377),(79,87585)]),
  (284,[(64,414360),(73,415368),(448,283418),(457,284426)]),
  (291,[(8,442570),(56,311642),(73,443592),(121,312664)]),
  (292,[(73,696601),(79,172257),(121,139609),(457,172313),(511,565603)]),
  (338,[(4,443088),(7,426722),(292,443984),(295,427618)]),
  (341,[(0,174273),(4,698113),(32,697924),(64,697091),(128,568067),(292,698561),(448,631620),(484,173825)]),
  (362,[(0,174280),(4,698120),(8,697112),(16,568088),(56,631648),(256,697952),(292,698568),(316,173832)]),
  (365,[(0,1214673),(1,951906),(2,887394),(4,1476369),(7,951577),(8,952081),(16,887569),(32,1476236),(56,886113),(64,952074),(73,1475354),(79,1213154),(121,1180506),(128,887562),(146,1346330),(151,1084130),(186,1083738),(256,1476257),(292,1476817),(295,952473),(316,952522),(448,951521),(457,1213210),(466,1084186),(484,952529),(511,885602)]),
  (393,[(2,432336),(7,430306),(146,440400),(151,438370)]),
  (398,[(0,181441),(2,701697),(16,701508),(64,693507),(146,705729),(256,578819),(448,628036),(466,177409)]),
  (433,[(0,181448),(2,701704),(8,693528),(32,578840),(56,628064),(128,701536),(146,705736),(186,177416)]),
  (438,[(0,1229009),(1,962658),(2,1487121),(4,905314),(7,958745),(8,962833),(16,1486988),(32,905489),(56,893281),(64,962826),(73,1478938),(79,1216738),(121,1184090),(128,1487009),(146,1491153),(151,966809),(186,966858),(256,905482),(292,1364250),(295,1102050),(316,1098074),(448,958689),(457,1216794),(466,966865),(484,1102106),(511,889186)]),
  (448,[(7,701200),(79,153168),(151,178256),(295,181840),(511,706128)]),
  (455,[(0,1229506),(1,906497),(2,960257),(4,963841),(7,1488129),(8,906308),(16,960068),(32,963652),(56,1487940),(64,1483523),(73,907393),(79,1201793),(121,1201730),(128,1383171),(146,968321),(151,1226881),(186,1226818),(256,1397507),(292,964737),(295,1230465),(316,1230402),(448,1418052),(457,865092),(466,890180),(484,893764),(511,967873)]),
  (504,[(0,1229520),(1,906504),(2,960264),(4,963848),(7,1488136),(8,1483544),(16,1383192),(32,1397528),(56,1418080),(64,906336),(73,907400),(79,1201800),(121,865120),(128,960096),(146,968328),(151,1226888),(186,890208),(256,963680),(292,964744),(295,1230472),(316,893792),(448,1487968),(457,1201744),(466,1226832),(484,1230416),(511,967880)])]

private def Ready (x : ℤ) := ∃ k : Fin 5, let F : ℤ := 3^(3*k.val)
  x=F*(x/F) ∧ ((x/F)%27=1 ∨ (x/F)%27=26)

private instance (x : ℤ) : Decidable (Ready x) := by unfold Ready; infer_instance

/-- Ordered positive distinct integer values with primitive content. -/
def OrderedPrimitive (V : Grid ℤ) : Prop :=
  (∀ i j, 0<V i j) ∧ (∀ i j k, j<k → V i j<V i k) ∧ (∀ i k j, i<k → V i j<V k j) ∧
  (∀ i j k l, V i j=V k l → i=k ∧ j=l) ∧
  Finset.univ.gcd (fun p : Fin 3 × Fin 3 => (V p.1 p.2).natAbs)=1

private instance (V : Grid ℤ) : Decidable (OrderedPrimitive V) := by unfold OrderedPrimitive; infer_instance

private theorem listed : certificates.map (fun b => (b.1,b.2.map Prod.fst))=joint := by decide +kernel

private def verifies (z : ℕ) (s : ℕ × ℕ) : Bool :=
  let V := values s.2
  decide (OrderedPrimitive V ∧ (∀ i j, Ready (V i j)) ∧ layout V=z ∧ mask V=s.1)

open Lean Elab Command in
elab "check_ramification_witnesses" : command => do
  let mut certs : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] := #[]
  for ((z,cs),i) in certificates.zipIdx do
    let name := mkIdent (Name.mkSimple s!"witnessRow{i}")
    elabCommand (← `(private theorem $name : ($(quote cs) : List (ℕ × ℕ)).all (verifies $(quote z))=true := by decide +kernel))
    certs := certs.push (← `(Parser.Tactic.simpLemma| $name:term))
  let name := mkIdent `verified_rows
  elabCommand (← `(private theorem $name : ∀ b ∈ certificates, b.2.all (verifies b.1)=true := by
    have e : certificates = $(quote certificates) := by decide +kernel
    rw [e]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,$[$certs],*]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
check_ramification_witnesses

private theorem ready_cube {x : ℤ} (hx : Ready x) : ∃ t : ℤ_[3], t^3=x := by
  obtain ⟨k,hx,h⟩ := hx
  let f : ℤ := 3^(3*k.val)
  let u := x/f
  have root (w : ℤ) (hw : w%3≠0) (d : (27 : ℤ) ∣ w^3-u) : ∃ t : ℤ_[3], t^3=(u : ℤ_[3]) := by
    obtain ⟨n,hn⟩ := d
    have dvd : (3 : ℤ_[3])^3 ∣ (w : ℤ_[3])^3-u := by
      refine ⟨(n : ℤ_[3]),?_⟩
      norm_num
      exact_mod_cast hn
    obtain ⟨t,ht,_⟩ := ThreeControls.cube_root (K:=3) le_rfl (ThreeControls.isUnit_of_coprime hw) dvd
    exact ⟨t,ht⟩
  change u%27=1 ∨ u%27=26 at h
  have unit : ∃ t : ℤ_[3], t^3=(u : ℤ_[3]) := by
    rcases h with h|h
    · exact root 1 (by decide) (by norm_num; omega)
    · exact root (-1) (by decide) (by norm_num; omega)
  obtain ⟨t,ht⟩ := unit
  refine ⟨(3 : ℤ_[3])^k.val*t,?_⟩
  rw [mul_pow,ht,← pow_mul,Nat.mul_comm k.val 3]
  change x=f*u at hx
  exact_mod_cast hx.symm

/-- Every listed joint pattern has ordered primitive positive integral values
with simultaneous cube roots in the 3-adic integers. -/
theorem joint_attained {z n : ℕ} (h : ∃ ms, (z,ms) ∈ joint ∧ n∈ms) :
    ∃ V : Grid ℤ, OrderedPrimitive V ∧ (∀ i j, V i j+V 0 0=V i 0+V 0 j) ∧ layout V=z ∧ mask V=n ∧
      ∃ g : Grid ℤ_[3], ∀ i j, g i j^3=(V i j : ℤ_[3]) := by
  obtain ⟨ms,hm,hn⟩ := h
  rw [← listed] at hm
  obtain ⟨⟨z',cs⟩,hc,e⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
  have ok := List.all_eq_true.mp (verified_rows _ hc) s hs
  obtain ⟨ord,ready,zeq,meq⟩ := of_decide_eq_true ok
  choose g h using fun i j => ready_cube (ready i j)
  exact ⟨values s.2,ord,fun i j => by unfold values; ring,zeq,meq,g,h⟩

private theorem covers : ∀ n∈allowed, ∃ b ∈ joint, n∈b.2 := by decide +kernel

theorem locally_attained {n : ℕ} (hn : n ∈ allowed) :
    ∃ V : Grid ℤ, OrderedPrimitive V ∧ (∀ i j, V i j+V 0 0=V i 0+V 0 j) ∧ mask V=n ∧
      ∃ g : Grid ℤ_[3], ∀ i j, g i j^3=(V i j : ℤ_[3]) := by
  obtain ⟨⟨z,ms⟩,bz,bm⟩ := covers n hn
  obtain ⟨V,o,a,_,m,g,h⟩ := joint_attained ⟨ms,bz,bm⟩
  exact ⟨V,o,a,m,g,h⟩

private theorem all_bits (i : Fin 6) : (63 : ℕ).testBit i = true := by fin_cases i <;> decide

private theorem proper_shared {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree} (ht : Good m 63 t)
    (mixed : ∃ a b : Fin 6, ¬ (3 : ℤ) ∣ m a-m b) {i j : Fin 6} (ij : i≠j) :
    (∃ n ∈ t, n≠63 ∧ n.testBit i=true ∧ n.testBit j=true) ↔ (3 : ℤ) ∣ m i-m j := by
  have div (a b : Fin 6) (ne : a≠b) : 1≤pv m a b ↔ (3 : ℤ) ∣ m a-m b := by
    simpa using le_pv_iff hm ne 1
  constructor
  · rintro ⟨n,hn,ne,h₁,h₂⟩
    obtain ⟨⟨⟨a,r,rfl⟩,_⟩,_⟩ := (ht.1 n).mp hn
    have d := diam hm h₁ h₂ ij
    have pos : 0<r := by
      by_contra! h
      apply ne
      apply mask_ext (ball_lt ..) (by decide)
      intro u
      rw [all_bits]
      exact mem_ball.mpr (Or.inr (by omega))
    exact (div _ _ ij).mp (by omega)
  · intro h
    let B := ball m i 1
    have bi : B.testBit i=true := ball_self ..
    have bj : B.testBit j=true := mem_ball.mpr (Or.inr ((div _ _ ij).mpr h))
    have ne : B≠63 := by
      obtain ⟨a,b,u⟩ := mixed
      intro e
      have ab : a≠b := by rintro rfl; simp at u
      have each (x : Fin 6) : B.testBit x=true := by rw [e]; exact all_bits x
      exact u ((div _ _ ab).mp (diam hm (each a) (each b) ab))
    exact ⟨B,(ht.1 B).mpr ⟨⟨⟨i,1,rfl⟩,i,j,ij,bi,bj⟩,fun p _ => all_bits p⟩,ne,bi,bj⟩

private theorem read_zero {m : Fin 6 → ℤ} (hm : Function.Injective m) {t : Tree} (ht : Good m 63 t)
    (mixed : ∃ a b : Fin 6, ¬ (3 : ℤ) ∣ m a-m b) :
    layout (fun i j => m (rowL i)-m (colL j))=(readNodes zeroBits t).val := by
  unfold layout
  refine (congrArg pack (show _=(fun (p q : Fin 3) => (readNodes zeroBits t).val.testBit (3*p.val+q.val)) from ?_)).trans (unpack _)
  funext i j
  rw [read_bit,any_eq (g := fun n => (n != 63) && n.testBit (rowL i) && n.testBit (colL j))
    (fun n hn => zero_bit ⟨n,small_node ht hn⟩ i j)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,bne_iff_ne]
  simpa only [and_assoc] using (proper_shared hm ht mixed (rowL_ne_colL i j)).symm

private theorem three_cube_zero (x : ℤ) : (3 : ℤ) ∣ x^3 ↔ (x : ZMod 9)^3=0 := by
  rw [← Int.cast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h
    exact ⟨3*k^3,by ring⟩
  · exact dvd_trans (by decide : (3 : ℤ) ∣ 9)

private theorem even_face : ∀ a b c d : ZMod 9, a^3+d^3=b^3+c^3 →
    ((decide (a^3=0)==decide (b^3=0)) == (decide (c^3=0)==decide (d^3=0))) = true := by decide +kernel

private theorem even_digits {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    let b := fun u v => decide ((3 : ℤ) ∣ g u v^3)
    ((b i j==b i l)==(b k j==b k l)) = true := by
  dsimp only
  have e : g i j^3+g k l^3=g i l^3+g k j^3 := by
    linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 k l,hg.2.2.2.2 i l,hg.2.2.2.2 k j]
  have test := even_face _ _ _ _ (by simpa using congrArg (fun a : ℤ => (a : ZMod 9)) e)
  simpa only [three_cube_zero] using test

private def EvenLayout (z : ℕ) := ∀ i j : Fin 3,
    let b := fun (a b : Fin 3) => z.testBit (3*a.val+b.val)
    ((b i j==b i 0)==(b 0 j==b 0 0))=true

private instance (z : ℕ) : Decidable (EvenLayout z) := by unfold EvenLayout; infer_instance

private theorem layout_table : ∀ z : Fin 512, (joint.lookup z.val).isSome=true ↔ z.val≠511 ∧ EvenLayout z.val := by
  decide +kernel

private theorem layout_bit (V : Grid ℤ) (i j : Fin 3) :
    (layout V).testBit (3*i.val+j.val)=decide ((3 : ℤ) ∣ V i j) := by
  let b := fun (i j : Fin 3) => decide ((3 : ℤ) ∣ V (2-i) (2-j))
  have e := ThreeAdicTernary.maskPat_mask9 b (2-i) (2-j)
  fin_cases i <;> fin_cases j <;> exact e

private theorem joint_of_marks {V : Grid ℤ} {m : Fin 6 → ℤ} (hm : Function.Injective m)
    (marksV : ∀ i j, m (rowL i)-m (colL j)=V i j)
    (unit : ∃ i j, ¬ (3 : ℤ) ∣ V i j) (parity : EvenLayout (layout V)) :
    mask V ∈ candidates (layout V) := by
  obtain ⟨t,mt,ht⟩ := root_tree hm
  obtain ⟨a,b,u⟩ := unit
  have mixed : ∃ i j, ¬ (3 : ℤ) ∣ m i-m j := ⟨rowL a,colL b,by simpa only [marksV] using u⟩
  have R : mask V=(readNodes ramBits t).val := by simpa only [marksV] using read_ram hm ht
  have Z : layout V=(readNodes zeroBits t).val := by simpa only [marksV] using read_zero hm ht mixed
  have proper : layout V≠511 := by
    intro e
    have bits : ∀ i j : Fin 3, (511 : ℕ).testBit (3*i.val+j.val)=true := by decide
    have v := layout_bit V a b
    rw [e,bits] at v
    exact u (of_decide_eq_true v.symm)
  have cert := (Bool.and_eq_true_iff.mp (checked_tree mt)).2
  have ok := (layout_table (readNodes zeroBits t)).mpr (by rw [← Z]; exact ⟨proper,parity⟩)
  change (!(joint.lookup _).isSome || _)=true at cert
  rw [ok] at cert
  rw [Z,R]
  exact List.contains_iff_mem.mp (by simpa using cert)

/-- Complete joint necessary condition on the nonunit cells and ramified
rectangles of every primitive integer-root grid. A single unit at 3 suffices. -/
theorem joint_bound {g : Grid ℤ} (hg : SortedRootGrid g) (unit : ∃ i j, ¬(3 : ℤ) ∣ g i j^3) :
    mask (fun i j => g i j^3) ∈ candidates (layout (fun i j => g i j^3)) := by
  apply joint_of_marks (marks_injective g hg.2.1 hg.2.2.1 hg.2.2.2.1) (marks_cell g hg.2.2.2.2) unit
  intro i j
  simp only [layout_bit]
  exact even_digits hg i 0 j 0

private def weight (n : ℕ) := (List.range 9).countP n.testBit

/-- Counts of nonunit layouts and twist masks conditional on each fixed layout. -/
theorem joint_counts : joint.length=31 ∧ (joint.map Prod.fst).Nodup ∧
    (joint.map (fun b => b.2.length)).sum=295 ∧
    (List.range 10).map (fun k => joint.countP fun b => weight b.1 == k)=[1,0,0,6,9,9,6,0,0,0] ∧
    (∀ b ∈ joint, b.2.Nodup ∧ b.2.length=([1,0,0,5,4,8,26,0,0,0] : List ℕ)[weight b.1]!) ∧
    (∀ b ∈ joint, weight b.1=6 → b.2=allowed) := by decide +kernel

/-- The signed unit-face criterion also holds at any common valuation of the four roots. -/
theorem scaled_face {s a b c d : ℤ} (hs : s≠0)
    (e : (s*a)^3+(s*d)^3=(s*b)^3+(s*c)^3)
    (ha : ¬3 ∣ a) (hb : ¬3 ∣ b) (hc : ¬3 ∣ c) (hd : ¬3 ∣ d) :
    diagonalAtThree (((s*a : ℤ) : ℚ)*(s*d)/(((s*b : ℤ) : ℚ)*(s*c))) := by
  have h : s^3*(a^3+d^3)=s^3*(b^3+c^3) := by linear_combination e
  have base := unit_face_three (mul_left_cancel₀ (pow_ne_zero _ hs) h) ha hb hc hd
  have sq : (s : ℚ)≠0 := by exact_mod_cast hs
  convert base using 1
  push_cast
  ring_nf
  field_simp [sq]

/-- The mask on local witnesses reads the principal-unit status of their
actual 3-adic root ratios. -/
theorem local_root_bit {V : Grid ℤ} (ord : OrderedPrimitive V)
    (add : ∀ i j, V i j+V 0 0=V i 0+V 0 j) {g : Grid ℤ_[3]} (roots : ∀ i j, g i j^3=(V i j : ℤ_[3]))
    {i k j l : Fin 3} (ik : i≠k) (jl : j≠l) :
    ‖((g i j : ℚ_[3])*g k l/((g i l : ℚ_[3])*g k j))-1‖<1 ↔ face V i k j l=true := by
  let A := V i j*V k l
  let B := V i l*V k j
  have B0 : B≠0 := mul_ne_zero (ord.1 i l).ne' (ord.1 k j).ne'
  have r : V i j+V k l=V i l+V k j := by linarith only [add i j,add k l,add i l,add k j]
  have sep : A≠B := by
    intro e
    have a : V i j≠V i l := fun eq => jl (ord.2.2.2.1 _ _ _ _ eq).2
    have b : V i j≠V k j := fun eq => ik (ord.2.2.2.1 _ _ _ _ eq).1
    apply mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)
    dsimp [A,B] at e
    linear_combination V i j*r-e
  have pow (a b : Fin 3) : (g a b : ℚ_[3])^3=(V a b : ℚ_[3]) := congrArg (fun x : ℤ_[3] => (x : ℚ_[3])) (roots a b)
  simp only [face,decide_eq_true_eq]
  apply local_face B0 sep
  dsimp [A,B]
  push_cast
  rw [div_pow,mul_pow,mul_pow,pow,pow,pow,pow]
  field_simp [show (V i l : ℚ_[3])≠0 by exact_mod_cast (ord.1 i l).ne',
    show (V k j : ℚ_[3])≠0 by exact_mod_cast (ord.1 k j).ne']

private def cutLayout (a b : Fin 8) := pack fun i j => a.val.testBit i.val == b.val.testBit j.val

/-- Each nonunit layout is equality of a binary row label and a binary column
label. The constant all-nonunit layout is removed by primitivity. -/
theorem layout_shapes : ∀ z : Fin 512, (joint.lookup z.val).isSome=true ↔
    z.val≠511 ∧ ∃ a b : Fin 8, z.val=cutLayout a b := by decide +kernel

/-- At fixed cell layout, list each possible ramification count with the
multiplicity of its mask. The two-line nonunit case admits all 26 masks. -/
theorem joint_weights : ∀ b∈joint,
    (List.range 10).map (fun k => b.2.countP (fun n => weight n == k)) =
      if weight b.1=0 then [0,0,0,0,0,0,0,0,0,1] else if weight b.1=3 then [0,0,0,1,0,3,0,0,0,1]
      else if weight b.1=4 then [0,1,0,2,0,1,0,0,0,0] else if weight b.1=5 then [1,4,0,2,0,1,0,0,0,0]
      else [1,9,0,6,0,9,0,0,0,1] := by decide +kernel

private theorem flag (x : ℤ) {w : ZMod 9} (h : (x : ZMod 9)=w^3) :
    (3 : ℤ) ∣ x ↔ w^3=0 := by
  have e : (9 : ℤ) ∣ 3*x ↔ (3 : ZMod 9)*(x : ZMod 9)=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (3*x) 9).symm
  have q : ∀ a : ZMod 9, 3*a^3=0 ↔ a^3=0 := by decide
  rw [← q w,← h,← e]
  omega

/-- The same joint upper bound applies directly to primitive ordered integer
values with local cube roots. Only their residues modulo nine enter here. -/
theorem local_bound {V : Grid ℤ} (ord : OrderedPrimitive V)
    (add : ∀ i j, V i j+V 0 0=V i 0+V 0 j) {g : Grid ℤ_[3]} (roots : ∀ i j, g i j^3=(V i j : ℤ_[3])) :
    mask V ∈ candidates (layout V) := by
  let m : Fin 6 → ℤ := ![V 0 0,V 1 0,V 2 0,0,V 0 0-V 0 1,V 0 0-V 0 2]
  have cell (i j : Fin 3) : m (rowL i)-m (colL j)=V i j := by
    have e := add i j
    fin_cases i <;> fin_cases j <;> simp [m,rowL,colL] at e ⊢ <;> omega
  have inj : Function.Injective m := by
    have r01 := ord.2.2.1 0 1 0 (by decide)
    have r12 := ord.2.2.1 1 2 0 (by decide)
    have c01 := ord.2.1 0 0 1 (by decide)
    have c12 := ord.2.1 0 1 2 (by decide)
    have pos := ord.1 0 0
    intro a b e
    fin_cases a <;> fin_cases b <;> simp [m] at e ⊢ <;> omega
  have unit : ∃ i j, ¬ (3 : ℤ) ∣ V i j := by
    by_contra! h
    have d : 3 ∣ Finset.univ.gcd (fun p : Fin 3 × Fin 3 => (V p.1 p.2).natAbs) :=
      Finset.dvd_gcd fun p _ => Int.natCast_dvd.mp (h p.1 p.2)
    rw [ord.2.2.2.2] at d
    omega
  apply joint_of_marks inj cell unit
  let w (a b : Fin 3) : ZMod 9 := PadicInt.toZModPow 2 (g a b)
  have rc (a b : Fin 3) : (V a b : ZMod 9)=w a b^3 := by
    simpa only [w,map_pow,map_intCast] using congrArg (PadicInt.toZModPow 2) (roots a b).symm
  intro i j
  simp only [layout_bit,flag _ (rc _ _)]
  apply even_face
  simp only [← rc]
  simpa using congrArg (fun x : ℤ => (x : ZMod 9)) (add i j)

/-- Exact local classification for integer values. Primitivity is ordinary gcd one. -/
theorem local_iff (z n : ℕ) :
    n∈candidates z ↔ ∃ V : Grid ℤ, OrderedPrimitive V ∧ (∀ i j, V i j+V 0 0=V i 0+V 0 j) ∧
      layout V=z ∧ mask V=n ∧ ∃ g : Grid ℤ_[3], ∀ i j, g i j^3=(V i j : ℤ_[3]) := by
  constructor
  · intro hn
    cases e : joint.lookup z with
    | none => simp [candidates,e] at hn
    | some ms =>
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp e
      apply joint_attained
      exact ⟨ms,by simp [eq],by simpa [candidates,e] using hn⟩
  · rintro ⟨V,o,a,rfl,rfl,g,h⟩
    exact local_bound o a h

private def allUnitFaces (z : ℕ) := pack fun p q =>
  let unit := fun (i j : Fin 3) => !z.testBit (3*i.val+j.val)
  unit (pair p).1 (pair q).1 && unit (pair p).1 (pair q).2 &&
    unit (pair p).2 (pair q).1 && unit (pair p).2 (pair q).2

/-- At each fixed primitive nonunit layout, the faces forced to ramify are
exactly its all-unit faces. -/
theorem forced_faces : ∀ b ∈ joint, b.2.foldl (· &&& ·) 511=allUnitFaces b.1 ∧
    weight (allUnitFaces b.1)=(if weight b.1=0 then 9 else if weight b.1=3 then 3
      else if weight b.1=4 then 1 else 0) := by decide +kernel

/-- In a five-nonunit layout the unique all-nonunit face can ramify only
together with a complete line through that face. -/
theorem five_nonunit_face : ∀ b∈joint, weight b.1=5 → ∀ n∈b.2, ∀ p q : Fin 3,
    let nonunit := fun (i j : Fin 3) => b.1.testBit (3*i.val+j.val)
    nonunit (pair p).1 (pair q).1=true → nonunit (pair p).1 (pair q).2=true →
    nonunit (pair p).2 (pair q).1=true → nonunit (pair p).2 (pair q).2=true →
    n.testBit (3*p.val+q.val)=true → n &&& line p=line p ∨ n &&& column q=column q := by
  decide +kernel

/-- Direct interpretation for the squarefree coefficient of any reduced
opposite-corner norm, in the bit order of the certified joint table. -/
theorem twist_bit {g : Grid ℤ} (hg : SortedRootGrid g) (p q : Fin 3) {k c : ℕ}
    (hk : k≠0) (hc : Squarefree c)
    (e : k^2*c=RectangleSquareClasses.norm (ratio (fun i j => (g i j : ℚ))
      (pair p).1 (pair p).2 (pair q).1 (pair q).2)) :
    3 ∣ c ↔ (mask (fun i j => g i j^3)).testBit (3*p.val+q.val)=true := by
  rw [mask_bit,← root_face hg (pair_diff p) (pair_diff q)]
  let r := ratio (fun i j => (g i j : ℚ)) (pair p).1 (pair p).2 (pair q).1 (pair q).2
  change 3 ∣ c ↔ (3 : ℤ) ∣ r.num-(r.den : ℤ)
  change k^2*c=RectangleSquareClasses.norm r at e
  have v := three_exponent r
  rw [← e,Nat.factorization_mul (pow_ne_zero _ hk) hc.ne_zero,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at v
  by_cases h : (3 : ℤ) ∣ r.num-(r.den : ℤ)
  · rw [if_pos h] at v
    exact iff_of_true (by
      by_contra nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd] at v
      omega) h
  · rw [if_neg h] at v
    exact iff_of_false (fun hd => by
      have := Nat.prime_three.factorization_pos_of_dvd hc.ne_zero hd
      omega) h

#print axioms twist_bit
#print axioms cube_preserves
#print axioms fraction_test
#print axioms six_mark_bound
#print axioms grid_bound
#print axioms root_face
#print axioms mask_bit
#print axioms shape_table
#print axioms counts
#print axioms local_cube
#print axioms local_face
#print axioms joint_attained
#print axioms locally_attained
#print axioms joint_bound
#print axioms joint_counts
#print axioms scaled_face
#print axioms local_root_bit
#print axioms layout_shapes
#print axioms joint_weights
#print axioms local_bound
#print axioms local_iff
#print axioms forced_faces
#print axioms five_nonunit_face

end OMA.SemiMagicCubes.RectangleRamificationTree
