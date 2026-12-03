import WitnessDiagonalGapMWSecond

/-! Exact two-coefficient intersection of finite reduction tables. -/

namespace OMA.WitnessDiagonalGapMWLattice

open OMA.WitnessDiagonalGapMWSieve (Place RP liftClasses lift_exact)
open OMA.WitnessMovingWeight (cubeResidue)

abbrev Pair := ℕ × ℕ
abbrev Classes := List Pair

structure Row where
  left : Place
  right : Place
  d : ℕ
  e : ℕ

def Row.localPass (r : Row) (tr : Bool) (x y : ℕ) : Bool :=
  let R := r.left.advance (r.left.orbit x) (r.right.orbit y)
  r.left.good (r.left.translate tr R)

def Row.accepts (r : Row) (tr : Bool) (x y : ℕ) : Bool :=
  r.localPass tr (x%r.left.order) (y%r.right.order)

theorem local_period (r : Row) (h₁ : r.left.orbit r.left.order=none)
    (h₂ : r.right.orbit r.right.order=none) (tr : Bool) (x y : ℕ) :
    r.localPass tr x y=r.accepts tr x y := by
  unfold Row.accepts Row.localPass
  rw [OMA.WitnessDiagonalGapMWSieve.orbit_mod r.left h₁ x,
    OMA.WitnessDiagonalGapMWSieve.orbit_mod r.right h₂ y]

def orbitTable (l : Place) : List RP :=
  (List.replicate l.order ()).scanl (fun R _ => l.advance R (some l.mark)) none

theorem fold_orbit (l : Place) (i : ℕ) :
    (List.replicate i ()).foldl (fun R _ => l.advance R (some l.mark)) none=l.orbit i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (List.replicate (i+1) ()).foldl (fun R _ => l.advance R (some l.mark)) none=
      l.orbit (i+1)
    rw [List.replicate_add,List.foldl_append,ih]
    rfl

theorem orbit_lookup (l : Place) (i : ℕ) (hi : i≤l.order) :
    ((orbitTable l)[i]?).getD none=l.orbit i := by
  simp [orbitTable,hi,fold_orbit]

def bits : List ℕ → ℕ
  | [] => 0
  | q::qs => (1 <<< q) ||| bits qs

theorem single_bit (i j : ℕ) : (1 <<< i : ℕ).testBit j = (j == i) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem testBit_bits (L : List ℕ) (i : ℕ) : (bits L).testBit i = L.contains i := by
  induction L with
  | nil => simp [bits]
  | cons j L ih =>
    simp only [bits,Nat.testBit_or,single_bit,ih,List.contains_eq_any_beq,List.any_cons]

def cubeMask (p : ℕ) : ℕ :=
  bits ((List.range p).map (fun i => i^3%p))

theorem cubeMask_eq (p : ℕ) (hp : p≠0) (z : ℤ) :
    (cubeMask p).testBit (z%(p:ℤ)).toNat=cubeResidue p z := by
  have hp' : (p:ℤ)≠0 := by exact_mod_cast hp
  apply Bool.eq_iff_iff.mpr
  simp only [cubeMask,testBit_bits,List.contains_iff_mem,List.mem_map,List.mem_range,
    cubeResidue,List.any_eq_true,beq_iff_eq]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h
    have h' := congrArg (fun n : ℕ => (n:ℤ)) h
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ hp')] using h'
  · intro h
    have h' := congrArg Int.toNat h
    simpa only [← Nat.cast_pow,← Int.natCast_emod,Int.toNat_natCast] using h'

def cachedPass (r : Row) (tr : Bool) : Pair → Bool :=
  let A := orbitTable r.left
  let B := orbitTable r.right
  let mask := cubeMask r.left.p
  fun w =>
    if r.left.p=0 ∨ r.left.order=0 ∨ r.right.order=0 then r.accepts tr w.1 w.2 else
    let R := r.left.advance (A[w.1%r.left.order]?.getD none)
      (B[w.2%r.right.order]?.getD none)
    let z := match r.left.translate tr R with
      | none => OMA.WitnessDiagonalGapMWSieve.ninthPoly r.left.h 1 0 0
      | some (u,v) => OMA.WitnessDiagonalGapMWSieve.ninthPoly r.left.h u v 1
    mask.testBit (z%(r.left.p:ℤ)).toNat

theorem cached_eq (r : Row) (tr : Bool) (w : Pair) : cachedPass r tr w=r.accepts tr w.1 w.2 := by
  unfold cachedPass
  split
  · rfl
  · rename_i h
    push Not at h
    simp only [orbit_lookup _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h.2.1)).le,
      orbit_lookup _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h.2.2)).le,Row.accepts,Row.localPass]
    split <;> simp [Place.good, *, cubeMask_eq _ h.1]

def liftPairs (M N d e : ℕ) (A : Classes) : Classes :=
  A.flatMap fun a => (liftClasses M d [a.1]).flatMap fun x =>
    (liftClasses N e [a.2]).map fun y => (x,y)

theorem mem_liftPairs {M N d e x y : ℕ} {A : Classes} :
    (x,y) ∈ liftPairs M N d e A ↔
      ∃ a ∈ A, x ∈ liftClasses M d [a.1] ∧ y ∈ liftClasses N e [a.2] := by
  unfold liftPairs
  constructor
  · intro hm
    obtain ⟨a,ha,hxy⟩ := List.mem_flatMap.mp hm
    obtain ⟨u,hu,hy⟩ := List.mem_flatMap.mp hxy
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hy
    cases he
    exact ⟨a,ha,hu,hv⟩
  · rintro ⟨a,ha,hx,hy⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩

def Reduced (M N : ℕ) (A : Classes) : Prop :=
  ∀ a ∈ A, a.1<M ∧ a.2<N

theorem lift_exact₂ {M N d e x y : ℕ} {A : Classes} (hM : 0<M) (hN : 0<N)
    (hd : 0<d) (he : 0<e) (ha : Reduced M N A) :
    (x%(M*d),y%(N*e)) ∈ liftPairs M N d e A ↔ (x%M,y%N) ∈ A := by
  rw [mem_liftPairs]
  constructor
  · rintro ⟨a,hm,hx,hy⟩
    have hu := (lift_exact hM hd [a.1] (by simpa using (ha a hm).1)).mp hx
    have hv := (lift_exact hN he [a.2] (by simpa using (ha a hm).2)).mp hy
    simpa [show x%M=a.1 by simpa using hu,show y%N=a.2 by simpa using hv] using hm
  · intro hm
    refine ⟨(x%M,y%N),hm,(lift_exact hM hd _ ?_).mpr (by simp),
      (lift_exact hN he _ ?_).mpr (by simp)⟩
    · simpa using Nat.mod_lt x hM
    · simpa using Nat.mod_lt y hN

theorem lifted_lt {M d x a : ℕ} (h : a<M) (hx : x ∈ liftClasses M d [a]) :
    x<M*d := by
  obtain ⟨j,hj,rfl⟩ : ∃ j<d, a+M*j=x := by simpa [liftClasses] using hx
  have eb := Nat.mul_le_mul_left M (show j+1≤d by omega)
  rw [Nat.mul_succ] at eb
  omega

def keep (M N : ℕ) (A : Classes) (tr : Bool) (r : Row) : Classes :=
  (liftPairs M N r.d r.e A).filter (cachedPass r tr)

theorem keep_reduced {M N : ℕ} {A : Classes} (ha : Reduced M N A) (tr : Bool) (r : Row) :
    Reduced (M*r.d) (N*r.e) (keep M N A tr r) := by
  rintro ⟨x,y⟩ hn
  obtain ⟨a,hax,hx,hy⟩ := mem_liftPairs.mp (List.mem_filter.mp hn).1
  exact ⟨lifted_lt (ha a hax).1 hx,lifted_lt (ha a hax).2 hy⟩

theorem keep_exact {M N x y : ℕ} {A : Classes} (hM : 0<M) (hN : 0<N)
    (ha : Reduced M N A) (tr : Bool) (r : Row)
    (hd : 0<r.d) (he : 0<r.e) (h₁ : r.left.order ∣ M*r.d) (h₂ : r.right.order ∣ N*r.e) :
    (x%(M*r.d),y%(N*r.e)) ∈ keep M N A tr r ↔
      (x%M,y%N) ∈ A ∧ r.accepts tr x y=true := by
  simp [keep,lift_exact₂ hM hN hd he ha,cached_eq,Row.accepts,Nat.mod_mod_of_dvd _ h₁,
    Nat.mod_mod_of_dvd _ h₂]

structure State where
  m : ℕ
  n : ℕ
  classes : Classes

def run (s : State) (tr : Bool) : List Row → State
  | [] => s
  | r::rs => run ⟨s.m*r.d,s.n*r.e,keep s.m s.n s.classes tr r⟩ tr rs

def Valid (M N : ℕ) : List Row → Prop
  | [] => True
  | r::rs => 0<r.d ∧ 0<r.e ∧ r.left.order ∣ M*r.d ∧
      r.right.order ∣ N*r.e ∧ Valid (M*r.d) (N*r.e) rs

instance (M N : ℕ) (rs : List Row) : Decidable (Valid M N rs) := by
  induction rs generalizing M N with
  | nil => exact isTrue trivial
  | cons r rs ih => unfold Valid; letI := ih (M*r.d) (N*r.e); infer_instance

theorem run_exact (s : State) (tr : Bool) (rs : List Row)
    (hM : 0<s.m) (hN : 0<s.n) (ha : Reduced s.m s.n s.classes) (hv : Valid s.m s.n rs)
    (x y : ℕ) :
    (x%(run s tr rs).m,y%(run s tr rs).n) ∈ (run s tr rs).classes ↔
      (x%s.m,y%s.n) ∈ s.classes ∧ ∀ r ∈ rs, r.accepts tr x y=true := by
  induction rs generalizing s with
  | nil => simp [run]
  | cons r rs ih =>
    obtain ⟨hd,he,h₁,h₂,ht⟩ := hv
    let ns : State := ⟨s.m*r.d,s.n*r.e,keep s.m s.n s.classes tr r⟩
    change ((x%(run ns tr rs).m,y%(run ns tr rs).n) ∈ (run ns tr rs).classes) ↔ _
    rw [ih ns (Nat.mul_pos hM hd) (Nat.mul_pos hN he) (keep_reduced ha tr r) ht,
      keep_exact hM hN ha tr r hd he h₁ h₂]
    simp [and_assoc]

def scan (tr : Bool) (rs : List Row) : State :=
  run ⟨1,1,[(0,0)]⟩ tr rs

theorem scan_exact (tr : Bool) (rs : List Row) (hv : Valid 1 1 rs) (x y : ℕ) :
    (x%(scan tr rs).m,y%(scan tr rs).n) ∈ (scan tr rs).classes ↔
      ∀ r ∈ rs, r.accepts tr x y=true := by
  simpa [scan,Nat.mod_one] using run_exact ⟨1,1,[(0,0)]⟩ tr rs
    (by decide) (by decide) (by simp [Reduced]) hv x y

def rem (x : ℤ) (m : ℕ) : ℕ := (x%(m:ℤ)).toNat

theorem rem_mod (x : ℤ) {m n : ℕ} (hn : 0<n) (hm : m∣n) : rem x n % m=rem x m := by
  have hn' : (n:ℤ)≠0 := by exact_mod_cast hn.ne'
  have hm' : (m:ℤ) ∣ (n:ℤ) := by exact_mod_cast hm
  have he : ((rem x n % m : ℕ):ℤ)=x%(m:ℤ) := by
    rw [Int.natCast_emod,show (rem x n:ℤ)=x%(n:ℤ) from
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn'),Int.emod_emod_of_dvd _ hm']
  simpa only [Int.toNat_natCast,rem] using congrArg Int.toNat he

theorem scan_signed (tr : Bool) (rs : List Row) (hv : Valid 1 1 rs)
    (h₁ : 0<(scan tr rs).m) (h₂ : 0<(scan tr rs).n)
    (hdiv : ∀ r ∈ rs, r.left.order∣(scan tr rs).m ∧ r.right.order∣(scan tr rs).n)
    (x y : ℤ) :
    let f := scan tr rs
    (rem x f.m,rem y f.n) ∈ f.classes ↔
      ∀ r ∈ rs, r.localPass tr (rem x r.left.order) (rem y r.right.order)=true := by
  dsimp only
  have ee := scan_exact tr rs hv (rem x (scan tr rs).m) (rem y (scan tr rs).n)
  have nx := Int.emod_lt_of_pos x (show (0:ℤ)<((scan tr rs).m:ℤ) by exact_mod_cast h₁)
  have ny := Int.emod_lt_of_pos y (show (0:ℤ)<((scan tr rs).n:ℤ) by exact_mod_cast h₂)
  have xx : rem x (scan tr rs).m < (scan tr rs).m := by unfold rem; omega
  have yy : rem y (scan tr rs).n < (scan tr rs).n := by unfold rem; omega
  rw [Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy] at ee
  rw [ee]
  apply forall_congr' (fun r => forall_congr' fun hr => ?_)
  rw [Row.accepts,rem_mod x h₁ (hdiv r hr).1,rem_mod y h₂ (hdiv r hr).2]

end OMA.WitnessDiagonalGapMWLattice

#print axioms OMA.WitnessDiagonalGapMWLattice.local_period
#print axioms OMA.WitnessDiagonalGapMWLattice.cached_eq
#print axioms OMA.WitnessDiagonalGapMWLattice.scan_exact
#print axioms OMA.WitnessDiagonalGapMWLattice.scan_signed

