import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A finite addition-table certificate for the first scale-133 elliptic quotient.
The character is proved additive on Mathlib's group of nonsingular points. -/

namespace OMA.SemiMagicCubes.Scale133Local

abbrev Raw (F : Type) := Option (F × F)
abbrev Tag := ZMod 64 × ZMod 4

def curve {F : Type} [Field F] (k : F) : WeierstrassCurve.Affine F :=
  ⟨0,9,0,-6*k,k^2⟩

def rhs {F : Type} [Field F] (k x : F) := x^3+9*x^2-6*k*x+k^2

def raw {F : Type} [Field F] {k : F} : (curve k).Point → Raw F
  | .zero => none
  | .some x y _ => some (x,y)

theorem raw_injective {F : Type} [Field F] {k : F} : Function.Injective (@raw F _ k) := by
  rintro (_|⟨x,y,h⟩) (_|⟨z,t,g⟩) e <;> simp_all [raw]

def add {F : Type} [Field F] [DecidableEq F] (k : F) : Raw F → Raw F → Raw F
  | none, q => q
  | r, none => r
  | some (x,y), some (z,t) =>
    let W := curve k
    if x=z ∧ y=W.negY z t then none else
      let l := W.slope x z y t
      some (W.addX x z l,W.addY x z y l)

theorem raw_add {F : Type} [Field F] [DecidableEq F] {k : F} (P Q : (curve k).Point) :
    raw (P+Q)=add k (raw P) (raw Q) := by
  cases P with
  | zero => rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some z t g =>
      by_cases e : x=z ∧ y=(curve k).negY z t
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq e.1 e.2]
        simp only [raw,add,if_pos e]
      · rw [WeierstrassCurve.Affine.Point.add_some e]
        simp only [raw,add,if_neg e]

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : every f n=true) {i : ℕ} (hi : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih hs hi
    · exact hn

/-- Fixed-width little-endian entries. All integer literals are untrusted witnesses. -/
def slot (tab bits i : ℕ) := (tab >>> (bits*i)) % (2^bits)

structure Table (p : ℕ) where
  k : ZMod p
  period : ℕ
  size : ℕ
  wordBits : ℕ
  scale₁ : ℕ
  scale₂ : ℕ
  walkCode : ℕ
  indexCode : ℕ
  squareCode : ℕ
  gx : ZMod p
  gy : ZMod p
  tx : ZMod p
  ty : ZMod p

namespace Table

variable {p : ℕ} [Fact p.Prime] (D : Table p)

def atIndex (i : ℕ) : Raw (ZMod p) :=
  let v := slot D.walkCode (2*D.wordBits+1) i
  if v=0 then none else some (((v-1)/p:ℕ),((v-1)%p:ℕ))

def index : Raw (ZMod p) → ℕ
  | none => 0
  | some (x,y) => slot D.indexCode (D.wordBits+1) (2*x.val+(if 2*y.val>p then 1 else 0))

def tag (P : Raw (ZMod p)) : Tag :=
  let i := D.index P
  ((D.scale₁*(i%D.period):ℕ),(D.scale₂*(i/D.period):ℕ))

def generator (jump : Bool) : Raw (ZMod p) :=
  if jump then some (D.tx,D.ty) else some (D.gx,D.gy)

def step (i : ℕ) := decide ((i+1)%D.period=0)

def squareRoot (x : ZMod p) : ZMod p := slot D.squareCode D.wordBits x.val

def back (P : Raw (ZMod p)) := decide (D.index P<D.size ∧ D.atIndex (D.index P)=P)

def squareTest (n : ℕ) := decide ((D.squareRoot ((n:ZMod p)^2))^2=(n:ZMod p)^2)

def coverTest (n : ℕ) : Bool :=
  let x : ZMod p := n
  let f := rhs D.k x
  let r := D.squareRoot f
  if r^2=f then D.back (some (x,r)) && D.back (some (x,-r)) else true

def walkTest (i : ℕ) := decide (D.atIndex (i+1) = add D.k (D.atIndex i) (D.generator (D.step i)))

def shiftTest (i : ℕ) : Bool :=
  let P := D.atIndex i
  let pass := fun b => decide (D.tag (add D.k P (D.generator b)) = D.tag P+D.tag (D.generator b))
  pass false && pass true

structure Valid : Prop where
  start : D.atIndex 0=none
  nonempty : 0<D.size
  g : (curve D.k).Nonsingular D.gx D.gy
  t : (curve D.k).Nonsingular D.tx D.ty
  square : every D.squareTest p=true
  cover : every D.coverTest p=true
  walk : every D.walkTest (D.size-1)=true
  shift : every D.shiftTest D.size=true

variable {D} (V : D.Valid)
include V

theorem position (P : (curve D.k).Point) :
    D.index (raw P)<D.size ∧ D.atIndex (D.index (raw P))=raw P := by
  cases P with
  | zero => exact ⟨V.nonempty,V.start⟩
  | some x y h =>
    have eq : y^2=rhs D.k x := by
      simpa [curve,rhs,sub_eq_add_neg,add_assoc] using ((curve D.k).equation_iff x y).mp h.1
    have e := every_spec V.square y.val_lt
    change decide ((D.squareRoot ((y.val:ZMod p)^2))^2=(y.val:ZMod p)^2)=true at e
    simp only [ZMod.natCast_zmod_val,decide_eq_true_eq] at e
    rw [eq] at e
    have b := every_spec V.cover x.val_lt
    simp only [coverTest,ZMod.natCast_zmod_val,if_pos e,Bool.and_eq_true_iff,back,decide_eq_true_eq] at b
    have signs := (sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans e.symm))
    rcases signs with s|s
    · simpa only [raw,s] using b.1
    · simpa only [raw,s] using b.2

def genPoint (jump : Bool) : (curve D.k).Point :=
  if jump then .some _ _ V.t else .some _ _ V.g

theorem raw_gen (b : Bool) : raw (genPoint V b)=D.generator b := by cases b <;> rfl

theorem induction_points (S : (curve D.k).Point → Prop) (zero : S 0)
    (step : ∀ Q b, S Q → S (Q+genPoint V b)) (P : (curve D.k).Point) : S P := by
  have visit (i : ℕ) (hi : i<D.size) : ∃ Q : (curve D.k).Point, raw Q=D.atIndex i ∧ S Q := by
    induction i with
    | zero => exact ⟨0,V.start.symm,zero⟩
    | succ i ih =>
      obtain ⟨Q,hq,sq⟩ := ih (by omega)
      have e := of_decide_eq_true (every_spec V.walk (i:=i) (by omega))
      refine ⟨Q+genPoint V (D.step i),?_,step Q _ sq⟩
      rw [raw_add,raw_gen V,hq]; exact e.symm
  obtain ⟨b,e⟩ := position V P
  obtain ⟨Q,h,s⟩ := visit _ b
  exact raw_injective (h.trans e) ▸ s

theorem tag_shift (P : (curve D.k).Point) (b : Bool) :
    D.tag (raw (P+genPoint V b))=D.tag (raw P)+D.tag (raw (genPoint V b)) := by
  obtain ⟨hi,e⟩ := position V P
  have h := Bool.and_eq_true_iff.mp (every_spec V.shift hi)
  rw [raw_add,raw_gen V,←e]
  cases b
  · exact of_decide_eq_true h.1
  · exact of_decide_eq_true h.2

/-- The finite table gives a genuine homomorphism on the entire local elliptic curve. -/
def character : (curve D.k).Point →+ Tag where
  toFun P := D.tag (raw P)
  map_zero' := by simp [raw,tag,index]
  map_add' P Q := by
    apply induction_points V (fun Q => D.tag (raw (P+Q))=D.tag (raw P)+D.tag (raw Q)) _ _ Q
    · change D.tag (raw (P+0))=D.tag (raw P)+D.tag none
      rw [add_zero]; simp [tag,index]
    · intro R b ih
      rw [←add_assoc,tag_shift V,ih,tag_shift V,add_assoc]

end Table

#print axioms raw_add
#print axioms Table.character

end OMA.SemiMagicCubes.Scale133Local
