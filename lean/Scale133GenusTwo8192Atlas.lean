import Scale133GenusTwoLocalGroup
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! A small atlas proving an annihilator on an entire elliptic reduction. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

inductive Blocks where
  | leaf (bits : ℕ)
  | fork (even odd : Blocks)

def Blocks.wordAux : ℕ → Blocks → ℕ → ℕ
  | _, .leaf v, _ => v
  | 0, .fork _ _, _ => 0
  | n+1, .fork l r, i => wordAux n (if i%2=0 then l else r) (i/2)

def Blocks.word (a : Blocks) (i : ℕ) := wordAux 16 a i

def Blocks.get (a : Blocks) (width i : ℕ) := slot (a.word (i/128)) width (i%128)

def mulBits {F : Type} [Field F] [DecidableEq F] (k : F) (R : Raw F) (n : ℕ) : Raw F :=
  if h : n=0 then none else
    let T := mulBits k R (n/2)
    let D := add k T T
    if n%2=0 then D else add k D R
termination_by n
decreasing_by omega

theorem raw_mul {F : Type} [Field F] [DecidableEq F] {k : F} (P : (curve k).Point) (n : ℕ) :
    raw (n • P)=mulBits k (raw P) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [mulBits]
    split
    next e => subst n; rfl
    next e =>
      have h := ih (n/2) (by omega)
      dsimp only
      split
      next a =>
        have f : n=n/2+n/2 := by omega
        conv_lhs => rw [f,add_nsmul,raw_add]
        rw [h]
      next a =>
        have f : n=(n/2+n/2)+1 := by omega
        conv_lhs => rw [f,add_nsmul,one_nsmul,add_nsmul,raw_add,raw_add]
        rw [h]

def readPoint {p : ℕ} (u : ℕ) : Raw (ZMod p) :=
  if u=0 then none else some (((u-1)/p:ℕ),((u-1)%p:ℕ))

def onCurve {p : ℕ} [Fact p.Prime] (k : ZMod p) : Raw (ZMod p) → Bool
  | none => true
  | some (x,y) => decide (y^2=rhs k x)

theorem realize {p : ℕ} [Fact p.Prime] {k : ZMod p} (good : (curve k).Δ≠0)
    {r : Raw (ZMod p)} (h : onCurve k r=true) : ∃ P : (curve k).Point, raw P=r := by
  rcases r with _|⟨x,y⟩
  · exact ⟨0,rfl⟩
  have eq := ((curve k).equation_iff x y).mpr (by
    have e : y^2=rhs k x := of_decide_eq_true h
    simpa [curve,rhs,sub_eq_add_neg,add_assoc] using e)
  exact ⟨.some x y (((curve k).equation_iff_nonsingular_of_Δ_ne_zero good).mp eq),rfl⟩

theorem eqn {p : ℕ} [Fact p.Prime] {k x y : ZMod p}
    (h : (curve k).Nonsingular x y) : y^2=rhs k x := by
  simpa [curve,rhs,sub_eq_add_neg,add_assoc] using ((curve k).equation_iff x y).mp h.1

structure Atlas (p : ℕ) where
  k : ZMod p
  modulus : ℕ
  oddPart : ℕ
  nonsquare : ZMod p
  width : ℕ
  smallCount : ℕ
  largeCount : ℕ
  small : Blocks
  large : Blocks
  coverage : Blocks

namespace Atlas

variable {p : ℕ} [Fact p.Prime] (D : Atlas p)

def exponent := D.oddPart*D.modulus

def tile (big : Bool) (i : ℕ) : Raw (ZMod p) :=
  readPoint ((if big then D.large else D.small).get (2*D.width+1) i)

def tileTest (big : Bool) (i : ℕ) : Bool :=
  let r := D.tile big i
  onCurve D.k r && decide (mulBits D.k r D.exponent=none)

def tileCover (i : ℕ) : Bool :=
  let u := D.coverage.get (D.width+2) i
  let v := u/2
  if u%2=0 then
    decide (rhs D.k (i:ZMod p)=D.nonsquare*(v:ZMod p)^2 ∧ (v:ZMod p)≠0)
  else
    let s := v%D.smallCount
    let b := v/D.smallCount
    decide (s<D.smallCount ∧ b<D.largeCount ∧
      (add D.k (D.tile false s) (D.tile true b)).map Prod.fst=some (i:ZMod p))

structure Valid : Prop where
  good : (curve D.k).Δ≠0
  ns : D.nonsquare≠0 ∧ D.nonsquare^(p/2)≠1
  small : every (D.tileTest false) D.smallCount=true
  large : every (D.tileTest true) D.largeCount=true
  coverage : every D.tileCover p=true

variable {D} (V : D.Valid)
include V

theorem tile_killed (b : Bool) (i : ℕ) (hi : i<(if b then D.largeCount else D.smallCount)) :
    ∃ P : (curve D.k).Point, raw P=D.tile b i ∧ D.exponent • P=0 := by
  have c : D.tileTest b i=true := by cases b <;> first | exact every_spec V.small hi | exact every_spec V.large hi
  obtain ⟨on,zero⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨P,e⟩ := realize V.good on
  refine ⟨P,e,raw_injective ?_⟩
  rw [raw_mul,e]; exact of_decide_eq_true zero

/-- All local points are killed, including both possible signs above each abscissa. -/
theorem annihilates (P : (curve D.k).Point) : D.exponent • P=0 := by
  cases P with
  | zero => exact nsmul_zero ..
  | some x y h =>
    let u := D.coverage.get (D.width+2) x.val
    let v := u/2
    have c := every_spec V.coverage x.val_lt
    change (if u%2=0 then decide (rhs D.k (x.val:ZMod p)=D.nonsquare*(v:ZMod p)^2 ∧ (v:ZMod p)≠0)
      else decide (v%D.smallCount<D.smallCount ∧ v/D.smallCount<D.largeCount ∧
        (add D.k (D.tile false (v%D.smallCount)) (D.tile true (v/D.smallCount))).map Prod.fst=some (x.val:ZMod p)))=true at c
    simp only [ZMod.natCast_zmod_val] at c
    split at c
    next =>
      obtain ⟨hx,hv⟩ := of_decide_eq_true c
      exfalso; apply V.ns.2
      apply (ZMod.euler_criterion p V.ns.1).mp
      refine ⟨y/(v:ZMod p),?_⟩
      field_simp [hv]
      linear_combination -(eqn h)-hx
    next =>
      obtain ⟨s,b,hx⟩ := of_decide_eq_true c
      obtain ⟨A,ha,za⟩ := tile_killed V false _ s
      obtain ⟨B,hb,zb⟩ := tile_killed V true _ b
      have q : (raw (A+B)).map Prod.fst=some x := by rw [raw_add,ha,hb]; exact hx
      have z : D.exponent • (A+B)=0 := by rw [nsmul_add,za,zb,zero_add]
      generalize A+B=Q at q z
      cases Q with
      | zero => contradiction
      | some r t g =>
        have rx : r=x := Option.some.inj q
        subst r
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eqn h).trans (eqn g).symm) with e|e
        · subst y; exact z
        · have inv : (.some x y h : (curve D.k).Point) = -(.some x t g : (curve D.k).Point) := by
            apply raw_injective
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp [raw,curve,WeierstrassCurve.Affine.negY,e]
          have z' : (nsmulAddMonoidHom (α:=(curve D.k).Point) D.exponent) (.some x t g)=0 := z
          rw [inv]
          change (nsmulAddMonoidHom D.exponent) (-_) = 0
          rw [map_neg,z',neg_zero]

end Atlas

#print axioms raw_mul
#print axioms Atlas.annihilates

end OMA.SemiMagicCubes.Scale133Local.High
