import Scale133GenusTwo8192Split

/-! Saturation of the two-place local coefficient lattice at intermediate levels. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

namespace Atlas

/-- The atlas tiles generate even as a monoid, since the elliptic group
is annihilated by a positive integer. -/
theorem tile_span {p : ℕ} [Fact p.Prime] {D : Atlas p} (V : D.Valid) (pos : 0<D.exponent)
    (S : AddSubmonoid (curve D.k).Point)
    (tiles : ∀ b i, i<(if b then D.largeCount else D.smallCount) →
      ∀ P : (curve D.k).Point, raw P=D.tile b i → P∈S) (P : (curve D.k).Point) : P∈S := by
  cases P with
  | zero => exact S.zero_mem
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
      obtain ⟨A,ha,_⟩ := tile_killed V false _ s
      obtain ⟨B,hb,_⟩ := tile_killed V true _ b
      have mem := S.add_mem (tiles false _ s A ha) (tiles true _ b B hb)
      have q : (raw (A+B)).map Prod.fst=some x := by rw [raw_add,ha,hb]; exact hx
      generalize A+B=Q at q mem
      cases Q with
      | zero => contradiction
      | some r t g =>
        have rx : r=x := Option.some.inj q
        subst r
        let T : (curve D.k).Point := .some x t g
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eqn h).trans (eqn g).symm) with eq|eq
        · subst y; exact mem
        · have inv : (.some x y h : (curve D.k).Point) = -T := by
            apply raw_injective
            rw [show -T= -(.some x t g : (curve D.k).Point) from rfl,WeierstrassCurve.Affine.Point.neg_some]
            simp [raw,curve,WeierstrassCurve.Affine.negY,eq]
          have z : (D.exponent-1) • T+T=0 := by
            rw [←succ_nsmul,show D.exponent-1+1=D.exponent by omega,annihilates V]
          rw [inv,←eq_neg_of_add_eq_zero_left z]
          exact S.nsmul_mem mem _

end Atlas

private def spanNat {X : Type*} [AddCommGroup X] (A B : X) : AddSubmonoid X where
  carrier := {t | ∃ i j : ℕ, t=i • A+j • B}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨s,t,rfl⟩
    exact ⟨i+s,j+t,by simp only [add_nsmul]; abel⟩

private def axis {X : Type*} [AddCommGroup X] (right : Bool) : X →+ X×X :=
  if right then (0 : X →+ X).prod (AddMonoidHom.id X) else (AddMonoidHom.id X).prod 0

namespace Place

variable {p : ℕ} [Fact p.Prime] (D : Place p)

/-- Each tile has two witnesses, one for each coordinate axis. -/
def digits (table : Blocks) (big right : Bool) (i : ℕ) :=
  let n := if big then i+D.smallCount else i
  table.get 8 (2*n+if right then 1 else 0)

def axisCheck (table : Blocks) (big right : Bool) (i : ℕ) : Bool :=
  let digit := D.digits table big right i
  let q := D.modulus/D.lower
  let x := D.lower*(digit%q)
  let y := D.lower*(digit/q)
  let target := mulBits D.k (D.tile big i) (D.lower*D.oddPart)
  decide ((D.coeffPoint D.a₁ D.b₁ x y,D.coeffPoint D.a₂ D.b₂ x y)=
    (if right then (none,target) else (target,none)))

structure Saturated (table : Blocks) : Prop where
  exponent_pos : 0<D.exponent
  recover : ∃ u v : ℕ, D.modulus*u=1+D.oddPart*v
  axes : ∀ big right, every (D.axisCheck table big right) (if big then D.largeCount else D.smallCount)=true

variable {D} (V : D.Valid) {table : Blocks} (sat : D.Saturated table)

include V sat

theorem corrections {A B : (curve D.k).Point × (curve D.k).Point}
    (a₁ : raw A.1=D.a₁) (a₂ : raw A.2=D.a₂) (b₁ : raw B.1=D.b₁) (b₂ : raw B.2=D.b₂)
    (Q : (curve D.k).Point × (curve D.k).Point) :
    ∃ i j : ℕ, (D.lower*D.oddPart) • Q=i • (D.lower • A)+j • (D.lower • B) := by
  let S := spanNat (D.lower • A) (D.lower • B)
  have part (right : Bool) (T : (curve D.k).Point) : axis right ((D.lower*D.oddPart) • T) ∈ S := by
    let f := (axis (X:=(curve D.k).Point) right).comp (nsmulAddMonoidHom (D.lower*D.oddPart))
    change T∈S.comap f
    apply Atlas.tile_span V.atlas sat.exponent_pos
    intro big i hi P hp
    have chk := of_decide_eq_true (every_spec (sat.axes big right) hi)
    let digit := D.digits table big right i
    let u := digit%(D.modulus/D.lower)
    let v := digit/(D.modulus/D.lower)
    change (D.coeffPoint _ _ (D.lower*u) (D.lower*v),D.coeffPoint _ _ (D.lower*u) (D.lower*v))=_ at chk
    have coord (X Y : (curve D.k).Point) : raw (u • (D.lower • X)+v • (D.lower • Y))=
        D.coeffPoint (raw X) (raw Y) (D.lower*u) (D.lower*v) := by
      rw [smul_smul,smul_smul,Nat.mul_comm u,Nat.mul_comm v,raw_add,raw_mul,raw_mul]; rfl
    refine ⟨u,v,?_⟩
    cases right
    · change (((D.lower*D.oddPart) • P,0) : (curve D.k).Point × _) = _
      apply Prod.ext
      · apply raw_injective
        simp only [Prod.fst_add,Prod.smul_fst,coord,a₁,b₁,raw_mul,hp]
        exact congrArg Prod.fst chk.symm
      · apply raw_injective
        simp only [Prod.snd_add,Prod.smul_snd,coord,a₂,b₂]
        exact congrArg Prod.snd chk.symm
    · change ((0,(D.lower*D.oddPart) • P) : (curve D.k).Point × _) = _
      apply Prod.ext
      · apply raw_injective
        simp only [Prod.fst_add,Prod.smul_fst,coord,a₁,b₁]
        exact congrArg Prod.fst chk.symm
      · apply raw_injective
        simp only [Prod.snd_add,Prod.smul_snd,coord,a₂,b₂,raw_mul,hp]
        exact congrArg Prod.snd chk.symm
  have add := S.add_mem (part false Q.1) (part true Q.2)
  simpa [axis,S,spanNat,←Prod.smul_fst,←Prod.smul_snd] using add

end Place

#print axioms Atlas.tile_span
#print axioms Place.corrections

end OMA.SemiMagicCubes.Scale133Local.High
