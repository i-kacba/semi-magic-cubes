import WholeSquareSelmerElliptic
import WholeSquareSelmerCross

/-! Transfer from the stated consequences of Mazur and the geometry of the
quartic to rational positive rank. Neither external input is a Lean axiom. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerRankTransfer
open WholeSquareSelmerElliptic

/-- Two consequences of Mazur's torsion classification, to be applied when
Mordell--Weil says all rational points form a finite group. -/
structure MazurBounds (A : Type*) [AddCommGroup A] : Prop where
  total : Finite A → Nat.card A≤16
  cyclic : Finite A → ∀ t : A, t≠0 → 2 • t=0 →
    (∀ x : A, 2 • x=0 → x=0 ∨ x=t) → (¬∃ x : A, 2 • x=t) → Nat.card A≤10

private def two {A : Type*} [Zero A] (p : A) (i : Fin 2) : A := if i=0 then 0 else p

private theorem two_distinct {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) {p : A} (nonzero : f p≠0) :
    Function.Injective fun i : Fin 2 => f (two p i) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [two,nonzero,Ne.symm nonzero]

/-- The neutral points and their translate by a point of nonzero character. -/
private theorem two_count {A C I : Type*} [AddCommGroup A] [AddCommGroup C]
    [Fintype A] [Fintype I] (f : A →+ C) {p : A} (nonzero : f p≠0)
    (b : I → A) (inj : Function.Injective b) (ker : ∀ i, f (b i)=0) :
    Fintype.card I*2≤Fintype.card A := by
  simpa only [Fintype.card_fin] using coset_count f b (two p) inj ker (two_distinct f nonzero)

def invEq (q r : ℝ) : Prop :=
  (SlopeQuarticReverse.center q)^2*r^4=(SlopeQuarticReverse.center r)^2*q^4

theorem inverted_keys {q r : ℝ} (q0 : 0<q) (qr : q<r) (r1 : r<1)
    (inv : invEq q r ∨ invEq (1-q) (1-r) ∨ invEq (1-1/q) (1-1/r)) : q+r=1 := by
  have r0 := q0.trans qr
  have q1 := qr.trans r1
  rcases inv with h|h|h
  · have e := chamber_invariant q0 r0 qr.ne h
    linarith only [e,(mul_lt_mul_of_pos_left r1 q0).trans_le (by simpa using q1.le)]
  · have e := chamber_invariant (sub_pos.mpr q1) (sub_pos.mpr r1)
      (by intro eq; apply qr.ne; linarith) h
    have u := mul_lt_mul_of_pos_left (show 1-r<1 by linarith) (sub_pos.mpr q1)
    linarith
  · have n : 1-1/q≠1-1/r := by
      intro eq
      have z : 1/q=1/r := by linarith
      field_simp [q0.ne',r0.ne'] at z
      exact qr.ne (by linarith)
    exact transform_pair q0.ne' r0.ne' (negative_chamber
      (sub_neg.mpr ((one_lt_div q0).mpr q1)) (sub_neg.mpr ((one_lt_div r0).mpr r1)) n h)

noncomputable def abscissas (x t : ℝ) : Fin 9 → ℝ := ![-(t/x),-1,-t,-x,0,x,t,1,t/x]

theorem even_count {A : Type*} [Fintype A] {x t : ℝ} (xp : 0<x) (xt : x<t) (t1 : t<1)
    (coord : A → Option ℝ) (pts : Option (Fin 9) → Fin 2 → A)
    (separate : ∀ i, Function.Injective (pts i))
    (above : ∀ i j, coord (pts i j)=i.map (abscissas x t)) : 20≤Fintype.card A := by
  have hi := (ordered_keys xp xt t1).2.2.2
  have mono : StrictMono (abscissas x t) := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> dsimp [abscissas] <;> linarith)
  have mi : Function.Injective (Option.map (abscissas x t)) := by
    intro i j h
    cases i <;> cases j <;> simp_all [mono.injective.eq_iff]
  let f (z : Option (Fin 9) × Fin 2) := pts z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change pts i j=pts k l at h
    have e := congrArg coord h
    rw [above,above] at e
    have ik := mi e
    subst k
    exact Prod.ext rfl (separate i h)
  simpa using Fintype.card_le_of_injective f inj

/-- Curves with full rational 2-torsion provide the real identity-component
translation. The inputs describe its action on the three boundary parameters
and the actual rational points over their union. -/
structure TranslationGeometry (A C X : Type*) [AddCommGroup A] [AddCommGroup C]
    [DecidableEq X] (chr : A →+ C) (sign : C →+ ZMod 2) (S : Finset X) (q r : ℝ) where
  tau : A
  positive : sign (chr tau)=0
  f : X → X
  invol : ∀ x, f (f x)=x
  fixed : (S.filter fun x => f x=x).card≤1
  lift : chr tau=0 → ∃ b : {x // x ∈ S ∪ S.image f} × Fin 2 → A,
    Function.Injective b ∧ ∀ i, chr (b i)=0
  inversion : (∃ x ∈ S, f x ∈ S ∧ f x≠x) →
    invEq q r ∨ invEq (1-q) (1-r) ∨ invEq (1-1/q) (1-1/r)

/-- From rank zero and full 2-torsion, the real translation must have neutral
character: otherwise its two neutral-sign cosets and the physical sign give
at least 24 distinct rational points. -/
theorem neutral_translation {A C : Type*} [AddCommGroup A] [AddCommGroup C] [Fintype A]
    (chr : A →+ C) (sign : C →+ ZMod 2) {p t : A}
    (phys : sign (chr p)≠0) (pos : sign (chr t)=0)
    (b : Fin 6 → A) (inj : Function.Injective b) (ker : ∀ i, chr (b i)=0)
    (cap : Fintype.card A≤16) : chr t=0 := by
  by_contra fail
  let c (i : Fin 6 × Fin 2) := b i.1+two t i.2
  have ci : Function.Injective c := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change b i+two t j=b i'+two t j' at h
    have e := congrArg chr h
    simp only [map_add,ker,zero_add] at e
    have h' := two_distinct chr fail e
    subst j'
    exact Prod.ext (inj (add_right_cancel h)) rfl
  have ck : ∀ i, (sign.comp chr) (c i)=0 := by
    rintro ⟨i,j⟩
    fin_cases j <;> simp [c,two,ker,pos]
  have low := two_count (sign.comp chr) (p:=p) phys c ci ck
  simp at low
  omega

/-- For a physical elliptic quartic the hypotheses below are supplied by
divisor evaluation, real ovals, pencil transformations and the even chart.
The proof gives the rank inequality without assuming a rank alternative. -/
theorem positive_rank {A C X : Type*} [AddCommGroup A] [AddCommGroup C]
    [DecidableEq X] (rank : ℕ) (mw : rank=0 → Finite A) (mazur : MazurBounds A)
    (q r l : ℝ) (q0 : 0<q) (qr : q<r) (r1 : r<1) (lo : r^3<l) (hi : l<q)
    (chr : A →+ C) (sign : C →+ ZMod 2) (exp : ∀ c : C, 2 • c=0)
    (t p : A) (order : 2 • t=0) (detected : chr t≠0) (phys : sign (chr p)≠0)
    (b : Fin 6 → A) (inj : Function.Injective b) (ker : ∀ i, chr (b i)=0)
    (S : Finset X) (three : S.card=3)
    (geometry : (∃ x : A, 2 • x=0 ∧ x≠0 ∧ x≠t) →
      Nonempty (TranslationGeometry A C X chr sign S q r))
    (even : q+r=1 → ∃ (coord : A → Option ℝ) (pts : Option (Fin 9) → Fin 2 → A),
      (∀ i, Function.Injective (pts i)) ∧ ∀ i j, coord (pts i j)=
        i.map (abscissas (1-2*l) (tval q))) : 0<rank := by
  by_contra! h
  have fin := mw (by omega)
  let _ : Fintype A := @Fintype.ofFinite _ fin
  have cap : Fintype.card A≤16 := by simpa only [Nat.card_eq_fintype_card] using mazur.total fin
  have pn : chr p≠0 := by intro z; exact phys (by rw [z,map_zero])
  have low := two_count chr pn b inj ker
  simp only [Fintype.card_fin] at low
  have full : ∃ x : A, 2 • x=0 ∧ x≠0 ∧ x≠t := by
    by_contra! no
    have unique (x : A) (hx : 2 • x=0) : x=0 ∨ x=t := or_iff_not_imp_left.mpr (no x hx)
    have nohalf : ¬∃ x : A, 2 • x=t := by
      rintro ⟨x,hx⟩
      exact detected (by rw [←hx,map_nsmul,exp])
    have tn : t≠0 := by intro z; exact detected (by rw [z,map_zero])
    have up := mazur.cyclic fin t tn order unique nohalf
    rw [Nat.card_eq_fintype_card] at up
    omega
  obtain ⟨g⟩ := geometry full
  have neutral := neutral_translation chr sign phys g.positive b inj ker cap
  obtain ⟨pts,pi,pk⟩ := g.lift neutral
  have un := two_count chr pn pts pi pk
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at un
  have swap := involution_boundary S g.f g.invol three (by omega) g.fixed
  have eq := inverted_keys q0 qr r1 (g.inversion swap)
  have rc : r=1-q := by linarith
  obtain ⟨xp,xt,t1⟩ := complementary_window q0 (by linarith) (rc ▸ lo) hi
  obtain ⟨coord,pts,separate,above⟩ := even eq
  have twenty := even_count xp xt t1 coord pts separate above
  omega

#print axioms inverted_keys
#print axioms even_count
#print axioms neutral_translation
#print axioms positive_rank
end OMA.SemiMagicCubes.WholeSquareSelmerRankTransfer
