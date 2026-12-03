import WitnessAdjacentMordellJoin

/-! Compatibility of the two middle projections with good reduction. -/

namespace OMA.WitnessAdjacentMordellJoin

open WeierstrassCurve
open OMA.WitnessDriftMordellSearch
  (Word Pt radius table localMultiple signed signed_table)
open OMA.WitnessMovingEdgeTwists (decode decode_gap)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords coords_add)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int redP_some_inf equation_c eqn_c intg_y
   intg_iff intg_add intg_sub intg_mul intg_ofNat intg_pow intg_div
   cast_sub cast_mul cast_pow)

def coefficient (k : Fin 4) (s : Bool) : ℤ := -432*(gap k s)^2
abbrev model (k : Fin 4) (s : Bool) : WeierstrassCurve ℚ := curve (coefficient k s:ℚ)

theorem model_smooth (k : Fin 4) (s : Bool) : (model k s).Δ ≠ 0 := by
  have hh : (gap k s:ℚ) ≠ 0 := by exact_mod_cast (gap_verified k s false).1.ne'
  have dd : (coefficient k s:ℚ) ≠ 0 := by
    push_cast [coefficient]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hh)
  have E : (model k s).Δ = (-(2:ℚ)^4*3^3)*(coefficient k s:ℚ)^2 := by
    simp only [model,curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [E]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ dd)

theorem marked_equation (k : Fin 4) (s second : Bool) :
    (mark k s second).2^2=(mark k s second).1^3+(coefficient k s:ℚ) := by
  fin_cases k <;> cases s <;> cases second <;> decide +kernel

noncomputable def generator (k : Fin 4) (s second : Bool) : (model k s).toAffine.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (model_smooth k s)).mp
    (equation_c (marked_equation k s second)))

noncomputable def groupWord (k : Fin 4) (s : Bool) (w : Word) : (model k s).toAffine.Point :=
  signed w.1 (generator k s false)+signed w.2 (generator k s true)

theorem units {k : Fin 4} {p : ℕ} [Fact p.Prime] (hp : p∈places k) (s : Bool) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 ∧ (gap k s:ZMod p) ≠ 0 := by
  have h := valid k p hp
  have hz (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
    intro e
    exact (not_le_of_gt hl) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp e))
  refine ⟨hz 2 (by decide) (by have := h.2.1; omega),hz 3 (by decide) h.2.1,?_⟩
  intro e
  exact (h.2.2 s).1 (by simpa using
    (ZMod.intCast_eq_intCast_iff' (gap k s) 0 p).mp (by simpa using e))

theorem good_model (k : Fin 4) (s : Bool) {p : ℕ} [Fact p.Prime] (hp : p∈places k) :
    Good p (coefficient k s:ℚ) (coefficient k s:ZMod p) := by
  obtain ⟨h2,h3,hD⟩ := units hp s
  refine ⟨by simp [Intg], by simp, h2,h3,?_⟩
  have E : (coefficient k s:ZMod p) = -((2:ZMod p)^4*3^3)*(gap k s:ZMod p)^2 := by
    push_cast [coefficient]
    ring
  rw [E]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))
    (pow_ne_zero _ hD)

theorem generator_reduces (k : Fin 4) {p : ℕ} [Fact p.Prime] (hp : p∈places k)
    (s second : Bool) :
    coords (redHom (good_model k s hp) (generator k s second))=redMark k p s second := by
  have hi : Intg p (mark k s second).1 := by
    unfold Intg
    intro e
    exact ((valid k p hp).2.2 s).2 second
      (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP (good_model k s hp)
    (generator k s second))=_
  unfold generator
  rw [redP_some_int _ _ hi]
  simp [coords,redMark,modRat,Rat.cast_def,div_eq_mul_inv]

theorem word_reduces (k : Fin 4) (s : Bool) (w : Word) (hw : radius w ≤ 12)
    {p : ℕ} [Fact p.Prime] (hp : p∈places k) :
    coords (redHom (good_model k s hp) (groupWord k s w))=redWord k p s w := by
  have h2 : p ≠ 2 := by have := (valid k p hp).2.1; omega
  have ha : w.1.natAbs ≤ 32 := by unfold radius at hw; omega
  have hb : w.2.natAbs ≤ 32 := by unfold radius at hw; omega
  let f := redHom (good_model k s hp)
  have m (n : ℤ) (P : (model k s).toAffine.Point) : f (signed n P)=signed n (f P) := by
    unfold signed
    split <;> simp
  change coords (f _) = _
  rw [groupWord,map_add,m,m,coords_add h2,
    signed_table h2 _ _ (generator_reduces k hp s false) _ ha,
    signed_table h2 _ _ (generator_reduces k hp s true) _ hb]
  rfl

def midpoint (k : Fin 4) (s : Bool) (x y : ℚ) : ℚ := ((signedGap k s:ℚ)-y)/(6*x)

theorem midpoint_decode (k : Fin 4) (s : Bool) (x y : ℚ) :
    (if s then (decode (gap k s) (x,y)).1 else (decode (gap k s) (x,y)).2)=midpoint k s x y := by
  cases s
  · simp [decode,midpoint,signedGap]
  · simp [decode,midpoint,signedGap]
    ring

theorem cube_intg {p : ℕ} [Fact p.Prime] {a : ℚ} (h : Intg p (a^3)) : Intg p a := by
  unfold Intg at h ⊢
  rw [Rat.den_pow,Nat.cast_pow] at h
  exact fun e => h (by rw [e]; norm_num)

theorem midpoint_intg_x {k : Fin 4} {p : ℕ} [Fact p.Prime] (hp : p∈places k)
    (s : Bool) {x y : ℚ} (hx : x ≠ 0) (hy : y^2=x^3+(coefficient k s:ℚ))
    (hm : Intg p (midpoint k s x y)) : Intg p x ∧ (x:ZMod p) ≠ 0 := by
  obtain ⟨h2,h3,hD⟩ := units hp s
  let d : ℚ := gap k s
  have di : Intg p d := by simp [d,Intg]
  have dq : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (gap_verified k s false).1.ne'
  let a := (decode d (x,y)).1
  let b := (decode d (x,y)).2
  have hd : b^3-a^3=d := decode_gap d x y hx (by simpa [coefficient,d,sub_eq_add_neg] using hy)
  have hu : Intg p (if s then a else b) := by
    rw [show (if s then a else b)=midpoint k s x y from midpoint_decode k s x y]
    exact hm
  have ha : Intg p a := by
    by_cases h : s=true
    · simpa [h] using hu
    · have h' : s=false := by cases s <;> simp_all
      have hb : Intg p b := by simpa [h'] using hu
      apply cube_intg
      have E : a^3=b^3-d := by linear_combination -hd
      rw [E]
      exact intg_sub (intg_pow hb 3) di
  have hb : Intg p b := by
    apply cube_intg
    have E : b^3=a^3+d := by linear_combination hd
    rw [E]
    exact intg_add (intg_pow ha 3) di
  have nonzero : ((b-a:ℚ):ZMod p) ≠ 0 := by
    intro e
    rw [cast_sub hb ha] at e
    have hh := congrArg (fun q : ℚ => (q : ZMod p)) hd
    rw [cast_sub (intg_pow hb 3) (intg_pow ha 3),cast_pow hb,cast_pow ha,sub_eq_zero.mp e,
      sub_self] at hh
    exact hD (by simpa [d] using hh.symm)
  have E : b-a=12*d/x := by
    unfold a b decode
    field_simp [hx]
    ring
  have F : x=12*d/(b-a) := by
    rw [E]
    field_simp [hx,dq]
  have mulI : Intg p (12*d) := intg_mul (intg_ofNat 12) di
  obtain ⟨intg,cast⟩ := intg_div mulI (intg_sub hb ha) nonzero
  rw [← F] at intg cast
  refine ⟨intg,?_⟩
  rw [cast,cast_mul (intg_ofNat 12) di]
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p)=(2:ZMod p)^2*3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  exact div_ne_zero (mul_ne_zero (by simpa using h12) (by simpa [d] using hD)) nonzero

theorem ratKey_intg {p : ℕ} [Fact p.Prime] {q : ℚ} (h : Intg p q) :
    ratKey p q=(q:ZMod p).val := by
  have hn : q.den%p ≠ 0 := fun h0 => (intg_iff.mp h) (Nat.dvd_of_mod_eq_zero h0)
  simp [ratKey,hn,modRat,Rat.cast_def,div_eq_mul_inv]

theorem ratKey_nonintg {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ Intg p q) :
    ratKey p q=p := by
  classical
  have hd : p ∣ q.den := by
    by_contra hn
    exact h (intg_iff.mpr hn)
  simp [ratKey,Nat.mod_eq_zero_of_dvd hd]

theorem projection_reduces {k : Fin 4} {p : ℕ} [Fact p.Prime] (hp : p∈places k)
    (s : Bool) {x y : ℚ} (hs : (model k s).toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    projectKey k p s (coords (redHom (good_model k s hp) (.some x y hs))) =
      ratKey p (midpoint k s x y) := by
  let g := good_model k s hp
  have ec := eqn_c hs.1
  change projectKey k p s (coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g
      (.some x y hs)))=_
  by_cases hi : Intg p x
  · rw [redP_some_int g hs hi]
    by_cases h0 : (x:ZMod p)=0
    · have hn : ¬ Intg p (midpoint k s x y) :=
        fun e => (midpoint_intg_x hp s hx ec e).2 h0
      rw [ratKey_nonintg hn]
      simp [coords,projectKey,h0]
    · have nv : (x:ZMod p).val ≠ 0 := by
        intro e
        apply h0
        apply ZMod.val_injective p
        simpa using e
      have hy := intg_y g hi ec
      have hg : Intg p (signedGap k s:ℚ) := by simp [Intg]
      have h6 : Intg p (6:ℚ) := intg_ofNat 6
      obtain ⟨h2,h3,_⟩ := units hp s
      have h64 : (6 : ZMod p) ≠ 0 := by
        rw [show (6:ZMod p)=2*3 by ring]
        exact mul_ne_zero h2 h3
      have dn : ((6*x:ℚ):ZMod p) ≠ 0 := by
        rw [cast_mul h6 hi]
        exact mul_ne_zero (by simpa using h64) h0
      have hdiv := intg_div (intg_sub hg hy) (intg_mul h6 hi) dn
      rw [midpoint,ratKey_intg hdiv.1,hdiv.2,cast_sub hg hy,cast_mul h6 hi]
      simp [coords,projectKey,nv,div_eq_mul_inv]
  · have hn : ¬ Intg p (midpoint k s x y) :=
      fun e => hi (midpoint_intg_x hp s hx ec e).1
    rw [redP_some_inf g hs hi,ratKey_nonintg hn]
    rfl

theorem key_of_word {k : Fin 4} {s : Bool} {w : Word} (hw : radius w ≤ 12)
    {x y : ℚ} {nonsing : (model k s).toAffine.Nonsingular x y}
    (hr : groupWord k s w=.some x y nonsing) (hx : x ≠ 0)
    {p : ℕ} (hp : p∈places k) :
    localKey k p s w=ratKey p (midpoint k s x y) := by
  let : Fact p.Prime := ⟨(valid k p hp).1⟩
  have e := word_reduces k s w hw hp
  rw [hr] at e
  unfold localKey
  rw [← e]
  exact projection_reduces hp s nonsing hx

def readPoint (k : Fin 4) (s : Bool) : (model k s).toAffine.Point → Option Pt
  | .zero => none
  | .some x y _ => some (x,y)

theorem marked_right_end (k : Fin 4) (second : Bool) :
    midpoint k false (mark k false second).1 (mark k false second).2=(root k second 1:ℚ) := by
  set_option maxRecDepth 32768 in
  fin_cases k <;> cases second <;> decide +kernel

theorem no_new_middle (k : Fin 4) (w v : Word)
    (hw : radius w ≤ 12) (hv : radius v ≤ 12) {x y X Y : ℚ}
    {hl : (model k false).toAffine.Nonsingular x y}
    {hr : (model k true).toAffine.Nonsingular X Y}
    (ew : groupWord k false w=.some x y hl) (ev : groupWord k true v=.some X Y hr)
    (hx : x ≠ 0) (hX : X ≠ 0)
    (hm : midpoint k false x y=midpoint k true X Y) :
    midpoint k false x y=(root k false 1:ℚ) ∨ midpoint k false x y=(root k true 1:ℚ) := by
  have agree : signature k false w=signature k true v := by
    unfold signature
    apply List.map_congr_left
    intro p hp
    rw [key_of_word hw ew hx hp,key_of_word hv ev hX hp,hm]
  have hit := (join_exact k w v).mpr ⟨hw,hv,agree⟩
  rw [joined_known] at hit
  have e := congrArg (readPoint k false) ew
  simp only [oldWords,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h|h|h
  · have hw0 : w=(0,0) := congrArg Prod.fst h
    rw [hw0] at e
    simp [groupWord,signed,readPoint] at e
  · have hw1 : w=(0,1) := congrArg Prod.fst h
    rw [hw1] at e
    have hh : mark k false true=(x,y) := by
      simpa [groupWord,signed,readPoint,generator] using e
    exact Or.inr ((congrArg (fun r : Pt => midpoint k false r.1 r.2) hh.symm).trans
      (marked_right_end k true))
  · have hw1 : w=(1,0) := congrArg Prod.fst h
    rw [hw1] at e
    have hh : mark k false false=(x,y) := by
      simpa [groupWord,signed,readPoint,generator] using e
    exact Or.inl ((congrArg (fun r : Pt => midpoint k false r.1 r.2) hh.symm).trans
      (marked_right_end k false))

end OMA.WitnessAdjacentMordellJoin

#print axioms OMA.WitnessAdjacentMordellJoin.word_reduces
#print axioms OMA.WitnessAdjacentMordellJoin.projection_reduces
#print axioms OMA.WitnessAdjacentMordellJoin.no_new_middle
