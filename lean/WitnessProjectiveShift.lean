import WitnessMovedArmControl

/-! Projective two-gap secants and the simultaneous physical root lift. -/

namespace OMA.WitnessProjectiveShift

open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessDoubleArm (numeratorPass numeratorPass_of_cube)

abbrev Triple := ℚ × ℚ × ℚ

def value (D E : ℚ) (p : Triple) : ℚ :=
  (E-D)*p.1^3-E*p.2.1^3+D*p.2.2^3

def mix (s t : ℚ) (p q : Triple) : Triple :=
  (s*p.1+t*q.1,s*p.2.1+t*q.2.1,s*p.2.2+t*q.2.2)

def cross (D E : ℚ) (p q : Triple) : ℚ :=
  (E-D)*p.1^2*q.1-E*p.2.1^2*q.2.1+D*p.2.2^2*q.2.2

theorem line_value (D E s t : ℚ) (p q : Triple) :
    value D E (mix s t p q) = s^3*value D E p+t^3*value D E q+
      3*s*t*(s*cross D E p q+t*cross D E q p) := by
  unfold value mix cross
  ring

theorem line_extra {D E s t : ℚ} {p q : Triple} (hs : s≠0) (ht : t≠0)
    (hp : value D E p=0) (hq : value D E q=0) :
    value D E (mix s t p q)=0 ↔ s*cross D E p q+t*cross D E q p=0 := by
  rw [line_value,hp,hq]
  simp [mul_eq_zero,hs,ht]

def pivot (p : Triple) : ℚ :=
  if p.1 ≠ 0 then p.1 else if p.2.1 ≠ 0 then p.2.1 else p.2.2

def normalized (p : Triple) : Option Triple :=
  let c := pivot p
  if c=0 then none else some (p.1/c,p.2.1/c,p.2.2/c)

theorem normalized_on {D E : ℚ} {p q : Triple} (hp : value D E p=0)
    (hq : normalized p=some q) : value D E q=0 := by
  by_cases h : pivot p=0
  · simp [normalized,h] at hq
  · have e : (p.1/pivot p,p.2.1/pivot p,p.2.2/pivot p)=q := by
      simpa [normalized,h] using hq
    rw [←e]
    unfold value at hp ⊢
    dsimp only
    field_simp [h]
    linear_combination hp

def secant (D E : ℚ) (p q : Triple) : Option Triple :=
  normalized (mix (cross D E q p) (-cross D E p q) p q)

theorem secant_on {D E : ℚ} {p q r : Triple} (hp : value D E p=0)
    (hq : value D E q=0) (hr : secant D E p q=some r) : value D E r=0 := by
  apply normalized_on _ hr
  rw [line_value,hp,hq]
  ring

def chords (D E : ℚ) (L : List Triple) : List Triple :=
  ((L.flatMap fun p => L.filterMap fun q =>
    if p=q then none else secant D E p q).eraseDups).filter (fun w => !(L.contains w))

theorem chords_exact {D E : ℚ} {L : List Triple} {w : Triple} :
    w ∈ chords D E L ↔ w ∉ L ∧ ∃ p ∈ L, ∃ q ∈ L, p≠q ∧ secant D E p q=some w := by
  have e (p q : Triple) : (if p=q then none else secant D E p q)=some w ↔
      p≠q ∧ secant D E p q=some w := by
    by_cases h : p=q <;> simp [h]
  simp [chords,List.mem_flatMap,List.mem_filterMap,e,and_comm]

theorem chords_on {D E : ℚ} {L : List Triple} (h : ∀ p ∈ L, value D E p=0)
    {w : Triple} (hw : w ∈ chords D E L) : value D E w=0 := by
  obtain ⟨_,p,hp,q,hq,_,e⟩ := chords_exact.mp hw
  exact secant_on (h p hp) (h q hq) e

def gaps (p : Triple) : ℚ × ℚ :=
  (p.2.1^3-p.1^3,p.2.2^3-p.1^3)

theorem projection_on {D E : ℚ} {p : Triple}
    (hd : p.2.1^3-p.1^3=D) (he : p.2.2^3-p.1^3=E) : value D E p=0 := by
  unfold value
  linear_combination D*he-E*hd

theorem lift_exact {D E x u v : ℚ} (hD : D≠0) (hu : u^3-1≠0)
    (hplane : value D E (1,u,v)=0) :
    ( (x*u)^3-x^3=D ∧ (x*v)^3-x^3=E ) ↔ x^3=D/(u^3-1) := by
  constructor
  · rintro ⟨h,_⟩
    apply (eq_div_iff hu).mpr
    rw [mul_pow] at h
    linear_combination h
  · intro h
    have e := (eq_div_iff hu).mp h
    constructor
    · rw [mul_pow]
      linear_combination e
    · rw [mul_pow]
      apply mul_left_cancel₀ hD
      unfold value at hplane
      dsimp only at hplane
      linear_combination x^3*hplane + E*e

structure Pair where
  first : Triple
  second : Triple
  deriving DecidableEq

def H (c : Pair) : ℚ := (gaps c.first).1
def K (c : Pair) : ℚ := (gaps c.first).2
def O : Triple := (1,1,1)

def seeds (c : Pair) : List Triple :=
  [O] ++ (normalized c.first).toList ++ (normalized c.second).toList

def stageOne (c : Pair) : List Triple := chords (H c) (K c) (seeds c)
def stageTwo (c : Pair) : List Triple := chords (H c) (K c) (seeds c ++ stageOne c)
def fresh (c : Pair) : List Triple := stageOne c ++ stageTwo c

theorem fresh_exact {c : Pair} {r : Triple} :
    r ∈ fresh c ↔ r ∈ stageOne c ∨
      (r ∉ seeds c ++ stageOne c ∧
        ∃ p ∈ seeds c ++ stageOne c, ∃ q ∈ seeds c ++ stageOne c,
          p≠q ∧ secant (H c) (K c) p q=some r) := by
  simp only [fresh,List.mem_append,stageTwo,chords_exact]

theorem fresh_on {c : Pair} (h : ∀ p ∈ seeds c, value (H c) (K c) p=0)
    {r : Triple} (hr : r ∈ fresh c) : value (H c) (K c) r=0 := by
  have h₁ : ∀ p ∈ stageOne c, value (H c) (K c) p=0 := fun _ e => chords_on h e
  have h₂ : ∀ p ∈ seeds c ++ stageOne c, value (H c) (K c) p=0 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · exact h₁ p hp
  rcases List.mem_append.mp hr with hr | hr
  · exact h₁ r hr
  · exact chords_on h₂ hr

def positiveDirection (r : Triple) : Prop := r.1=1 ∧ 1<r.2.1 ∧ r.2.1<r.2.2
instance (r : Triple) : Decidable (positiveDirection r) := inferInstanceAs (Decidable (r.1=1 ∧ 1<r.2.1 ∧ r.2.1<r.2.2))

def scalar (c : Pair) (r : Triple) : ℚ := H c/(r.2.1^3-1)

def rejects (c : Pair) (r : Triple) : Bool :=
  !(decide (positiveDirection r)) ||
    !(numeratorPass (scalar c r)) || !(cubeRat (scalar c r))

def checked (c : Pair) : Bool := (fresh c).all (rejects c)

theorem reject_sound {c : Pair} {r : Triple} (hc : checked c=true)
    (hr : r ∈ fresh c) (hpos : positiveDirection r) :
    ¬ ∃ x : ℚ, x^3=scalar c r := by
  have acc := List.all_eq_true.mp hc r hr
  rintro ⟨x,hx⟩
  simp [rejects,hpos,←hx,numeratorPass_of_cube,cubeRat_of_cube] at acc

end OMA.WitnessProjectiveShift

#print axioms OMA.WitnessProjectiveShift.line_value
#print axioms OMA.WitnessProjectiveShift.line_extra
#print axioms OMA.WitnessProjectiveShift.secant_on
#print axioms OMA.WitnessProjectiveShift.chords_exact
#print axioms OMA.WitnessProjectiveShift.projection_on
#print axioms OMA.WitnessProjectiveShift.lift_exact
#print axioms OMA.WitnessProjectiveShift.fresh_exact
#print axioms OMA.WitnessProjectiveShift.fresh_on
#print axioms OMA.WitnessProjectiveShift.reject_sound

