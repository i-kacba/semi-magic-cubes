import WitnessBandCosetJoin

/-! Exact signed axial tests for a positive eight-root table with a
forced ninth cube value. Any residual secant is linear in the hole root. -/

namespace OMA.WitnessSingleSecantCosets

open OMA.WitnessMovingEdgeTwists (Pair)

structure Strip where
  a : ℚ
  b : ℚ
  d : ℚ
  e : ℚ
  u : ℚ
  v : ℚ

def Strip.gap (s : Strip) : ℚ := s.d^3-s.a^3
def Strip.horizontal (s : Strip) : ℚ := s.b^3-s.a^3
def corner (s : Strip) (p : Pair) : ℚ := p.1^3+s.u^3-s.a^3

def roots {K : Type*} [Field K] (s : Strip) (p : Pair) (r : K) : Fin 3 → Fin 3 → K :=
  ![![s.a,s.b,p.1],![s.d,s.e,p.2],![s.u,s.v,r]]

def choices : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

def axisDet {K : Type*} [Field K] (s : Strip) (p : Pair) (axis : Bool)
    (pair : Fin 3) (mode : Fin 4) (r : K) : K :=
  let g := roots s p r
  let (j,k) := choices pair
  let m (i : Fin 3) :=
    let mk := if axis then (g j i,g k i) else (g i j,g i k)
    if mode.val = i.val+1 then (-mk.2,-mk.1) else mk
  ((m 1).1-(m 0).1)*((m 2).2-(m 0).2)-((m 1).2-(m 0).2)*((m 2).1-(m 0).1)

set_option maxHeartbeats 0

theorem axis_affine {K : Type*} [Field K] (s : Strip) (p : Pair) (axis : Bool)
    (pair : Fin 3) (mode : Fin 4) (r : K) :
    axisDet s p axis pair mode r = axisDet s p axis pair mode (0:K) +
      (axisDet s p axis pair mode (1:K)-axisDet s p axis pair mode 0)*r := by
  cases axis <;> fin_cases pair <;> fin_cases mode <;>
    norm_num [axisDet,roots,choices,Matrix.cons_val_two] <;> ring

theorem axis_cast_real (s : Strip) (p : Pair) (axis : Bool)
    (pair : Fin 3) (mode : Fin 4) (r : ℚ) :
    axisDet s p axis pair mode (r:ℝ) = ((axisDet s p axis pair mode r:ℚ):ℝ) := by
  cases axis <;> fin_cases pair <;> fin_cases mode <;>
    norm_num [axisDet,roots,choices,Matrix.cons_val_two]

def avoids (s : Strip) (p : Pair) (a : Bool) (i : Fin 3) (j : Fin 4) : Bool :=
  let c := axisDet s p a i j (0:ℚ)
  let m := axisDet s p a i j (1:ℚ)-c
  if m=0 then decide (c≠0) else decide (c^3+m^3*corner s p≠0)

theorem avoids_sound {s : Strip} {p : Pair} {a : Bool} {i : Fin 3} {j : Fin 4}
    (h : avoids s p a i j=true) {r : ℝ} (hr : r^3=(corner s p:ℝ)) :
    axisDet s p a i j r ≠ 0 := by
  let c := axisDet s p a i j (0:ℚ)
  let m := axisDet s p a i j (1:ℚ)-c
  have e0 : axisDet s p a i j (0:ℝ) = ((axisDet s p a i j 0:ℚ):ℝ) := by
    simpa only [Rat.cast_zero] using axis_cast_real s p a i j 0
  have e1 : axisDet s p a i j (1:ℝ) = ((axisDet s p a i j 1:ℚ):ℝ) := by
    simpa only [Rat.cast_one] using axis_cast_real s p a i j 1
  have en : axisDet s p a i j r=(c:ℝ)+(m:ℝ)*r := by
    rw [axis_affine,e0,e1]
    simp only [m,c,Rat.cast_sub]
  change (if m=0 then decide (c≠0) else decide (c^3+m^3*corner s p≠0))=true at h
  by_cases hm : m=0
  · rw [if_pos hm] at h
    have hc : (c:ℝ)≠0 := by exact_mod_cast (of_decide_eq_true h : c≠0)
    simpa [en,hm] using hc
  · rw [if_neg hm] at h
    intro hz
    rw [en] at hz
    have hl : (m:ℝ)*r=-(c:ℝ) := by linarith
    have hz' : (c:ℝ)^3+(m:ℝ)^3*(corner s p:ℝ)=0 := by
      rw [←hr,←mul_pow,hl]
      ring
    exact of_decide_eq_true h (by exact_mod_cast hz')

def singleSecant (s : Strip) (p : Pair) : Bool :=
  decide (axisDet s p false 0 1 (0:ℚ)=0) &&
  decide (axisDet s p false 0 1 (1:ℚ)=0) &&
  decide (∀ (a : Bool) (i : Fin 3) (j : Fin 4),
    (a=false ∧ i=0 ∧ j=1) ∨ avoids s p a i j=true)

theorem single_secant_sound {s : Strip} {p : Pair} (h : singleSecant s p=true)
    {r : ℝ} (hr : r^3=(corner s p:ℝ)) (a : Bool) (i : Fin 3) (j : Fin 4) :
    axisDet s p a i j r=0 ↔ a=false ∧ i=0 ∧ j=1 := by
  obtain ⟨hmarks,hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc0,hc1⟩ := Bool.and_eq_true_iff.mp hmarks
  constructor
  · intro hz
    exact (of_decide_eq_true hrest a i j).resolve_right (fun hs => avoids_sound hs hr hz)
  · rintro ⟨rfl,rfl,rfl⟩
    have h0 : axisDet s p false 0 1 (0:ℝ)=0 := by
      simpa only [of_decide_eq_true hc0,Rat.cast_zero] using axis_cast_real s p false 0 1 0
    have h1 : axisDet s p false 0 1 (1:ℝ)=0 := by
      simpa only [of_decide_eq_true hc1,Rat.cast_one,Rat.cast_zero] using axis_cast_real s p false 0 1 1
    simp [axis_affine s p false 0 1 r,h0,h1]

def values (s : Strip) (p : Pair) : Fin 3 → Fin 3 → ℚ :=
  ![![p.2^3,s.b^3,s.u^3],![s.a^3,corner s p,s.e^3],![s.v^3,s.d^3,p.1^3]]

def physical (s : Strip) (p : Pair) : Bool :=
  let cells := (List.finRange 3).flatMap (fun i => (List.finRange 3).map (values s p i))
  decide (s.b < p.1) && (cells.all (fun c => decide (0<c))) && decide cells.Nodup

theorem six_sums (s : Strip) (p : Pair)
    (h₁ : s.e^3-s.d^3=s.horizontal) (h₂ : s.v^3-s.u^3=s.horizontal)
    (h₃ : p.2^3-p.1^3=s.gap) :
    (∀ i, ∑ j, values s p i j = ∑ j, values s p 0 j) ∧
      (∀ j, ∑ i, values s p i j = ∑ j, values s p 0 j) := by
  unfold Strip.horizontal Strip.gap at *
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [values,corner,Fin.sum_univ_succ] <;> linarith only [h₁,h₂,h₃]

end OMA.WitnessSingleSecantCosets

#print axioms OMA.WitnessSingleSecantCosets.axis_affine
#print axioms OMA.WitnessSingleSecantCosets.avoids_sound
#print axioms OMA.WitnessSingleSecantCosets.single_secant_sound
#print axioms OMA.WitnessSingleSecantCosets.six_sums
