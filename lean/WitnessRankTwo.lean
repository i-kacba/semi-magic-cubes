import WitnessRationalSupportControls

/-! Direct intersection of two fixed sections of the cube sum 549215659. -/

namespace OMA.WitnessRankTwo

abbrev Point := ℚ × ℚ

def total : ℚ := 549215659
def pivot (side : Bool) : ℚ := if side then 618 else 619
def curveSum (side : Bool) : ℚ := total - (pivot side)^3

def bases (side : Bool) : Point × Point :=
  if side then ((178,675),(115,678)) else ((72,678),(165,675))

theorem bases_on_section (side : Bool) :
    (bases side).1.1^3+(bases side).1.2^3 = curveSum side ∧
      (bases side).2.1^3+(bases side).2.2^3 = curveSum side := by
  cases side <;> norm_num [bases,curveSum,total,pivot]

def encode (D : ℚ) (p : Point) : Point :=
  (12*D/(p.1+p.2),36*D*(p.1-p.2)/(p.1+p.2))

private def plus : Option Point → Option Point → Option Point
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x=u ∧ y = -v then none else
      let s := if x=u then 3*x^2/(2*y) else (v-y)/(u-x)
      let t := s^2-x-u
      some (t,s*(x-t)-y)

private def times (P : Point) : ℕ → Option Point
  | 0 => none
  | n+1 => plus (times P n) (some P)

private def signedTimes (P : Point) (n : ℤ) : Option Point :=
  let U := times P n.natAbs
  if n<0 then U.map fun (x,y) => (x,-y) else U

private def decode (D : ℚ) : Option Point → Option Point
  | none => none
  | some (x,y) =>
    if x=0 then none else
      let u := (36*D+y)/(6*x)
      let v := (36*D-y)/(6*x)
      if 0<u ∧ 0<v then some (u,v) else none

def orbitPair (side : Bool) (m n : ℤ) : Option Point :=
  let D := curveSum side
  let (P,Q) := bases side
  decode D (plus (signedTimes (encode D P) m) (signedTimes (encode D Q) n))

def coefficients (B : ℕ) : List ℤ := (List.range (2*B+1)).map fun i : ℕ => (i:ℤ)-B

theorem mem_coefficients {B : ℕ} {n : ℤ} (h₁ : -(B:ℤ) ≤ n) (h₂ : n ≤ B) :
    n ∈ coefficients B := by
  apply List.mem_map.mpr
  refine ⟨(n+B).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

def signature (x : ℚ) : ℕ := (x.num.natAbs % 1000003)*1000003 + x.den % 1000003

def rowKeys (side : Bool) (B : ℕ) (m : ℤ) : List ℕ :=
  (coefficients B).filterMap fun n => (orbitPair side m n).bind fun (e,_) =>
    if side && (e == 675 || e == 678) then none else some (signature e)

theorem row_mem {side : Bool} {B : ℕ} {m n : ℤ} {e f : ℚ}
    (hn₁ : -(B:ℤ) ≤ n) (hn₂ : n ≤ B) (h : orbitPair side m n = some (e,f))
    (keep : side = false ∨ (e ≠ 675 ∧ e ≠ 678)) :
    signature e ∈ rowKeys side B m := by
  apply List.mem_filterMap.mpr
  refine ⟨n, mem_coefficients hn₁ hn₂, ?_⟩
  rcases keep with rfl | ⟨h₁,h₂⟩
  · simp [h]
  · simp [h,h₁,h₂]

theorem known_intersections :
    orbitPair true (-1) 0 = some (675,178) ∧ orbitPair false 0 (-1) = some (675,165) ∧
      orbitPair true 0 (-1) = some (678,115) ∧ orbitPair false (-1) 0 = some (678,72) := by
  decide +kernel

/-- In the placement with marked roots 72, 678, 619, 618 and 115,
the two section equations determine a common ninth value. -/
theorem corner_agrees {e r h : ℚ}
    (h618 : e^3+r^3=curveSum true) (h619 : e^3+h^3=curveSum false) :
    total-r^3-72^3 = total-115^3-h^3 := by
  norm_num [curveSum,pivot,total] at h618 h619 ⊢
  linarith

theorem only_old_cube_completion {e r h i : ℚ} (he : e = 675 ∨ e = 678)
    (h618 : e^3+r^3=curveSum true) (h619 : e^3+h^3=curveSum false)
    (hi : i^3 = total-r^3-72^3) (hne : e ≠ 678) : False := by
  have hr : r ^ 3 = (178 : ℚ)^3 := by
    rw [he.resolve_right hne] at h618
    norm_num [curveSum,pivot,total] at h618 ⊢
    linarith
  rw [hr] at hi
  have hc : (543202659:ℚ) = i^3 := by norm_num [total] at hi; linarith
  exact OMA.WitnessRationalSupport.rankTwo_control.2.2 ⟨i,hc⟩

end OMA.WitnessRankTwo

#print axioms OMA.WitnessRankTwo.bases_on_section
#print axioms OMA.WitnessRankTwo.mem_coefficients
#print axioms OMA.WitnessRankTwo.row_mem
#print axioms OMA.WitnessRankTwo.known_intersections
#print axioms OMA.WitnessRankTwo.corner_agrees
#print axioms OMA.WitnessRankTwo.only_old_cube_completion
