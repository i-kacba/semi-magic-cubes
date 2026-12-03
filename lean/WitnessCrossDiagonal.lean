import WitnessVaryingTradesControls
import WitnessPairClosure

/-! Mixed third-intersection words on the diagonal of an incomplete square. -/

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (value third third_preserves)
open OMA.WitnessVaryingTrades (Grid reflected freshControl p193Control r12Control)
open OMA.WitnessPairClosure (scaled scaled_den_pos scaled_values cubeTest cubeTest_pow)
open OMA.WitnessEightCubeCertificate (int_cube_of_rat_cube)

structure Cross where
  p : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def total (C : Cross) : ℚ := C.p^3 + C.a^3 + C.b^3
def balanced (C : Cross) : Prop := C.a^3 + C.b^3 = C.c^3 + C.d^3
def fixedRoots (C : Cross) : List ℚ := [C.p,C.a,C.b,C.c,C.d]
def gap (C : Cross) : ℚ := C.d^3 - C.a^3
def seedP (C : Cross) : Point := (C.d,C.a)
def seedQ (C : Cross) : Point := (C.b,C.c)

def placements (p a b c d : ℚ) : List Cross :=
  [⟨p,a,b,c,d⟩,⟨p,a,b,d,c⟩,⟨p,b,a,c,d⟩,⟨p,b,a,d,c⟩]

def blocks (g : Grid) : List (List Cross) :=
  [placements g.e g.w g.f g.u g.h, placements g.f g.w g.e g.v g.i,
   placements g.h g.z g.i g.u g.e, placements g.i g.z g.h g.v g.f]

def inputs : List Grid := [freshControl,p193Control,r12Control]

def word (P R U : Point) : Option Point := do
  let M ← third (1,1) P R
  let T ← third (1,1) M M
  third (1,1) T U

def signs (p : Point) : List Point := [p,reflected p]

def diagonals (C : Cross) : List Point :=
  ((signs (seedQ C)).flatMap fun R => [seedP C,R].flatMap fun U =>
    (word (seedP C) R U).toList.flatMap signs).eraseDups

theorem mem_diagonals {C : Cross} {q : Point} :
    q ∈ diagonals C ↔
      ∃ R ∈ signs (seedQ C), ∃ U ∈ [seedP C,R], ∃ W,
        word (seedP C) R U = some W ∧ q ∈ signs W := by
  simp [diagonals,List.mem_eraseDups,List.mem_flatMap]

theorem reflected_value (q : Point) : value (1,1) (reflected q) = value (1,1) q := by
  unfold reflected value
  dsimp
  ring

theorem word_preserves {P R U W : Point} {D : ℚ} (hP : value (1,1) P = D)
    (hR : value (1,1) R = D) (hU : value (1,1) U = D) (h : word P R U = some W) :
    value (1,1) W = D := by
  cases hm : third (1,1) P R with
  | none => simp [word,hm] at h
  | some M =>
    cases ht : third (1,1) M M with
    | none => simp [word,hm,ht] at h
    | some T =>
      have hM := third_preserves hP hR hm
      have hT := third_preserves hM hM ht
      exact third_preserves hT hU (by simpa [word,hm,ht] using h)

theorem on_curve {C : Cross} {q : Point} (hb : balanced C) (hq : q ∈ diagonals C) :
    q.1^3 - q.2^3 = gap C := by
  have hP : value (1,1) (seedP C) = gap C := by simp [value,seedP,gap]
  have hQ : value (1,1) (seedQ C) = gap C := by
    simp only [value,seedQ,gap,one_mul]
    unfold balanced at hb
    linarith only [hb]
  obtain ⟨R,hR,U,hU,W,hW,hq⟩ := mem_diagonals.mp hq
  have hR' : value (1,1) R = gap C := by
    simp [signs] at hR
    rcases hR with rfl | rfl
    · exact hQ
    · rw [reflected_value,hQ]
  have hU' : value (1,1) U = gap C := by
    simp at hU
    rcases hU with rfl | rfl
    · exact hP
    · exact hR'
  have h := word_preserves hP hR' hU' hW
  simp [signs] at hq
  rcases hq with rfl | rfl
  · simpa [value] using h
  · simpa [value] using (reflected_value W).trans h

def yValue (C : Cross) (q : Point) : ℚ := total C - C.c^3 - q.1^3
def zValue (C : Cross) (q : Point) : ℚ := total C - C.a^3 - q.1^3

def sixSums (C : Cross) (q : Point) : Prop :=
  C.p^3 + C.a^3 + C.b^3 = total C ∧
  C.c^3 + q.1^3 + yValue C q = total C ∧
  C.d^3 + zValue C q + q.2^3 = total C ∧
  C.p^3 + C.c^3 + C.d^3 = total C ∧
  C.a^3 + q.1^3 + zValue C q = total C ∧
  C.b^3 + yValue C q + q.2^3 = total C

theorem six_sums {C : Cross} {q : Point} (hb : balanced C) (hq : q ∈ diagonals C) :
    sixSums C q := by
  have hc := on_curve hb hq
  unfold balanced at hb
  unfold gap at hc
  unfold sixSums yValue zValue total
  exact ⟨rfl,by ring,by linarith only [hc],by linarith only [hb],by ring,by linarith only [hb,hc]⟩

def known (C : Cross) (q : Point) : List ℚ := fixedRoots C ++ [q.1,q.2]

def positive (q : Point) : Bool := decide (0 < q.1 ∧ 0 < q.2)

def openings (C : Cross) (q : Point) : Bool :=
  positive q && decide (known C q).Nodup &&
    decide (0 < (scaled (total C) (C.c,q.1)).rest ∧ 0 < (scaled (total C) (C.a,q.1)).rest)

def scaledCube (S : ℚ) (p : Point) : Bool :=
  let r := scaled S p
  cubeTest (r.rest.natAbs*r.den^2)

theorem scaledCube_of_cube {S : ℚ} {p : Point} {x : ℚ}
    (h : OMA.WitnessPairClosure.thirdValue S p = x^3) : scaledCube S p = true := by
  let r := scaled S p
  have hv := (scaled_values S p).1
  rw [h] at hv
  have hs : (((r.rest*(r.den:ℤ)^2):ℤ):ℚ) = (x*(r.den:ℚ))^3 := by
    push_cast
    rw [← hv]
    ring
  obtain ⟨k,hk⟩ := int_cube_of_rat_cube hs
  have hnat : r.rest.natAbs*r.den^2=k.natAbs^3 := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs hk
  change cubeTest (r.rest.natAbs*r.den^2) = true
  rw [hnat]
  exact cubeTest_pow k.natAbs

theorem positive_rest {S : ℚ} {p : Point} (h : 0 < OMA.WitnessPairClosure.thirdValue S p) :
    0 < (scaled S p).rest := by
  have hd : 0 < ((scaled S p).den:ℚ) := by exact_mod_cast scaled_den_pos S p
  exact_mod_cast ((scaled_values S p).1 ▸ mul_pos hd h)

def possible (C : Cross) (q : Point) : Bool :=
  openings C q && (scaledCube (total C) (C.c,q.1) || scaledCube (total C) (C.a,q.1))

theorem possible_of_one_cube {C : Cross} {q : Point}
    (hx : 0 < q.1) (ht : 0 < q.2) (hd : (known C q).Nodup)
    (hy : 0 < yValue C q) (hz : 0 < zValue C q)
    (hc : (∃ x : ℚ, x^3=yValue C q) ∨ ∃ x : ℚ, x^3=zValue C q) :
    possible C q = true := by
  have hpos : openings C q = true := by
    have hY := positive_rest (S := total C) (p := (C.c,q.1)) hy
    have hZ := positive_rest (S := total C) (p := (C.a,q.1)) hz
    simp [openings,positive,hx,ht,hd,hY,hZ]
  rw [possible,hpos,Bool.true_and]
  rcases hc with ⟨x,he⟩ | ⟨x,he⟩
  · simp only [scaledCube_of_cube (S := total C) (p := (C.c,q.1)) he.symm,Bool.true_or]
  · simp only [scaledCube_of_cube (S := total C) (p := (C.a,q.1)) he.symm,Bool.or_true]

def trials (L : List Cross) : List (Cross × Point) :=
  L.flatMap fun C => (diagonals C).map fun q => (C,q)

def metrics (L : List Cross) : ℕ × ℕ × ℕ × ℕ :=
  let T := trials L
  (T.length,(T.filter (fun t => positive t.2)).length,
    (T.filter (fun t => openings t.1 t.2)).length,(T.filter (fun t => possible t.1 t.2)).length)

def block (g : Grid) (i : ℕ) : List Cross := (blocks g)[i]?.getD []

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.mem_diagonals
#print axioms OMA.WitnessCrossDiagonal.reflected_value
#print axioms OMA.WitnessCrossDiagonal.word_preserves
#print axioms OMA.WitnessCrossDiagonal.on_curve
#print axioms OMA.WitnessCrossDiagonal.six_sums
#print axioms OMA.WitnessCrossDiagonal.scaledCube_of_cube
#print axioms OMA.WitnessCrossDiagonal.possible_of_one_cube
