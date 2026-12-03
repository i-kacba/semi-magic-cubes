import WitnessDiagonalGapMWProjectNew
import WitnessScoreFibresBase

/-! A moving edge differs from a fixed pair of axial twists. -/

namespace OMA.WitnessMovingEdgeTwists

open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessFixedDiagonalGapRatio (passes passes_cube moduli)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessMovingWeight (cubeResidue)

abbrev Pair := ℚ × ℚ
abbrev Word := ℤ × ℤ
abbrev Label := Word × Bool × Word

def a : ℚ := 262745
def b : ℚ := 857387
def d : ℚ := 943363
def e : ℚ := 1132285

theorem anchor : a^3+e^3=b^3+d^3 := by norm_num [a,b,d,e]

def IsMixed (w : Word) : Prop := w.1≠0 ∧ w.2≠0 ∧ w.1.natAbs+w.2.natAbs≤3
instance (w : Word) : Decidable (IsMixed w) := by unfold IsMixed; infer_instance

def coeffs : List ℤ := (List.range 5).map (fun n : ℕ => (n:ℤ)-2)

theorem coeffs_exact (x : ℤ) : x∈coeffs ↔ -2≤x ∧ x≤2 := by
  unfold coeffs
  rw [List.mem_map]
  constructor
  · rintro ⟨n,hn,he⟩
    have := List.mem_range.mp hn
    omega
  · rintro ⟨hlo,hhi⟩
    exact ⟨(x+2).toNat,List.mem_range.mpr (by omega),by omega⟩

def words : List Word := (coeffs.flatMap fun i => coeffs.map (fun j => (i,j))).filter
  (fun w => decide (IsMixed w))

theorem words_exact (i j : ℤ) : (i,j)∈words ↔ IsMixed (i,j) := by
  constructor
  · intro hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    obtain ⟨hi,hj,hij⟩ := h
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i,(coeffs_exact i).mpr (by omega),
      List.mem_map.mpr ⟨j,(coeffs_exact j).mpr (by omega),rfl⟩⟩,
      decide_eq_true (show IsMixed (i,j) from ⟨hi,hj,hij⟩)⟩

def labels : List Label := words.flatMap fun r =>
  [false,true].flatMap fun p => words.map (fun c => (r,p,c))

theorem labels_exact (r c : Word) (p : Bool) :
    (r,p,c)∈labels ↔ IsMixed r ∧ IsMixed c := by
  rcases r with ⟨i,j⟩
  rcases c with ⟨m,n⟩
  simp only [labels,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,hr,q,hq,k,hk,e₁,e₂,e₃⟩
    subst r; subst q; subst k
    exact ⟨(words_exact i j).mp hr,(words_exact m n).mp hk⟩
  · rintro ⟨hr,hk⟩
    exact ⟨(i,j),(words_exact i j).mpr hr,p,by cases p <;> simp,
      (m,n),(words_exact m n).mpr hk,rfl,rfl,rfl⟩

def encode (D : ℚ) (p : Pair) : Pair :=
  (12*D/(p.2-p.1),-36*D*(p.1+p.2)/(p.2-p.1))

def decode (D : ℚ) (p : Pair) : Pair :=
  ((-p.2-36*D)/(6*p.1),(36*D-p.2)/(6*p.1))

theorem decode_gap (D x y : ℚ) (hx : x≠0) (hy : y^2=x^3-432*D^2) :
    (decode D (x,y)).2^3-(decode D (x,y)).1^3=D := by
  simp only [decode]
  field_simp [hx]
  linear_combination 216*D*hy

def multiple (p : Pair) (n : ℤ) : Option Pair :=
  let q := if n<0 then (p.1,-p.2) else p
  (List.range n.natAbs).foldl (fun R _ => mordellAdd R (some q)) none

def arm (p q : Pair) (w : Word) : Option Pair :=
  let D := p.2^3-p.1^3
  if D=0 then none else
    (mordellAdd (multiple (encode D p) w.1) (multiple (encode D q) w.2)).bind fun P =>
      if P.1=0 then none else some (decode D P)

structure Grid where
  r : ℚ
  s : ℚ
  v : ℚ
  k : ℚ
  l : ℚ
  g : ℚ
  h : ℚ
  w : ℚ

def make (t : Label) : Option Grid := do
  let (g,h) ← arm (a,b) (d,e) t.1
  let (r,s,k,l) := if t.2.1 then (d,e,a,b) else (a,b,d,e)
  let (v,w) ← arm (r,g) (s,h) t.2.2
  return ⟨r,s,v,k,l,g,h,w⟩

def Grid.eight (G : Grid) : List ℚ := [G.r,G.s,G.v,G.k,G.l,G.g,G.h,G.w]
def Grid.ninth (G : Grid) : ℚ := G.v^3+G.k^3-G.r^3

def Grid.positive (G : Grid) : Bool :=
  G.eight.all (fun r => decide (0<r)) &&
    decide (0<G.ninth ∧ G.eight.Nodup ∧ G.ninth∉G.eight.map (·^3))

def rejects (t : Label) : Bool :=
  match make t with
  | none => true
  | some G => !G.positive || !passes G.ninth || !cubeRat G.ninth

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem checked : labels.length=288 ∧
    (labels.filter (fun t => ((make t).map Grid.positive).getD false)).length=21 ∧
    labels.all rejects=true := by
  decide +kernel

theorem no_completion (r c : Word) (p : Bool) (hr : IsMixed r) (hc : IsMixed c)
    {G : Grid} (hg : make (r,p,c)=some G) (hp : G.positive=true) :
    ¬ ∃ z : ℚ, z^3=G.ninth := by
  rintro ⟨z,hz⟩
  have h := List.all_eq_true.mp checked.2.2 (r,p,c) ((labels_exact r c p).mpr ⟨hr,hc⟩)
  have hc₁ := passes_cube z
  have hc₂ := cubeRat_of_cube z
  rw [hz] at hc₁ hc₂
  simp [rejects,hg,hp,hc₁,hc₂] at h

def control : Grid := (make ((-1,2),false,(-2,-1))).getD ⟨0,0,0,0,0,0,0,0⟩

def values (G : Grid) : Fin 3 → Fin 3 → ℚ :=
  ![![G.ninth,G.s^3,G.g^3],![G.r^3,G.w^3,G.l^3],![G.h^3,G.k^3,G.v^3]]

def diagonalRatio (x y : ℚ) : ℚ := min |x| |y| / max |x| |y|

theorem ratio_symm (x y : ℚ) : diagonalRatio x y=diagonalRatio y x := by
  simp [diagonalRatio,min_comm,max_comm]

theorem ratio_scale (x y s : ℚ) (hs : 0<s) :
    diagonalRatio (s*x) (s*y)=diagonalRatio x y := by
  by_cases h : |x|≤|y|
  · have hs' := mul_le_mul_of_nonneg_left h hs.le
    simp only [diagonalRatio,abs_mul,abs_of_pos hs,min_eq_left h,max_eq_right h,
      min_eq_left hs',max_eq_right hs']
    exact mul_div_mul_left _ _ hs.ne'
  · have h' : |y|≤|x| := le_of_not_ge h
    have hs' := mul_le_mul_of_nonneg_left h' hs.le
    simp only [diagonalRatio,abs_mul,abs_of_pos hs,min_eq_right h',max_eq_left h',
      min_eq_right hs',max_eq_left hs']
    exact mul_div_mul_left _ _ hs.ne'

def ratios (G : Grid) : List ℚ :=
  [diagonalRatio (G.r-G.l) (G.s-G.k),diagonalRatio (G.r-G.h) (G.s-G.g),
   diagonalRatio (G.r-G.w) (G.v-G.g),diagonalRatio (G.s-G.w) (G.v-G.h),
   diagonalRatio (G.k-G.h) (G.l-G.g)]

theorem control_verified :
    control.positive=true ∧ passes control.ninth=false ∧
    (∀ i : Fin 3, ∑ j, values control i j=(∑ j, values control 0 j)) ∧
    (∀ j : Fin 3, ∑ i, values control i j=(∑ i, values control i 0)) ∧
    (∑ j, values control 0 j)=(∑ i, values control i 0) ∧
    ((ratios control).all fun h => decide (h≠9/11 ∧ h≠85/101 ∧ h≠35/79))=true := by
  decide +kernel

theorem control_prefix :
    (moduli.take 7).map (fun p =>
      cubeResidue p control.ninth.num && cubeResidue p control.ninth.den) =
      [true,true,true,true,true,true,false] ∧ (moduli.take 7).getLast?=some 43 := by
  decide +kernel

theorem control_noncube : ¬ ∃ z : ℚ, z^3=control.ninth := by
  rintro ⟨z,hz⟩
  have h := passes_cube z
  rw [hz,control_verified.2.1] at h
  cases h

end OMA.WitnessMovingEdgeTwists

#print axioms OMA.WitnessMovingEdgeTwists.anchor
#print axioms OMA.WitnessMovingEdgeTwists.words_exact
#print axioms OMA.WitnessMovingEdgeTwists.labels_exact
#print axioms OMA.WitnessMovingEdgeTwists.decode_gap
#print axioms OMA.WitnessMovingEdgeTwists.checked
#print axioms OMA.WitnessMovingEdgeTwists.no_completion
#print axioms OMA.WitnessMovingEdgeTwists.ratio_symm
#print axioms OMA.WitnessMovingEdgeTwists.ratio_scale
#print axioms OMA.WitnessMovingEdgeTwists.control_verified
#print axioms OMA.WitnessMovingEdgeTwists.control_prefix
#print axioms OMA.WitnessMovingEdgeTwists.control_noncube

