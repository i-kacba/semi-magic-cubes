import WitnessReverseHole
import WitnessSearch

/-! A finite two-arm completion test on the re-anchored R47 strips. -/

namespace OMA.WitnessDoubleArm

open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessReverseHole (Strip strips atCol)
open OMA.WitnessSearch (rectGrid rectangle_completion official_of_rat_grid)

structure Chart where
  a : ℚ
  b : ℚ
  d : ℚ
  e : ℚ
  first : Point
  second : Point
  fresh : Point
  deriving DecidableEq

def makeChart (s : Strip) (k : Fin 3) : Chart :=
  let (i,j) := if atCol s.first k < atCol s.first 2 then (k,2) else (2,k)
  let v (k : Fin 3) : Point := (atCol s.second k,atCol s.first k)
  ⟨atCol s.first i,atCol s.first j,atCol s.second i,atCol s.second j,v 0,v 1,v 2⟩

def labels : List (Fin 3) := [0,1]

def outsideOldHeight (r : Chart) : Bool :=
  decide (23779889 < max (r.b/r.a).den (r.e/r.a).den)

def chartsFrom (ss : List Strip) : List Chart :=
  ((ss.flatMap fun s => labels.map (makeChart s)).filter outsideOldHeight).eraseDups

def charts : List Chart := chartsFrom strips

theorem chart_scope {r : Chart} : r ∈ charts ↔ outsideOldHeight r = true ∧
    ∃ s ∈ strips, ∃ k ∈ labels, makeChart s k = r := by
  simp [charts,chartsFrom,and_comm]

def bottomMarks (r : Chart) : List Point := [(r.b,r.a),(r.e,r.d)]
def rightMarks (r : Chart) : List Point := [r.first,r.second,r.fresh]

def mixPoints (L : List Point) (includePair : Point → Point → Bool) : List Point :=
  (L.flatMap fun p => L.flatMap fun q =>
    if p ≠ q ∧ includePair p q = true then
      [false,true].flatMap fun b =>
        (OMA.WitnessMixedDoubles.mix p q b).toList.flatMap OMA.WitnessMixedDoubles.signed
    else []).eraseDups.filter fun w => decide (0 < w.1 ∧ 0 < w.2) && !(L.contains w)

theorem mix_scope {L : List Point} {f : Point → Point → Bool} {w : Point} :
    w ∈ mixPoints L f ↔ (0 < w.1 ∧ 0 < w.2) ∧ w ∉ L ∧
      ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ f p q = true ∧
        ∃ b : Bool, ∃ v, OMA.WitnessMixedDoubles.mix p q b = some v ∧
          w ∈ OMA.WitnessMixedDoubles.signed v := by
  have one (p q : Point) (b : Bool) :
      w ∈ ((OMA.WitnessMixedDoubles.mix p q b).toList.flatMap OMA.WitnessMixedDoubles.signed) ↔
        ∃ v, OMA.WitnessMixedDoubles.mix p q b = some v ∧ w ∈ OMA.WitnessMixedDoubles.signed v := by
    cases OMA.WitnessMixedDoubles.mix p q b <;> simp
  have branch (p q : Point) :
      w ∈ (if p ≠ q ∧ f p q = true then
        [false,true].flatMap fun b =>
          (OMA.WitnessMixedDoubles.mix p q b).toList.flatMap OMA.WitnessMixedDoubles.signed else []) ↔
      p ≠ q ∧ f p q = true ∧ ∃ b : Bool, ∃ v,
        OMA.WitnessMixedDoubles.mix p q b = some v ∧ w ∈ OMA.WitnessMixedDoubles.signed v := by
    by_cases h : p ≠ q ∧ f p q = true
    · simp [h,one]
    · rw [if_neg h]
      constructor
      · simp
      · exact fun ⟨hp,hq,_⟩ => (h ⟨hp,hq⟩).elim
  have not_contains : L.contains w = false ↔ w ∉ L := by simp
  simp only [mixPoints,List.mem_filter,List.mem_eraseDups,List.mem_flatMap,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',not_contains]
  simp only [branch]
  constructor
  · rintro ⟨gen,pos,fresh⟩
    exact ⟨pos,fresh,gen⟩
  · rintro ⟨pos,fresh,gen⟩
    exact ⟨gen,pos,fresh⟩

def bottom (r : Chart) : List Point := mixPoints (bottomMarks r) (fun _ _ => true)
def right (r : Chart) : List Point :=
  mixPoints (rightMarks r) (fun p q => decide (p = r.fresh ∨ q = r.fresh))

def ninth (r : Chart) (p q : Point) : ℚ := p.2^3 + q.2^3 - r.a^3

def eight (r : Chart) (p q : Point) : List ℚ :=
  [r.a,r.b,q.2,r.d,r.e,q.1,p.2,p.1]

def eligible (r : Chart) (p q : Point) : Bool :=
  decide ((eight r p q).Nodup ∧ 0 < ninth r p q) &&
    !((eight r p q).map (fun x => x^3)).contains (ninth r p q)

def trials (r : Chart) : List (Point × Point) :=
  (bottom r).flatMap fun p => (right r).filterMap fun q =>
    if eligible r p q then some (p,q) else none

theorem trials_exact {r : Chart} {p q : Point} :
    (p,q) ∈ trials r ↔ p ∈ bottom r ∧ q ∈ right r ∧ eligible r p q = true := by
  simp only [trials,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    by_cases e : eligible r u v = true
    · simp [e] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨hu,hv,e⟩
    · simp [e] at h
  · rintro ⟨hp,hq,e⟩
    exact ⟨p,hp,q,hq,by simp [e]⟩

theorem ninth_join {r : Chart} {p q : Point} {z : ℚ} :
    z^3 = ninth r p q ↔ q.2^3 - r.a^3 = z^3 - p.2^3 := by
  unfold ninth
  constructor <;> intro h <;> linear_combination -h

def roots (r : Chart) (p q : Point) (z : ℚ) : Fin 3 → Fin 3 → ℚ :=
  rectGrid r.a r.b r.d r.e p.2 p.1 q.2 q.1 z

theorem rational_witness {r : Chart} {p q : Point} {z : ℚ}
    (hrect : r.a^3 + r.e^3 = r.b^3 + r.d^3)
    (hp : p.1^3 - p.2^3 = r.b^3 - r.a^3)
    (hq : q.1^3 - q.2^3 = r.d^3 - r.a^3)
    (hz : z^3 = ninth r p q)
    (hpos : ∀ i j, 0 < roots r p q z i j)
    (hinj : Function.Injective2 fun i j => roots r p q z i j ^ 3) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  apply official_of_rat_grid _ hpos hinj
  exact (rectangle_completion hrect).mpr ⟨hp,hq,hz⟩

def cubeNumeratorMod (m n : ℕ) : Bool :=
  (List.range m).any fun r => r^3 % m == n % m

theorem cubeNumeratorMod_of_cube (q : ℚ) {m : ℕ} (hm : 0 < m) :
    cubeNumeratorMod m (q^3).num.natAbs = true := by
  refine List.any_eq_true.mpr ⟨q.num.natAbs % m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩
  apply beq_iff_eq.mpr
  simpa only [Rat.num_pow,Int.natAbs_pow] using (Nat.pow_mod q.num.natAbs 3 m).symm

def testModuli : List ℕ := [7,13,19,31,37,43,61,73,79,97,103,109,127]

def numeratorPass (q : ℚ) : Bool :=
  testModuli.all fun m => cubeNumeratorMod m q.num.natAbs

theorem numeratorPass_of_cube (q : ℚ) : numeratorPass (q^3)=true := by
  apply List.all_eq_true.mpr
  intro m hm
  have pos : testModuli.all (fun m => decide (0 < m)) = true := by decide +kernel
  exact cubeNumeratorMod_of_cube q (of_decide_eq_true (List.all_eq_true.mp pos _ hm))

def rejectsPair (r : Chart) (p q : Point) : Bool :=
  let n := ninth r p q
  !(numeratorPass n) || !(cubeRat n) || !(eligible r p q)

def rejected (r : Chart) : Bool :=
  (bottom r).all fun p => (right r).all (rejectsPair r p)

theorem reject_sound {r : Chart} (hr : rejected r = true) {p q : Point}
    (hp : p ∈ bottom r) (hq : q ∈ right r) (he : eligible r p q = true) :
    ¬ ∃ z : ℚ, z^3 = ninth r p q := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp hr p hp) q hq
  rintro ⟨z,hz⟩
  simp [rejectsPair,←hz,numeratorPass_of_cube,cubeRat_of_cube,he] at test

end OMA.WitnessDoubleArm

#print axioms OMA.WitnessDoubleArm.chart_scope
#print axioms OMA.WitnessDoubleArm.mix_scope
#print axioms OMA.WitnessDoubleArm.trials_exact
#print axioms OMA.WitnessDoubleArm.ninth_join
#print axioms OMA.WitnessDoubleArm.rational_witness
#print axioms OMA.WitnessDoubleArm.numeratorPass_of_cube
#print axioms OMA.WitnessDoubleArm.reject_sound

