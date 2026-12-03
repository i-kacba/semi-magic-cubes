import WitnessVaryingTradesSearch

/-! Three eight-cube controls at primitive marked crossings. -/

namespace OMA.WitnessVaryingTrades

open OMA.WitnessRankTwo (Point)

def freshControl : Grid := shifted fresh
  (1382608260765906443271/2759692996501289,1382508911818038408660/2759692996501289) (fresh.f,fresh.h)
def p193Control : Grid := shifted p193
  (7158601609158624/3638673655,6969101083346124/3638673655) (p193.f,p193.h)
def r12Control : Grid := shifted r12
  (53156544879247901712/20263866726077,50755336769760511587/20263866726077) (r12.f,r12.h)

private theorem control_mem {base : Grid} {p q : Point} (hb : base ∈ bases)
    (hp : p ∈ pairs (base.e,base.i)) (hq : q ∈ pairs (base.f,base.h))
    (ha : admissible (shifted base p q)=true) : shifted base p q ∈ allCandidates :=
  List.mem_flatMap.mpr ⟨base,hb,List.mem_filter.mpr ⟨mem_generated.mpr ⟨p,hp,q,hq,rfl⟩,ha⟩⟩

theorem freshControl_mem : freshControl ∈ allCandidates :=
  control_mem (by simp [bases]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p193Control_mem : p193Control ∈ allCandidates :=
  control_mem (by simp [bases]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r12Control_mem : r12Control ∈ allCandidates :=
  control_mem (by simp [bases]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def markContent (g : Grid) : ℕ :=
  [g.u.num.natAbs,g.v.num.natAbs,g.w.num.natAbs,g.z.num.natAbs].foldl Nat.gcd 0

def denAtPrimitiveMarks (g : Grid) : ℕ :=
  ((roots g).map (fun q => (q/(markContent g:ℚ)).den)).foldl Nat.lcm 1

def primitiveClearance (g : Grid) (d : ℕ) (ns : List ℕ) : Prop :=
  roots g = ns.map (fun n => (n:ℚ)/d) ∧ ns.foldl Nat.gcd 0 = 1 ∧
    (corner g*(d:ℚ)^3).den=1

theorem no_corner_cube_after_scale {g : Grid} (hg : g ∈ allCandidates)
    {d : ℚ} (hd : d ≠ 0) : ¬ ∃ x : ℚ, x^3=corner g*d^3 := by
  rintro ⟨x,hx⟩
  apply no_corner_cube hg
  refine ⟨x/d,?_⟩
  rw [div_pow,hx]
  field_simp

theorem freshControl_verified : sixSums freshControl ∧ admissible freshControl=true ∧
    denAtPrimitiveMarks freshControl=2759692996501289 ∧
    primitiveClearance freshControl 2759692996501289
      [46649850412857789256,95474338906958594244,66986028104075787897,1382608260765906443271,
       48192518797902009807,87556779699996396103,67750463064106644950,1382508911818038408660] ∧
    (¬ ∃ x : ℚ, x^3=corner freshControl) := by
  exact ⟨allCandidates_sums freshControl_mem,by decide +kernel,by decide +kernel,
    by unfold primitiveClearance; decide +kernel,no_corner_cube freshControl_mem⟩

theorem p193Control_verified : sixSums p193Control ∧ admissible p193Control=true ∧
    denAtPrimitiveMarks p193Control=338396649915 ∧
    primitiveClearance p193Control 3638673655
      [344149392963555,3086177447224800,1008422016746700,7158601609158624,
       19284970371500,3051322592283555,994882512076445,6969101083346124] ∧
    (¬ ∃ x : ℚ, x^3=corner p193Control) := by
  exact ⟨allCandidates_sums p193Control_mem,by decide +kernel,by decide +kernel,
    by unfold primitiveClearance; decide +kernel,no_corner_cube p193Control_mem⟩

theorem r12Control_verified : sixSums r12Control ∧ admissible r12Control=true ∧
    denAtPrimitiveMarks r12Control=56029591497602905 ∧
    primitiveClearance r12Control 20263866726077
      [1512798970435278435,27174351876337408925,8516497907635641560,53156544879247901712,
       882997992588805275,26894203918849394400,8503731671598213050,50755336769760511587] ∧
    (¬ ∃ x : ℚ, x^3=corner r12Control) := by
  exact ⟨allCandidates_sums r12Control_mem,by decide +kernel,by decide +kernel,
    by unfold primitiveClearance; decide +kernel,no_corner_cube r12Control_mem⟩

end OMA.WitnessVaryingTrades

#print axioms OMA.WitnessVaryingTrades.freshControl_mem
#print axioms OMA.WitnessVaryingTrades.p193Control_mem
#print axioms OMA.WitnessVaryingTrades.r12Control_mem
#print axioms OMA.WitnessVaryingTrades.no_corner_cube_after_scale
#print axioms OMA.WitnessVaryingTrades.freshControl_verified
#print axioms OMA.WitnessVaryingTrades.p193Control_verified
#print axioms OMA.WitnessVaryingTrades.r12Control_verified
