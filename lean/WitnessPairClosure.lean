import WitnessVaryingTradesSearch
import WitnessEightCubeCertificate

/-! Exhaustive forced third cube for every unjoined pair in a supplied roster. -/

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades
open OMA.WitnessRankTwoGap (cubeNat)
open OMA.WitnessEightCubeCertificate (int_cube_of_rat_cube)

def knownRoots (L : List (Finset ℚ)) : Finset ℚ := L.toFinset.biUnion id

def orderedPairs (K : Finset ℚ) : Finset (ℚ × ℚ) :=
  (K.product K).filter (fun p => p.1 < p.2)

def unjoined (L : List (Finset ℚ)) : Finset (ℚ × ℚ) :=
  orderedPairs (knownRoots L) \ L.toFinset.biUnion orderedPairs

theorem mem_knownRoots {x : ℚ} {L : List (Finset ℚ)} :
    x ∈ knownRoots L ↔ ∃ E ∈ L, x ∈ E := by
  simp [knownRoots]

theorem mem_orderedPairs {u v : ℚ} {K : Finset ℚ} :
    (u,v) ∈ orderedPairs K ↔ u ∈ K ∧ v ∈ K ∧ u<v := by
  simp [orderedPairs,and_assoc]

theorem mem_unjoined {L : List (Finset ℚ)} {u v : ℚ} :
    (u,v) ∈ unjoined L ↔
      u ∈ knownRoots L ∧ v ∈ knownRoots L ∧ u<v ∧ ¬ ∃ E ∈ L, u ∈ E ∧ v ∈ E := by
  simp only [unjoined,Finset.mem_sdiff,Finset.mem_biUnion,List.mem_toFinset,mem_orderedPairs]
  constructor
  · intro ⟨⟨hu,hv,hl⟩,hn⟩
    exact ⟨hu,hv,hl,fun ⟨E,hE,huE,hvE⟩ => hn ⟨E,hE,huE,hvE,hl⟩⟩
  · intro ⟨hu,hv,hl,hn⟩
    exact ⟨⟨hu,hv,hl⟩,fun ⟨E,hE,huE,hvE,_⟩ => hn ⟨E,hE,huE,hvE⟩⟩

def thirdValue (S : ℚ) (p : ℚ × ℚ) : ℚ := S-p.1^3-p.2^3

structure ScaledParts where
  den : ℕ
  target : ℤ
  left : ℤ
  right : ℤ

def scaled (S : ℚ) (p : ℚ × ℚ) : ScaledParts :=
  let a := p.1.den^3
  let b := p.2.den^3
  ⟨S.den*a*b,S.num*(a:ℤ)*(b:ℤ),p.1.num^3*(S.den:ℤ)*(b:ℤ),p.2.num^3*(S.den:ℤ)*(a:ℤ)⟩

def ScaledParts.rest (r : ScaledParts) : ℤ := r.target-r.left-r.right

theorem scaled_den_pos (S : ℚ) (p : ℚ × ℚ) : 0 < (scaled S p).den := by
  exact Nat.mul_pos (Nat.mul_pos S.den_pos (pow_pos p.1.den_pos _)) (pow_pos p.2.den_pos _)

theorem scaled_values (S : ℚ) (p : ℚ × ℚ) :
    let r := scaled S p
    (r.den:ℚ)*thirdValue S p = (r.rest:ℚ) ∧
    (r.den:ℚ)*p.1^3 = (r.left:ℚ) ∧ (r.den:ℚ)*p.2^3 = (r.right:ℚ) := by
  dsimp only [scaled,ScaledParts.rest,thirdValue]
  push_cast
  simp only [← S.mul_den_eq_num,← p.1.mul_den_eq_num,← p.2.mul_den_eq_num]
  exact ⟨by ring,by ring,by ring⟩

def positivePairs (S : ℚ) (L : List (Finset ℚ)) : Finset (ℚ × ℚ) :=
  (unjoined L).filter (fun p => 0 < (scaled S p).rest)

def cubeMod (p n : ℕ) : Bool :=
  (List.range p).any fun r => r^3 % p == n % p

theorem cubeMod_pow {p : ℕ} (hp : 0<p) (n : ℕ) : cubeMod p (n^3) = true := by
  apply List.any_eq_true.mpr
  exact ⟨n%p,List.mem_range.mpr (Nat.mod_lt n hp),beq_iff_eq.mpr (Nat.pow_mod n 3 p).symm⟩

def moduli : List ℕ := [7,9,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151]

def cubeTest (n : ℕ) : Bool := moduli.all (fun p => cubeMod p n) && cubeNat n

theorem cubeTest_pow (n : ℕ) : cubeTest (n^3) = true := by
  have hc : cubeNat (n^3) = true := by
    simp [cubeNat,Nat.nthRoot_pow (by decide : 3 ≠ 0)]
  rw [cubeTest,hc,Bool.and_true]
  apply List.all_eq_true.mpr
  intro p hp
  have hpos : 0<p := of_decide_eq_true
    (List.all_eq_true.mp (by decide : moduli.all (fun k => decide (0<k)) = true) p hp)
  exact cubeMod_pow hpos n

def hits (S : ℚ) (L : List (Finset ℚ)) : Finset (ℚ × ℚ) :=
  (positivePairs S L).filter fun p =>
    let r := scaled S p
    cubeTest (r.rest.natAbs*r.den^2) = true ∧ r.rest ≠ r.left ∧ r.rest ≠ r.right

theorem completion_in_hits {L : List (Finset ℚ)} {S u v w : ℚ}
    (hp : (u,v) ∈ unjoined L) (hw : 0<w) (hwu : w≠u) (hwv : w≠v)
    (hS : u^3+v^3+w^3=S) : (u,v) ∈ hits S L := by
  let r := scaled S (u,v)
  have ht : thirdValue S (u,v) = w^3 := by unfold thirdValue; dsimp; linarith only [hS]
  have hv := scaled_values S (u,v)
  have hD : 0 < (r.den:ℚ) := by exact_mod_cast scaled_den_pos S (u,v)
  have hn : (r.den:ℚ)*w^3 = (r.rest:ℚ) := by simpa only [r,← ht] using hv.1
  have hnpos : 0 < r.rest := by exact_mod_cast (hn ▸ mul_pos hD (pow_pos hw 3))
  have hs : (((r.rest * (r.den:ℤ)^2):ℤ):ℚ) = (w*(r.den:ℚ))^3 := by
    push_cast
    rw [← hn]
    ring
  obtain ⟨k,hk⟩ := int_cube_of_rat_cube hs
  have hnat : r.rest.natAbs*r.den^2=k.natAbs^3 := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs hk
  have hinj := (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective
  have unequal {x : ℚ} {t : ℤ} (he : (r.den:ℚ)*x^3=(t:ℚ)) (h : w≠x) :
      r.rest≠t := by
    intro heq
    have hc := congrArg (fun a : ℤ => (a:ℚ)) heq
    rw [← hn,← he] at hc
    exact h (hinj (mul_left_cancel₀ hD.ne' hc))
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hnpos⟩,?_⟩
  change cubeTest (r.rest.natAbs*r.den^2)=true ∧ r.rest≠r.left ∧ r.rest≠r.right
  exact ⟨by rw [hnat]; exact cubeTest_pow k.natAbs,
    unequal hv.2.1 hwu,unequal hv.2.2 hwv⟩

def count (g : Grid) : ℕ × ℕ × ℕ :=
  let L := rosterOf g
  ((unjoined L).card,(positivePairs (total g) L).card,(hits (total g) L).card)

def totals (G : List Grid) : ℕ × ℕ × ℕ :=
  let counts := G.map count
  ((counts.map Prod.fst).sum,(counts.map (fun q => q.2.1)).sum,(counts.map (fun q => q.2.2)).sum)

def sortedGrids (b : Grid) : List Grid :=
  List.insertionSort (fun g h => total g ≤ total h) (candidates b)

theorem sortedGrids_perm (b : Grid) : (sortedGrids b).Perm (candidates b) :=
  List.perm_insertionSort _ _

def block (b : Grid) (i : ℕ) : List Grid := ((sortedGrids b).drop (2*i)).take 2

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.mem_knownRoots
#print axioms OMA.WitnessPairClosure.mem_orderedPairs
#print axioms OMA.WitnessPairClosure.mem_unjoined
#print axioms OMA.WitnessPairClosure.scaled_values
#print axioms OMA.WitnessPairClosure.cubeMod_pow
#print axioms OMA.WitnessPairClosure.cubeTest_pow
#print axioms OMA.WitnessPairClosure.completion_in_hits
#print axioms OMA.WitnessPairClosure.sortedGrids_perm
