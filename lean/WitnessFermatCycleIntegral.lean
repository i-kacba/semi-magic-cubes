import WitnessFixedSumFactor

namespace OMA.WitnessFermatCycle
open OMA.WitnessFixedSum

/-- Crossing `6653040³ + 8316300³ = 4381019³ + 9226981³`: `6653040³ − 4381019³ = 210396786242092834141` and `8316300³ − 4381019³ = 491076008655825370141`. -/
def FFermatAnchora : List (ℕ × ℕ) := [(31, 1), (37, 1), (43, 1), (61, 1), (151, 1), (163, 1), (38767, 1), (73291, 1)]
def FFermatAnchorb : List (ℕ × ℕ) := [(7, 1), (13, 1), (61, 1), (97, 1), (223, 1), (1021, 1), (2521, 1), (1588921, 1)]
def LFermatAnchora : List (ℕ × ℕ) := [(6653040, 4381019), (9226981, 8316300)]
def LFermatAnchorb : List (ℕ × ℕ) := [(8316300, 4381019), (9226981, 6653040)]
noncomputable def hcsFermatAnchora : List ℕ := [8374500705, 30897170, 42513792, 0, 655941437, 0, 0, 0, 681507126, 0, 93853, 0, 53367456, 0, 0, 0, 1072244910, 1509123, 4220465, 0, 83979733, 0, 0, 0, 87253450, 0, 0, 0, 6070125, 0, 0, 0, 1277099363, 3053050, 5634882, 0, 100026639, 0, 0, 0, 103925627, 0, 0, 0, 7605422, 0, 0, 0, 163514509, 0, 0, 0, 12593178, 0, 0, 0, 13108201, 0, 0, 0, 0, 0, 0, 0, 1376759416, 3668994, 6262951, 0, 107833105, 0, 0, 0, 112036300, 0, 0, 0, 8316300, 0, 0, 0, 176274854, 0, 0, 0, 13622646, 0, 0, 0, 14174395, 0, 0, 0, 0, 0, 0, 0, 209953050, 0, 0, 0, 16315017, 0, 0, 0, 16965540, 0, 0, 0, 0, 0, 0, 0, 26833295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1504104713, 4381019, 7030414, 0, 117808048, 0, 0, 0, 122399966, 0, 0, 0, 9203256, 0, 0, 0, 192579931, 0, 0, 0, 14929719, 0, 0, 0, 15529022, 0, 0, 0, 0, 0, 0, 0, 229373154, 0, 0, 0, 17857195, 0, 0, 0, 18565444, 0, 0, 0, 0, 0, 0, 0, 29327642, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247272720, 0, 0, 0, 19274383, 0, 0, 0, 20036154, 0, 0, 0, 0, 0, 0, 0, 31625111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37684160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3245072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def hcsFermatAnchorb : List ℕ := [12794217556, 9345089, 254815100, 0, 400405750, 0, 6653040, 0, 856764066, 0, 16781902, 0, 26699264, 0, 0, 0, 1299055924, 0, 25750316, 0, 40605567, 0, 0, 0, 86980406, 0, 0, 0, 0, 0, 0, 0, 1638131666, 0, 32548971, 0, 51235624, 0, 0, 0, 109690610, 0, 0, 0, 0, 0, 0, 0, 166324115, 0, 0, 0, 1883888, 0, 0, 0, 10471824, 0, 0, 0, 0, 0, 0, 0, 3548477488, 0, 70656955, 0, 111046079, 0, 0, 0, 237622179, 0, 582179, 0, 5907451, 0, 0, 0, 360292671, 0, 5527377, 0, 10625827, 0, 0, 0, 23986285, 0, 0, 0, 0, 0, 0, 0, 454335590, 0, 8030795, 0, 13812095, 0, 0, 0, 30336125, 0, 0, 0, 0, 0, 0, 0, 46092364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4835759692, 0, 96302707, 0, 151335768, 0, 0, 0, 323825640, 0, 4381019, 0, 9327092, 0, 0, 0, 490996666, 0, 8910582, 0, 15018249, 0, 0, 0, 32803853, 0, 0, 0, 0, 0, 0, 0, 619155370, 0, 11789278, 0, 19158624, 0, 0, 0, 41414104, 0, 0, 0, 0, 0, 0, 0, 62845014, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1341198380, 0, 26597225, 0, 41927517, 0, 0, 0, 89803142, 0, 0, 0, 0, 0, 0, 0, 136173654, 0, 0, 0, 0, 0, 0, 0, 8117226, 0, 0, 0, 0, 0, 0, 0, 171720086, 0, 0, 0, 2285338, 0, 0, 0, 10874923, 0, 0, 0, 0, 0, 0, 0, 17165898, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def chainFermatAnchor : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(3, 2, [(2, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (5, 2, [(2, 2)]),
    (31, 3, [(2, 1), (3, 1), (5, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (43, 3, [(2, 1), (3, 1), (7, 1)]),
    (61, 2, [(2, 2), (3, 1), (5, 1)]),
    (97, 5, [(2, 5), (3, 1)]),
    (151, 6, [(2, 1), (3, 1), (5, 2)]),
    (163, 2, [(2, 1), (3, 4)]),
    (223, 3, [(2, 1), (3, 1), (37, 1)]),
    (17, 3, [(2, 4)]),
    (1021, 10, [(2, 2), (3, 1), (5, 1), (17, 1)]),
    (2521, 17, [(2, 3), (3, 2), (5, 1), (7, 1)]),
    (71, 7, [(2, 1), (5, 1), (7, 1)]),
    (38767, 5, [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]),
    (29, 2, [(2, 2), (7, 1)]),
    (349, 2, [(2, 2), (3, 1), (29, 1)]),
    (73291, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (349, 1)]),
    (11, 2, [(2, 1), (5, 1)]),
    (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (13241, 3, [(2, 3), (5, 1), (331, 1)]),
    (1588921, 7, [(2, 3), (3, 1), (5, 1), (13241, 1)])]

theorem chainFermatAnchor_ok : prattChain [2] chainFermatAnchor = true := by decide +kernel
theorem FFermatAnchora_ok : prodPow FFermatAnchora = 6653040 ^ 3 - 4381019 ^ 3 ∧
    FFermatAnchora.all (fun x => x.1 == 2 || chainFermatAnchor.any (fun c => c.1 == x.1)) = true := by decide +kernel
theorem FFermatAnchorb_ok : prodPow FFermatAnchorb = 8316300 ^ 3 - 4381019 ^ 3 ∧
    FFermatAnchorb.all (fun x => x.1 == 2 || chainFermatAnchor.any (fun c => c.1 == x.1)) = true := by decide +kernel
theorem checkFermatAnchora : checkList (6653040 ^ 3 - 4381019 ^ 3) 5947663 LFermatAnchora (divs FFermatAnchora) hcsFermatAnchora = true := by decide +kernel
theorem checkFermatAnchorb : checkList (8316300 ^ 3 - 4381019 ^ 3) 7889501 LFermatAnchorb (divs FFermatAnchorb) hcsFermatAnchorb = true := by decide +kernel

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
/-- **No square has the crossing `6653040³ + 8316300³ = 4381019³ + 9226981³` at a cell** (all sizes, the corner
unbounded): 2 × 2 integral completions: 4 repeat a cell. -/
theorem no_square_FermatAnchor (c f g h k : ℕ) : ¬ IsCubeSquare c 6653040 8316300 4381019 f g 9226981 h k := by
  intro hs
  obtain ⟨hg3, hf3, hc3⟩ := square_relations hs (by norm_num) (by norm_num)
  have hpos := hs.2.1
  have hh : 0 < h := hpos h (by simp)
  have hk : 0 < k := hpos k (by simp)
  have hc0 : 0 < c ^ 3 := pow_pos (hpos c (by simp)) 3
  have hgh : h < g := by
    by_contra hcon
    have : g ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hg3
    omega
  have hfk : k < f := by
    by_contra hcon
    have : f ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hf3
    omega
  have m1 := diff_mem_fact (by norm_num) (chain_primes chainFermatAnchor_ok FFermatAnchora_ok.2) FFermatAnchora_ok.1 checkFermatAnchora hh hgh hg3
  have m2 := diff_mem_fact (by norm_num) (chain_primes chainFermatAnchor_ok FFermatAnchorb_ok.2) FFermatAnchorb_ok.1 checkFermatAnchorb hk hfk hf3
  have hnd := hs.1
  simp only [LFermatAnchora, LFermatAnchorb, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact absurd (List.Nodup.of_cons hnd) (by decide)

/-- **No official square has the crossing `6653040³ + 8316300³ = 4381019³ + 9226981³` at any cell.** -/
theorem official_no_FermatAnchor {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ¬ ∃ (r : Fin 3 → Fin 3 → ℕ) (i j : Fin 3), (∀ a b, m a b = r a b ^ 3) ∧
      ((({r i (o1 j), r i (o2 j)} : Finset ℕ) = {6653040, 8316300} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {4381019, 9226981}) ∨
        (({r i (o1 j), r i (o2 j)} : Finset ℕ) = {4381019, 9226981} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {6653040, 8316300})) := by
  rintro ⟨r', i, j, hr', hpair⟩
  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol
  have hrr : r = r' := by
    funext a b
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) ((hr a b).symm.trans (hr' a b))
  subst hrr
  obtain ⟨f', g', h', k', hs⟩ := to_placement (hcells i j) hpair
  exact no_square_FermatAnchor _ _ _ _ _ hs

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.no_square_FermatAnchor
#print axioms OMA.WitnessFermatCycle.official_no_FermatAnchor
