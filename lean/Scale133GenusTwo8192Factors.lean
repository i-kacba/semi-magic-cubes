import Scale133GenusTwo8192Split

/-! Exact sorted prime lists for the remaining branch divisors. -/

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def remainingO : List ℕ := [
  2203, 2719, 3511, 3889, 9199, 11617, 14779, 23131, 23593, 38791,
  48817, 59971, 91771, 99661, 109279, 110479, 181513, 230311, 231901, 362473,
  365851, 371143, 380623, 410629, 420997, 440773, 444859, 502717, 518521, 530389,
  540769, 639571, 679033, 908851, 915007, 990169, 1074343, 1186111, 1242103, 1352881,
  1504579, 1553509, 1578361, 1728403, 1905331, 1966381]

def remainingA : List ℕ := [
  439, 2203, 2521, 2887, 3511, 4093, 12097, 15919, 23593, 23911,
  26017, 28669, 35461, 38791, 38821, 41149, 47059, 48157, 48541, 48817,
  57301, 59971, 63421, 67891, 91771, 99661, 109279, 110749, 120331, 122131,
  128467, 145177, 181513, 187129, 207463, 208141, 218401, 230311, 231901, 239557,
  323233, 362473, 365851, 371143, 380623, 410629, 420997, 440773, 444859, 450829,
  502717, 518521, 530389, 540769, 636469, 639571, 672223, 679033, 728281, 756253,
  874723, 908851, 915007, 990169, 1074343, 1186111, 1242103, 1252357, 1352881, 1435537,
  1475527, 1504579, 1553509, 1568143, 1578361, 1712617, 1728403, 1905331, 1966381]

def remainingB : List ℕ := [
  2521, 2887, 3889, 4093, 9199, 12097, 14779, 15919, 19531, 23131,
  23593, 23911, 26017, 28669, 35461, 38791, 38821, 41149, 47059, 48157,
  48541, 48817, 57301, 59971, 88177, 91771, 99661, 109279, 110749, 120331,
  122131, 127363, 128467, 145177, 181513, 187129, 207463, 208141, 218401, 231901,
  239557, 323233, 362473, 365851, 371143, 380623, 400651, 410629, 420997, 437401,
  440773, 444859, 450829, 502717, 518521, 530389, 540769, 636469, 639571, 672223,
  679033, 728281, 874723, 908851, 915007, 990169, 1074343, 1186111, 1242103, 1252357,
  1352881, 1435537, 1475527, 1504579, 1568143, 1578361, 1712617, 1728403, 1905331, 1966381]

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && every (fun d => decide (d<2 ∨ p%d≠0)) (p.sqrt+1)

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p=true) : p.Prime := by
  obtain ⟨hp,hd⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hp,?_⟩
  intro d h₂ hs div
  have t := of_decide_eq_true (every_spec hd (i:=d) (Nat.lt_succ_of_le hs))
  exact (t.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd div)

private def batch0 : List ℕ := [439,2203,2521,2719,2887,3511,3889]
private theorem batch0_ok : batch0.all primeCheck=true := by decide +kernel

private def batch1 : List ℕ := [4093,9199,11617,12097,14779,15919,19531]
private theorem batch1_ok : batch1.all primeCheck=true := by decide +kernel

private def batch2 : List ℕ := [23131,23593,23911,26017,28669,35461,38791]
private theorem batch2_ok : batch2.all primeCheck=true := by decide +kernel

private def batch3 : List ℕ := [38821,41149,47059,48157,48541,48817,57301]
private theorem batch3_ok : batch3.all primeCheck=true := by decide +kernel

private def batch4 : List ℕ := [59971,63421,67891,88177,91771,99661,109279]
private theorem batch4_ok : batch4.all primeCheck=true := by decide +kernel

private def batch5 : List ℕ := [110479,110749,120331,122131,127363,128467,145177]
private theorem batch5_ok : batch5.all primeCheck=true := by decide +kernel

private def batch6 : List ℕ := [181513,187129,207463,208141,218401,230311,231901]
private theorem batch6_ok : batch6.all primeCheck=true := by decide +kernel

private def batch7 : List ℕ := [239557,323233,362473,365851,371143,380623,400651]
private theorem batch7_ok : batch7.all primeCheck=true := by decide +kernel

private def batch8 : List ℕ := [410629,420997,437401,440773,444859,450829,502717]
private theorem batch8_ok : batch8.all primeCheck=true := by decide +kernel

private def batch9 : List ℕ := [518521,530389,540769,636469,639571,672223,679033]
private theorem batch9_ok : batch9.all primeCheck=true := by decide +kernel

private def batch10 : List ℕ := [728281,756253,874723,908851,915007,990169,1074343]
private theorem batch10_ok : batch10.all primeCheck=true := by decide +kernel

private def batch11 : List ℕ := [1186111,1242103,1252357,1352881,1435537,1475527,1504579]
private theorem batch11_ok : batch11.all primeCheck=true := by decide +kernel

private def batch12 : List ℕ := [1553509,1568143,1578361,1712617,1728403,1905331,1966381]
private theorem batch12_ok : batch12.all primeCheck=true := by decide +kernel

def remainingPrimes : List ℕ := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12

theorem remaining_prime {p : ℕ} (h : p∈remainingPrimes) : p.Prime := by
  apply primeCheck_sound
  have checked : remainingPrimes.all primeCheck=true := by
    simp only [remainingPrimes,List.all_append,batch0_ok,batch1_ok,batch2_ok,batch3_ok,batch4_ok,batch5_ok,batch6_ok,batch7_ok,batch8_ok,batch9_ok,batch10_ok,batch11_ok,batch12_ok,Bool.and_self]
  exact List.all_eq_true.mp checked p h

theorem remaining_exact : (remainingO++remainingA++remainingB).toFinset=remainingPrimes.toFinset ∧
    remainingO.length=46 ∧ remainingA.length=79 ∧ remainingB.length=80 ∧ remainingPrimes.length=91 ∧
    remainingO.Pairwise (· < ·) ∧ remainingA.Pairwise (· < ·) ∧
    remainingB.Pairwise (· < ·) ∧ remainingPrimes.Pairwise (· < ·) := by decide +kernel

#print axioms remaining_prime
#print axioms remaining_exact

end OMA.SemiMagicCubes.Scale133Local.High
