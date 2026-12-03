import RowSlopeSquare

/-! Sieve on two of the three primitive root differences for the scale-133 row. -/

namespace OMA.SemiMagicCubes.ThirdRowSmallParts

open RowLabelDenominators Row.Differences RowSlopeSquare

def roots : List ℕ := [7,13,19,31,37,43,49,61,67,73,79,91,97]

theorem root_mem (r : Row) (i : Fin 4) (lo : 1 < r.rootDen i) (hi : r.rootDen i ≤ 97) :
    r.rootDen i ∈ roots := by
  have small : ∀ n : Fin 98, 1 < n.val → (∀ p ∈ n.val.primeFactors, p%3=1) → n.val ∈ roots := by
    decide +kernel
  apply small ⟨r.rootDen i, Nat.lt_succ_of_le hi⟩ lo
  intro p h
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
  exact ((r.prime_dvd_rootDen_iff pp i).mp pd).2.1

private def factors : Fin 3 → List ℕ :=
  ![[3,7,19,31,37],[3,7,7,19,61,151],[2,2,2,3,7,13,19,631]]

def coeff : Fin 3 → List ℕ :=
  ![[1,3,7,19,21,31,37,57,93,111,133,217,259,399,589,651,703,777,1147,1767,2109,3441,4123,4921,8029,12369,14763,21793,24087,65379,152551,457653],
    [1,3,7,19,21,49,57,61,133,147,151,183,399,427,453,931,1057,1159,1281,2793,2869,2989,3171,3477,7399,8113,8607,8967,9211,20083,22197,24339,27633,56791,60249,64477,140581,170373,175009,193431,421743,451339,525027,1225063,1354017,3675189,8575441,25726323],
    [1,2,3,4,6,7,8,12,13,14,19,21,24,26,28,38,39,42,52,56,57,76,78,84,91,104,114,133,152,156,168,182,228,247,266,273,312,364,399,456,494,532,546,631,728,741,798,988,1064,1092,1262,1482,1596,1729,1893,1976,2184,2524,2964,3192,3458,3786,4417,5048,5187,5928,6916,7572,8203,8834,10374,11989,13251,13832,15144,16406,17668,20748,23978,24609,26502,32812,35336,35967,41496,47956,49218,53004,57421,65624,71934,83923,95912,98436,106008,114842,143868,155857,167846,172263,196872,229684,251769,287736,311714,335692,344526,459368,467571,503538,623428,671384,689052,935142,1007076,1090999,1246856,1378104,1870284,2014152,2181998,3272997,3740568,4363996,6545994,8727992,13091988,26183976]]

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let tail := subproducts ps; tail ++ tail.map (p * ·)

private theorem divisor_mem {l : List ℕ} (pr : ∀ p ∈ l, Nat.Prime p) {d : ℕ} (hd : d ∣ l.prod) :
    d ∈ subproducts l := by
  induction l generalizing d with
  | nil => simpa [subproducts] using Nat.eq_one_of_dvd_one hd
  | cons p l ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ p*l.prod from hd)
    have mem := ih (fun u hu => pr u (List.mem_cons_of_mem _ hu)) hb
    rcases (pr p (by simp)).eq_one_or_self_of_dvd a ha with rfl | rfl
    · simp [subproducts,mem]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

theorem twist_mem (r : Row) (s : r.Differences) (hH : r.H=152551) (hK : r.K=8727992)
    (i : Fin 3) : s.twist i ∈ coeff i := by
  have primes : ∀ j : Fin 3, ∀ p ∈ factors j, Nat.Prime p := by decide +kernel
  have sub : ∀ j : Fin 3, ∀ a ∈ subproducts (factors j), a ∈ coeff j := by decide +kernel
  have prod : (factors i).prod=3*gap r i := by
    fin_cases i <;> simp [factors,gap,hH,hK]
  exact sub i _ (divisor_mem (primes i) (prod ▸ s.twist_dvd i))

def edges : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

def reconstruct (m : Fin 3) (x y : ℕ) : ℕ × ℕ := ![(x,x+y),(x,y),(y-x,y)] m

def viable (q v : ℕ) : Bool :=
  decide (0<q ∧ q<v ∧ 152551*v<8727992*q ∧ q.Coprime v) &&
    decide (IsSquare (disc (152551:ℤ) 8727992 q v))

def pairFails (m : Fin 3) (p l : ℕ) : Bool :=
  (coeff (edges m).1).all fun a => (coeff (edges m).2).all fun b =>
    let (q,v) := reconstruct m (a*p^3) (b*l^3)
    !viable q v

def lane (m : Fin 3) (p : ℕ) := roots.all (pairFails m p)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem check_0_7 : lane 0 7 = true := by decide +kernel
private theorem check_0_13 : lane 0 13 = true := by decide +kernel
private theorem check_0_19 : lane 0 19 = true := by decide +kernel
private theorem check_0_31 : lane 0 31 = true := by decide +kernel
private theorem check_0_37 : lane 0 37 = true := by decide +kernel
private theorem check_0_43 : lane 0 43 = true := by decide +kernel
private theorem check_0_49 : lane 0 49 = true := by decide +kernel
private theorem check_0_61 : lane 0 61 = true := by decide +kernel
private theorem check_0_67 : lane 0 67 = true := by decide +kernel
private theorem check_0_73 : lane 0 73 = true := by decide +kernel
private theorem check_0_79 : lane 0 79 = true := by decide +kernel
private theorem check_0_91 : lane 0 91 = true := by decide +kernel
private theorem check_0_97 : lane 0 97 = true := by decide +kernel
theorem all_0 : roots.all (lane 0) = true := by
  simp [roots,check_0_7,check_0_13,check_0_19,check_0_31,check_0_37,check_0_43,check_0_49,check_0_61,check_0_67,check_0_73,check_0_79,check_0_91,check_0_97]

private theorem check_1_7 : lane 1 7 = true := by decide +kernel
private theorem check_1_13 : lane 1 13 = true := by decide +kernel
private theorem check_1_19 : lane 1 19 = true := by decide +kernel
private theorem check_1_31 : lane 1 31 = true := by decide +kernel
private theorem check_1_37 : lane 1 37 = true := by decide +kernel
private theorem check_1_43 : lane 1 43 = true := by decide +kernel
private theorem check_1_49 : lane 1 49 = true := by decide +kernel
private theorem check_1_61 : lane 1 61 = true := by decide +kernel
private theorem check_1_67 : lane 1 67 = true := by decide +kernel
private theorem check_1_73 : lane 1 73 = true := by decide +kernel
private theorem check_1_79 : lane 1 79 = true := by decide +kernel
private theorem check_1_91 : lane 1 91 = true := by decide +kernel
private theorem check_1_97 : lane 1 97 = true := by decide +kernel
theorem all_1 : roots.all (lane 1) = true := by
  simp [roots,check_1_7,check_1_13,check_1_19,check_1_31,check_1_37,check_1_43,check_1_49,check_1_61,check_1_67,check_1_73,check_1_79,check_1_91,check_1_97]

private theorem check_2_7 : lane 2 7 = true := by decide +kernel
private theorem check_2_13 : lane 2 13 = true := by decide +kernel
private theorem check_2_19 : lane 2 19 = true := by decide +kernel
private theorem check_2_31 : lane 2 31 = true := by decide +kernel
private theorem check_2_37 : lane 2 37 = true := by decide +kernel
private theorem check_2_43 : lane 2 43 = true := by decide +kernel
private theorem check_2_49 : lane 2 49 = true := by decide +kernel
private theorem check_2_61 : lane 2 61 = true := by decide +kernel
private theorem check_2_67 : lane 2 67 = true := by decide +kernel
private theorem check_2_73 : lane 2 73 = true := by decide +kernel
private theorem check_2_79 : lane 2 79 = true := by decide +kernel
private theorem check_2_91 : lane 2 91 = true := by decide +kernel
private theorem check_2_97 : lane 2 97 = true := by decide +kernel
theorem all_2 : roots.all (lane 2) = true := by
  simp [roots,check_2_7,check_2_13,check_2_19,check_2_31,check_2_37,check_2_43,check_2_49,check_2_61,check_2_67,check_2_73,check_2_79,check_2_91,check_2_97]

#print axioms all_0
#print axioms all_1
#print axioms all_2

end OMA.SemiMagicCubes.ThirdRowSmallParts
