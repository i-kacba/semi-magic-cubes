import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Primitive numerator bounds and their consequences for the three arithmetic sieve branches. -/

namespace OMA.SemiMagicCubes.Scale133GenusTwo

/-- Cleared difference between the starting cube and a known rational cube. -/
def separation (a w D S : ℕ) := max (D*a^3) (S*w^3)-min (D*a^3) (S*w^3)

/-- A forced product of distinct primes in a nonzero separation bounds the
root denominator. The hypothesis on N is supplied by the Mordell-Weil sieve. -/
theorem separation_bound {a b w D S N : ℕ} (wp : 0 < w)
    (hb : b^3=a^3+152551*w^3) (ne : D*a^3≠S*w^3)
    (small : S^2 ≤ D^2*152551^3) (div : N∣separation a w D S) :
    N^2 ≤ D^2*152551^3*w^9 := by
  have ab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by
    rw [hb]; have pos := mul_pos (by decide : 0 < 152551) (pow_pos wp 3); omega)
  have bd := Nat.pow_le_pow_left (show a+1 ≤ b by omega) 3
  have lim : a^2 ≤ 152551*w^3 := by nlinarith only [hb,bd,Nat.zero_le a,Nat.zero_le (a^2)]
  have power := Nat.pow_le_pow_left lim 3
  have p1 : (D*a^3)^2 ≤ D^2*152551^3*w^9 := by
    calc
      _ = D^2*(a^2)^3 := by ring
      _ ≤ D^2*(152551*w^3)^3 := Nat.mul_le_mul_left _ power
      _ = _ := by ring
  have p2 : (S*w^3)^2 ≤ D^2*152551^3*w^9 := by
    calc
      _ = S^2*w^6 := by ring
      _ ≤ _ := Nat.mul_le_mul small (Nat.pow_le_pow_right wp (by decide : 6≤9))
  have pos : 0 < separation a w D S := by unfold separation; omega
  have bd' := (Nat.le_of_dvd pos div).trans (Nat.sub_le (max (D*a^3) (S*w^3)) _)
  rcases le_total (D*a^3) (S*w^3) with e|e
  · rw [max_eq_right e] at bd'; exact (Nat.pow_le_pow_left bd' 2).trans p2
  · rw [max_eq_left e] at bd'; exact (Nat.pow_le_pow_left bd' 2).trans p1

/-- Height conversion for the origin branch and both affine known-point branches. -/
theorem height_of_three_branches {a b w N₀ N₁ N₂ L : ℕ} (wp : 0 < w)
    (hb : b^3=a^3+152551*w^3) (diffA : a^3≠13824*w^3)
    (diffB : 27*a^3≠1520875*w^3)
    (classes : N₀∣w ∨ N₁∣separation a w 1 13824 ∨ N₂∣separation a w 27 1520875)
    (big₀ : L < N₀) (big₁ : 152551^3*L^9 < N₁^2)
    (big₂ : 27^2*152551^3*L^9 < N₂^2) : L < w := by
  by_contra! h
  rcases classes with d|d|d
  · exact (not_lt_of_ge ((Nat.le_of_dvd wp d).trans h)) big₀
  · have bd := separation_bound wp hb (D:=1) (S:=13824) (by simpa using diffA) (by decide) d
    simp only [one_pow,one_mul] at bd
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 9)))) big₁
  · have bd := separation_bound wp hb diffB (by decide) d
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 9)))) big₂

/-- The nonzero integer K(b-a)-H(c-a) improves the size of the first numerator. -/
private theorem first_numerator_bound {a b c w : ℤ} (ha : 0≤a) (hw : 0<w)
    (ab : a<b) (bc : b<c) (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3) :
    a^5 ≤ (152551*8727992*8575441)*w^6 := by
  let E := 8727992*(b-a)-152551*(c-a)
  have bp : 0≤b := by omega
  have cp : 0≤c := by omega
  have i : 0<b-a := by omega
  have j : 0<c-a := by omega
  have l : 0<c-b := by omega
  have sum : 0<a+b+c := by omega
  have eq : E*w^3=(b-a)*(c-a)*(c-b)*(a+b+c) := by
    dsimp [E]; linear_combination (c-a)*hb-(b-a)*hc
  have pe : 0<E*w^3 := by rw [eq]; positivity
  have ep : 0<E := pos_of_mul_pos_left pe (pow_nonneg hw.le 3)
  have g₁ : (b-a)*a^2 ≤ 152551*w^3 := by
    calc
      _ ≤ (b-a)*(b^2+b*a+a^2) := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg b,mul_nonneg bp ha]) i.le
      _ = _ := by linear_combination hb
  have g₂ : (c-a)*a^2 ≤ 8727992*w^3 := by
    calc
      _ ≤ (c-a)*(c^2+c*a+a^2) := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg c,mul_nonneg cp ha]) j.le
      _ = _ := by linear_combination hc
  have g₃ : (c-b)*(a*(a+b+c)) ≤ 8575441*w^3 := by
    calc
      _ ≤ (c-b)*(b^2+b*c+c^2) := mul_le_mul_of_nonneg_left (by
        nlinarith only [mul_nonneg i.le (add_nonneg bp ha),mul_nonneg j.le bp,mul_nonneg j.le cp]) l.le
      _ = _ := by linear_combination hc-hb
  have prod := mul_le_mul (mul_le_mul g₁ g₂ (by positivity) (by positivity)) g₃
    (by positivity) (by positivity)
  have cancel : (E*a^5)*w^3 ≤ ((152551*8727992*8575441)*w^6)*w^3 := by
    calc
      _ = (((b-a)*a^2)*((c-a)*a^2))*((c-b)*(a*(a+b+c))) := by linear_combination a^5*eq
      _ ≤ _ := prod
      _ = _ := by ring
  exact (le_mul_of_one_le_left (pow_nonneg ha 5) (show 1≤E by omega)).trans
    (le_of_mul_le_mul_right cancel (pow_pos hw 3))

abbrev gapConstant : ℕ := 32*152551*8727992*8575441

theorem largest_numerator_bound {a b c w : ℕ} (hw : 0<w)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3) :
    c^5 ≤ gapConstant*w^6 := by
  have wp := pow_pos hw 3
  have ab : a<b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have bc : b<c := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have bound : a^5 ≤ (152551*8727992*8575441)*w^6 := by
    exact_mod_cast first_numerator_bound (a:=(a:ℤ)) (w:=(w:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ))
      (Int.natCast_nonneg _) (by exact_mod_cast hw) (by exact_mod_cast ab)
      (by exact_mod_cast bc) (by exact_mod_cast hb) (by exact_mod_cast hc)
  by_cases h : c≤2*a
  · have n := Nat.pow_le_pow_left h 5
    calc
      _ ≤ 32*a^5 := by simpa [mul_pow,show (2:ℕ)^5=32 by decide] using n
      _ ≤ 32*((152551*8727992*8575441)*w^6) := Nat.mul_le_mul_left _ bound
      _ = _ := by unfold gapConstant; ring
  · have size : c≤a+206*w := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp (by
      nlinarith only [hc,Nat.zero_le (a^2*w),Nat.zero_le (a*w^2),Nat.zero_le (w^3)])
    have sz := Nat.pow_le_pow_left (show c≤412*w by omega) 5
    rw [mul_pow] at sz
    exact sz.trans (Nat.mul_le_mul (by decide : 412^5 ≤ gapConstant)
      (Nat.pow_le_pow_right hw (by decide : 5≤6)))

/-- For an affine class locking the XY/Z abscissa, the separating expression has degree two. -/
def abscissaSeparation (a b c w D U : ℕ) :=
  max (D*a*b) (U*c*w)-min (D*a*b) (U*c*w)

theorem abscissa_height {a b c w D U N : ℕ} (hw : 0<w)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3)
    (DU : D≤U) (different : D*a*b≠U*c*w)
    (div : N∣abscissaSeparation a b c w D U) :
    N^5 ≤ U^5*gapConstant^2*w^12 := by
  have wp := pow_pos hw 3
  have ac : a≤c := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have bc : b≤c := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have wc : w≤c := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have sep : 0<abscissaSeparation a b c w D U := by unfold abscissaSeparation; omega
  have Nmax := (Nat.le_of_dvd sep div).trans (Nat.sub_le (max (D*a*b) (U*c*w)) _)
  have cap : N≤U*c*c := Nmax.trans (max_le (Nat.mul_le_mul (Nat.mul_le_mul DU ac) bc)
    (Nat.mul_le_mul_left _ wc))
  calc
    _ ≤ (U*c*c)^5 := Nat.pow_le_pow_left cap 5
    _ = U^5*(c^5)^2 := by ring
    _ ≤ U^5*(gapConstant*w^6)^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (largest_numerator_bound hw hb hc) 2)
    _ = _ := by ring

#print axioms largest_numerator_bound
#print axioms abscissa_height

def infinityModulus : ℕ :=
  ([1321,1999,2203,2719,3511,3889,4789,7393,9199,11617,14779,16927,
    23131,23593,38791,48817,49297,59971,91771,99661,109279,110479,181513,230311,
    231901,362473,365851,371143,380623,410629,420997,440773,444859,502717,518521,530389,
    540769,639571,679033,908851,915007,990169,1074343,1186111,1242103,1352881,1504579,1553509,
    1578361,1728403,1905331,1966381] : List ℕ).prod

def firstModulus : ℕ :=
  ([439,571,1213,1321,1741,1999,2203,2521,2887,3511,3517,4093,
    4789,7393,12097,15919,16927,23593,23911,26017,28669,35461,38791,38821,
    41149,47059,48157,48541,48817,49297,57301,59971,63421,67891,91771,99661,
    109279,110749,120331,122131,128467,145177,181513,187129,207463,208141,218401,230311,
    231901,239557,323233,362473,365851,371143,380623,410629,420997,440773,444859,450829,
    502717,518521,530389,540769,636469,639571,672223,679033,728281,756253,874723,908851,
    915007,990169,1074343,1186111,1242103,1252357,1352881,1435537,1475527,1504579,1553509,1568143,
    1578361,1712617,1728403,1905331,1966381] : List ℕ).prod

def secondModulus : ℕ :=
  ([571,1213,1321,1741,1999,2521,2887,3517,3889,4093,4789,7393,
    9199,12097,14779,15919,16927,19531,23131,23593,23911,26017,28669,35461,
    38791,38821,41149,47059,48157,48541,48817,49297,57301,59971,88177,91771,
    99661,109279,110749,120331,122131,127363,128467,145177,181513,187129,207463,208141,
    218401,231901,239557,323233,362473,365851,371143,380623,400651,410629,420997,437401,
    440773,444859,450829,502717,518521,530389,540769,636469,639571,672223,679033,728281,
    874723,908851,915007,990169,1074343,1186111,1242103,1252357,1352881,1435537,1475527,1504579,
    1568143,1578361,1712617,1728403,1905331,1966381] : List ℕ).prod

/-- Numerical implication of the three local congruence certificates. -/
theorem height_from_certificate {a b w : ℕ} (wp : 0 < w)
    (hb : b^3=a^3+152551*w^3) (diffA : a^3≠13824*w^3)
    (diffB : 27*a^3≠1520875*w^3)
    (classes : infinityModulus∣w ∨ firstModulus∣separation a w 1 13824 ∨
      secondModulus∣separation a w 27 1520875) : 10^98 < w :=
  height_of_three_branches wp hb diffA diffB classes (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exact powers of ten for the origin, first-row and second-row branches. -/
theorem marked_thresholds :
    10^266 < infinityModulus ∧
    660^5*gapConstant^2*(10^183)^12 < firstModulus^5 ∧
    20470^5*gapConstant^2*(10^184)^12 < secondModulus^5 := by decide +kernel

/-- Both affine branches lock the XY/Z abscissa at every prime in their products. -/
theorem height_from_marked_certificate {a b c w : ℕ} (hw : 0<w)
    (hb : b^3=a^3+152551*w^3) (hc : c^3=a^3+8727992*w^3)
    (diffA : 103*a*b≠660*c*w) (diffB : 1857*a*b≠20470*c*w)
    (classes : infinityModulus∣w ∨ firstModulus∣abscissaSeparation a b c w 103 660 ∨
      secondModulus∣abscissaSeparation a b c w 1857 20470) : 10^183 < w := by
  by_contra! h
  rcases classes with e|e|e
  · have big : 10^183 < infinityModulus := by decide +kernel
    exact (not_lt_of_ge ((Nat.le_of_dvd hw e).trans h)) big
  · have bd := abscissa_height hw hb hc (by decide : 103≤660) diffA e
    have big := marked_thresholds.2.1
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12)))) big
  · have bd := abscissa_height hw hb hc (by decide : 1857≤20470) diffB e
    have big : 20470^5*gapConstant^2*(10^183)^12 < secondModulus^5 := by decide +kernel
    exact (not_lt_of_ge (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12)))) big

#print axioms marked_thresholds
#print axioms height_from_marked_certificate
#print axioms height_from_certificate
#print axioms separation_bound
#print axioms height_of_three_branches

end OMA.SemiMagicCubes.Scale133GenusTwo
